#!/usr/bin/env python3
"""The declared S K I B C W interpreter against combinator-benchmarks.

    PYTHONPATH=/path/to/skijack/python \\
      python3 checks/bckw_bench.py --corpus /path/to/combinator-benchmarks/corpus

``checks/bckw/sixbirds.ascii.ski`` declares an object language of six
combinators and seven inert symbols and writes the rules of B, C and W;
the compiler generates the rest of its interpreter.  This script runs
that interpreter, as a closed S K I term, on the terms of families A, B
and C of the combinator-benchmarks corpus (the rows over S K I, S K and
B C K W; family B's ``native`` rows name other birds) and compares what
it computes with what the corpus expects: the status, the normal form
and the number of steps.

``--program``, ``--core``, ``--bases`` and ``--names`` run another
declared interpreter the same way: ``bckw/fourbirds.ascii.ski`` (B, C,
K and W alone) and ``bckw/namedbirds.ascii.ski`` (the same four under
names the generator does not know, so that every rule is written), on
the rows over B C K W.

The corpus's expectations were fixed by other reducers (aviary, a small
textbook reducer and, for the rows over S K I, Avon).  This script takes
from the corpus the choice of rows and each row's fuel budget; the
expected results and counts are used only to compare.

How a normal form and a step count are obtained
-----------------------------------------------
The interpreter reduces to weak head normal form under a fuel budget and
does not say how much fuel it used.  So:

* the steps of one head reduction are found by search: the least fuel
  ``f`` at which the interpreter answers ``Just`` is found by doubling
  and bisection, and the reduction took ``f - 1`` steps (the last unit
  of fuel is spent finding no redex);
* a normal form is reached by the host: it reads the weak head normal
  form back by probing, and runs the interpreter again on each argument
  of its spine, left to right.  That is normal order, and the step count
  is the sum over the head reductions.

A free atom of a benchmark term is renamed to one of V0..V6 in order of
first appearance.  Rows that need more steps than ``--max-steps`` are
skipped and counted.

The ``skijack`` this imports is whichever Python finds first: set
``PYTHONPATH`` to a checkout's ``python`` directory.
"""
from __future__ import annotations

import argparse
import json
import pathlib
import re
import sys
import time

sys.setrecursionlimit(1_000_000)

from aviary_kernel.terms import App, Atom  # noqa: E402

import skijack  # noqa: E402
from skijack.probe import fast_reduce  # noqa: E402
from skijack.quote import Encoder  # noqa: E402
from skijack.run import _fresh_env  # noqa: E402

HERE = pathlib.Path(__file__).resolve().parent
PROGRAM = HERE / "bckw" / "sixbirds.ascii.ski"
BIRDS = ("S", "K", "I", "B", "C", "W")   # the suite's combinators
INERT = tuple(f"V{i}" for i in range(7))


# ------------------------------------------------------------ plain terms
# A term here is a string (an atom) or a pair (function, argument).

def parse(text: str):
    toks = re.findall(r"[()]|[^\s()]+", text)
    pos = 0

    def expr():
        nonlocal pos
        t = None
        while pos < len(toks) and toks[pos] != ")":
            if toks[pos] == "(":
                pos += 1
                a = expr()
                assert toks[pos] == ")"
                pos += 1
            else:
                a = toks[pos]
                pos += 1
            t = a if t is None else (t, a)
        return t

    t = expr()
    assert pos == len(toks), text[:80]
    return t


def show(t) -> str:
    if isinstance(t, str):
        return t
    f, x = t
    xs = show(x)
    return f"{show(f)} {'(' + xs + ')' if not isinstance(x, str) else xs}"


def spine(t):
    args = []
    while not isinstance(t, str):
        args.append(t[1])
        t = t[0]
    return t, args[::-1]


def atoms(t, out):
    stack = [t]
    while stack:
        x = stack.pop()
        if isinstance(x, str):
            out.append(x)
        else:
            stack.append(x[1])
            stack.append(x[0])
    return out


def rename(t, table):
    if isinstance(t, str):
        return table.get(t, t)
    return (rename(t[0], table), rename(t[1], table))


def church(n: int):
    t = "x"
    for _ in range(n):
        t = ("f", t)
    return t


# ------------------------------------------------------- the interpreter

class Machine:
    """The compiled interpreter and the means to run it on a plain term."""

    def __init__(self, program: pathlib.Path = PROGRAM, core: str = "six"):
        exp = skijack.compile(program.read_text(), "ascii")
        self.exp = exp
        self.core = core
        self.interp = exp.terms[core]
        self.obj = exp.object_type
        self.enc = Encoder(self.obj, exp.term)
        self.ctors = [c.name for c in self.obj.decl.ctors]
        self.app = self.ctors.index(self.obj.app.name)
        self.env = _fresh_env()
        lp = next(iter(exp.level1.values()))
        self.numeral = lp.numeral
        self.contractions = 0          # host contractions, all runs
        self.useful = 0                # host contractions of the minimal runs
        self.runs = 0

    def encode(self, t):
        """The Scott datum of a plain term."""
        if isinstance(t, str):
            return self.enc.leaf(t)
        return App(App(self.enc.app_term, self.encode(t[0])), self.encode(t[1]))

    def reduce(self, term, cap):
        r = fast_reduce(term, self.env, whnf_only=True, max_steps=cap,
                        max_size=None)
        self.contractions += r.steps
        return r

    def run(self, datum, fuel: int, cap: int):
        """``six fuel datum``: None on a timeout, else (the datum of the
        result, host contractions)."""
        self.runs += 1
        nothing, just = Atom("\x00nothing"), Atom("\x00just")
        r = self.reduce(App(App(App(App(self.interp, self.numeral(fuel)), datum),
                                nothing), just), cap)
        head, args = r.term, []
        while isinstance(head, App):
            args.append(head.arg)
            head = head.fn
        if head is nothing and not args:
            return None
        if head is just and len(args) == 1:
            return args[0], r.steps
        raise RuntimeError(f"the interpreter gave no value of maybe "
                           f"({r.status.name} after {r.steps} contractions)")

    def decode(self, datum, cap: int):
        """A plain term from a datum, by probing each node."""
        marks = [Atom(f"\x00c{i}") for i in range(len(self.ctors))]
        index = {m: i for i, m in enumerate(marks)}

        def one(node):
            t = node
            for m in marks:
                t = App(t, m)
            r = self.reduce(t, cap)
            head, args = r.term, []
            while isinstance(head, App):
                args.append(head.arg)
                head = head.fn
            i = index[head]
            if i == self.app:
                assert len(args) == 2      # collected outermost first
                return (one(args[1]), one(args[0]))
            assert not args
            return self.ctors[i]

        return one(datum)

    def whnf(self, t, budget: int, cap: int):
        """Head-reduce a plain term.  Returns (steps, result) or, when it
        takes more than ``budget`` steps, (None, None)."""
        datum = self.encode(t)
        # least fuel f with an answer; steps = f - 1
        lo, hi, got = 0, 1, None            # fuel lo fails (fuel 0 always does)
        while True:
            got = self.run(datum, hi, cap)
            if got is not None:
                break
            lo = hi
            if lo > budget:                 # fuel budget+1 failed: over budget
                return None, None
            hi = min(hi * 2, budget + 1)
        while hi - lo > 1:
            mid = (lo + hi) // 2
            g = self.run(datum, mid, cap)
            if g is None:
                lo = mid
            else:
                hi, got = mid, g
        self.useful += got[1]
        return hi - 1, self.decode(got[0], cap)

    def normalize(self, t, budget: int, cap: int):
        """Normal order to normal form.  (steps, term), or (None, None)
        over budget."""
        steps, w = self.whnf(t, budget, cap)
        if steps is None:
            return None, None
        head, args = spine(w)
        out = head
        for a in args:
            s, n = self.normalize(a, budget - steps, cap)
            if s is None:
                return None, None
            steps += s
            out = (out, n)
        return steps, out


# ------------------------------------------------------------------ rows

def rows(corpus: pathlib.Path, bases=("ski", "sk", "bckw")):
    for fam in "ABC":
        for line in (corpus / f"{fam}.jsonl").read_text().splitlines():
            r = json.loads(line)
            if r["basis"] in bases and r.get("term"):
                yield r


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--corpus", required=True, type=pathlib.Path)
    ap.add_argument("--max-steps", type=int, default=2000,
                    help="skip rows the corpus says need more object steps")
    ap.add_argument("--cap", type=int, default=200_000_000,
                    help="host contraction cap for one run")
    ap.add_argument("--program", type=pathlib.Path, default=PROGRAM,
                    help="the declared interpreter (default: six combinators)")
    ap.add_argument("--core", default="six", help="the interpreter's name")
    ap.add_argument("--bases", default="ski,sk,bckw",
                    help="which of the suite's bases to take rows from")
    ap.add_argument("--names", default="",
                    help="the program's names for the suite's combinators, "
                         "as B=Bluebird,K=Kestrel")
    ap.add_argument("--only", help="run only ids containing this")
    ap.add_argument("--tsv", type=pathlib.Path, help="write one line per row")
    a = ap.parse_args()

    print(f"skijack from {pathlib.Path(skijack.__file__).parent}")
    m = Machine(a.program, a.core)
    names = dict(x.split("=") for x in a.names.split(",") if x)
    have = [b for b in BIRDS if names.get(b, b) in m.ctors]
    print(f"the interpreter {a.core}: {m.exp.sizes[a.core]:,} atoms, "
          f"{len(m.ctors)} constructors")

    done = {}                 # (family, basis) -> [rows, object steps, host]
    skipped = {"steps": 0, "atoms": 0, "mode": 0}
    failures = []
    lines = []
    t0 = time.time()
    for r in rows(a.corpus, tuple(a.bases.split(","))):
        if a.only and a.only not in r["id"]:
            continue
        e = r["expect"]
        if e.get("steps") is None or e["steps"] > a.max_steps:
            skipped["steps"] += 1
            continue
        if r["mode"] != "nf" and e["status"] != "WHNF":
            skipped["mode"] += 1
            continue
        t = parse(r["term"])
        free = []
        for x in atoms(t, []):
            if x not in BIRDS and x not in free:
                free.append(x)
        if any(x in BIRDS and x not in have for x in atoms(t, [])):
            skipped["atoms"] += 1      # a combinator the language lacks
            continue
        if len(free) > len(INERT):
            skipped["atoms"] += 1
            continue
        table = dict(zip(free, INERT))
        table.update(names)
        back = {v: k for k, v in table.items()}
        m.useful = 0
        if r["mode"] == "whnf":
            steps, out = m.whnf(rename(t, table), r["fuel"], a.cap)
        else:
            steps, out = m.normalize(rename(t, table), r["fuel"], a.cap)
        if e["status"] == "FUEL":
            ok = steps is None
            why = "" if ok else f"finished in {steps} steps, expected to run out"
        elif steps is None:
            ok, why = False, "ran out of fuel"
        else:
            out = rename(out, back)
            ok, why = True, ""
            if steps != e["steps"]:
                ok, why = False, f"{steps} steps, expected {e['steps']}"
            elif "nf" in e and out != parse(e["nf"]):
                ok, why = False, f"result {show(out)[:60]}"
            elif "numeral" in e and out != church(e["numeral"]):
                ok, why = False, f"result {show(out)[:60]}, not the numeral"
            elif "head" in e and spine(out)[0] != e["head"]:
                ok, why = False, f"head {spine(out)[0]}"
        if not ok:
            failures.append((r["id"], why))
        if e["status"] != "FUEL":
            d = done.setdefault((r["family"], r["basis"]), [0, 0, 0])
            d[0] += 1
            d[1] += e["steps"]
            d[2] += m.useful
        else:
            done.setdefault((r["family"], "out of fuel"), [0, 0, 0])[0] += 1
        lines.append(f"{r['id']}\t{r['basis']}\t{e['status']}\t{e.get('steps')}"
                     f"\t{steps}\t{m.useful}\t{'ok' if ok else 'FAIL ' + why}")

    if a.tsv:
        a.tsv.write_text("\n".join(lines) + "\n")
    total = sum(d[0] for d in done.values())
    print(f"{total} rows run in {time.time() - t0:.0f}s; "
          f"{m.runs:,} runs of the interpreter, {m.contractions:,} host contractions")
    print(f"skipped: {skipped['steps']} over {a.max_steps} steps or with no count, "
          f"{skipped['atoms']} with a combinator the language lacks or more than {len(INERT)} free atoms, "
          f"{skipped['mode']} in a mode not handled")
    print(f"{'family':<8}{'basis':<13}{'rows':>6}{'object steps':>14}"
          f"{'host contractions':>20}{'per step':>10}")
    for (fam, basis), (n, s, h) in sorted(done.items()):
        per = f"{h / s:,.0f}" if s else ""
        print(f"{fam:<8}{basis:<13}{n:>6}{s:>14,}{h:>20,}{per:>10}")
    for i, why in failures:
        print(f"FAIL {i}: {why}")
    print("PASS" if not failures else f"FAIL ({len(failures)})")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
