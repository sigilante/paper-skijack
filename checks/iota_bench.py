#!/usr/bin/env python3
"""A declared interpreter for Barker's Iota against combinator-benchmarks.

    PYTHONPATH=/path/to/skijack/python \\
      python3 checks/iota_bench.py --corpus /path/to/combinator-benchmarks/corpus

``checks/bckw/iota.ascii.ski`` declares an object language whose programs
are written with one combinator, X, with the rule ``X a = a S K``.  The
suite has no rows in Iota, so this script makes them: it takes the rows
of families A, B and C written over S, K and I and spells each
combinator in X,

    I = X X        K = X (X (X X))        S = X (X (X (X X)))

and runs the declared interpreter on the result, to normal form, as
``bckw_bench.py`` does.  Two things are compared:

* the step count and the normal form, with a small normal-order reducer
  for {X, S, K} written in this file.  It is not independent of the
  author, and it is the only oracle for the counts;
* the normal form with the one the suite expects of the original row,
  when that normal form has no I in it (S and K spelled in X normalize
  to S and K, but I has no normal form of its own here).  This oracle
  is the suite's.

Rows that need more than ``--max-steps`` Iota steps are skipped.
"""
from __future__ import annotations

import argparse
import pathlib
import sys
import time

sys.setrecursionlimit(1_000_000)
HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

from bckw_bench import Machine, atoms, church, parse, rename, rows, show, spine  # noqa: E402

XX = ("X", "X")
SPELL = {"I": XX, "K": ("X", ("X", XX)), "S": ("X", ("X", ("X", XX)))}
INERT = tuple(f"V{i}" for i in range(7))


def unwind(t):
    args = []
    while not isinstance(t, str):
        args.append(t[1])
        t = t[0]
    return t, args            # args outermost first


def build(head, args):
    for a in reversed(args):
        head = (head, a)
    return head


def reference(t, budget):
    """Normal order to normal form over {X, S, K}: (steps, term), or
    (None, None) when it takes more than ``budget`` steps.  Head
    reduction first, then each argument left to right."""
    steps = 0
    while True:
        head, args = unwind(t)
        n = len(args)
        if head == "X" and n >= 1:
            t = build(((args[-1], "S"), "K"), args[:-1])
        elif head == "K" and n >= 2:
            t = build(args[-1], args[:-2])
        elif head == "S" and n >= 3:
            a, b, c = args[-1], args[-2], args[-3]
            t = build(((a, c), (b, c)), args[:-3])
        else:
            break
        steps += 1
        if steps > budget:
            return None, None
    head, args = unwind(t)
    out = head
    for a in reversed(args):
        s, nf = reference(a, budget - steps)
        if s is None:
            return None, None
        steps += s
        out = (out, nf)
    return steps, out


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--corpus", required=True, type=pathlib.Path)
    ap.add_argument("--max-steps", type=int, default=2000)
    ap.add_argument("--cap", type=int, default=200_000_000)
    a = ap.parse_args()

    m = Machine(HERE / "bckw" / "iota.ascii.ski", "iota")
    print(f"the interpreter iota: {m.exp.sizes['iota']:,} atoms, "
          f"{len(m.ctors)} constructors")
    ran = long = suite = 0
    obj = host = 0
    failures = []
    t0 = time.time()
    for r in rows(a.corpus, ("ski", "sk")):
        e = r["expect"]
        if r["mode"] != "nf" or e["status"] == "FUEL":
            continue
        t = parse(r["term"])
        free = []
        for x in atoms(t, []):
            if x not in SPELL and x not in free:
                free.append(x)
        if len(free) > len(INERT):
            continue
        table = dict(zip(free, INERT))
        back = {v: k for k, v in table.items()}
        table.update(SPELL)
        it = rename(t, table)
        want_steps, want = reference(it, a.max_steps)
        if want_steps is None:
            long += 1
            continue
        m.useful = 0
        steps, out = m.normalize(it, want_steps + 1, a.cap)
        ran += 1
        why = ""
        if steps != want_steps:
            why = f"{steps} steps, the reference reducer took {want_steps}"
        elif out != want:
            why = f"result {show(out)[:60]}"
        else:
            obj += steps
            host += m.useful
            given = parse(e["nf"]) if "nf" in e else \
                church(e["numeral"]) if "numeral" in e else None
            if given is not None and "I" not in atoms(given, []):
                suite += 1
                if rename(out, back) != given:
                    why = f"result {show(rename(out, back))[:60]}, the suite expects {e.get('nf', 'a numeral')[:40]}"
        if why:
            failures.append((r["id"], why))
    print(f"{ran} rows run in {time.time() - t0:.0f}s, {long} skipped as over "
          f"{a.max_steps} Iota steps; {m.runs:,} runs of the interpreter")
    print(f"steps and normal form agree with the reference reducer on "
          f"{ran - len(failures)} rows; of those the suite's own normal form "
          f"was comparable on {suite}")
    if obj:
        print(f"{obj:,} object steps, {host:,} host contractions at the least "
              f"fuel, {host / obj:,.0f} per step")
    for i, why in failures:
        print(f"FAIL {i}: {why}")
    print("PASS" if not failures else f"FAIL ({len(failures)})")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
