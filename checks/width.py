#!/usr/bin/env python3
"""What the width of the object type costs a generated interpreter.

    PYTHONPATH=/path/to/skijack/python python3 checks/width.py

Generates the default interpreter for S, K and I with 0, 3 and 10 inert
leaves added (4, 7 and 14 constructors), runs each on the same four
terms, and prints, for each term: object steps, host contractions at the
least sufficient fuel, and contractions per step.  Reduction is without
sharing, by whichever reducer ``fast_reduce`` is set to use.

Expected (the figures quoted in the paper):

    4 ctors   I K: 345      2 2 2 K S: 45 steps, 768 per step
    7 ctors   I K: 450      2 2 2 K S: 45 steps, 929 per step
    14 ctors  I K: 695      2 2 2 K S: 45 steps, 1,307 per step
"""
from __future__ import annotations

import re
import sys

sys.setrecursionlimit(1_000_000)

from aviary_kernel.terms import App, Atom  # noqa: E402

import skijack  # noqa: E402
from skijack.probe import fast_reduce  # noqa: E402
from skijack.quote import Encoder  # noqa: E402
from skijack.run import _fresh_env  # noqa: E402

TWO = "(S (S (K S) K) I)"
TERMS = {
    "I K": "I K",
    "S K K K": "S K K K",
    "2 2 K S": f"{TWO} {TWO} K S",
    "2 2 2 K S": f"{TWO} {TWO} {TWO} K S",
}
EXPECT = {4: (345, 45, 768), 7: (450, 45, 929), 14: (695, 45, 1307)}


def program(inert: int) -> str:
    vs = [f"V{i}" for i in range(inert)]
    return ("term === S | K | I | " + "".join(v + " | " for v in vs)
            + "App term term\nmaybe === Nothing | Just term\nw := {\n"
            + " stepS args = args Nothing stepS1\n"
            + "".join(f" step{v} args = Nothing\n" for v in vs)
            + "}\nex := w |- <I K>@3\n")


def parse(text: str):
    toks = re.findall(r"[()]|\w", text)
    pos = 0

    def expr():
        nonlocal pos
        t = None
        while pos < len(toks) and toks[pos] != ")":
            if toks[pos] == "(":
                pos += 1
                a = expr()
                pos += 1
            else:
                a = toks[pos]
                pos += 1
            t = a if t is None else (t, a)
        return t

    return expr()


def measure(exp, t):
    """(object steps, host contractions) at the least fuel that answers."""
    enc = Encoder(exp.object_type, exp.term)

    def datum(t):
        if isinstance(t, str):
            return enc.leaf(t)
        return App(App(enc.app_term, datum(t[0])), datum(t[1]))

    numeral = next(iter(exp.level1.values())).numeral
    d = datum(t)
    for fuel in range(1, 400):
        x = App(App(App(App(exp.terms["w"], numeral(fuel)), d),
                    Atom("\x00nothing")), Atom("\x00just"))
        r = fast_reduce(x, _fresh_env(), whnf_only=True,
                        max_steps=10_000_000, max_size=None)
        head = r.term
        while isinstance(head, App):
            head = head.fn
        if head.name == "\x00just":
            return fuel - 1, r.steps
    raise RuntimeError("no answer within 400 units of fuel")


def main() -> int:
    ok = True
    for inert in (0, 3, 10):
        exp = skijack.compile(program(inert), "ascii")
        n = inert + 4
        got = {k: measure(exp, parse(t)) for k, t in TERMS.items()}
        print(f"{n} constructors, {exp.sizes['w']:,} atoms")
        for k, (steps, host) in got.items():
            print(f"  {k:<12}{steps:>4} steps{host:>10,} contractions"
                  f"{round(host / steps):>8,} per step")
        one, steps, per = EXPECT[n]
        s45, h45 = got["2 2 2 K S"]
        if (got["I K"][1], s45, round(h45 / s45)) != (one, steps, per):
            ok = False
    print("PASS" if ok else "FAIL: figures differ from those in the paper")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
