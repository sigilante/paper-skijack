#!/usr/bin/env python3
"""What B and C would save: the front ends' sizes under two abstractions.

    PYTHONPATH=/path/to/skijack/python python3 checks/bc_size.py

Compiles the front ends' sources with ``skijack.spec0`` twice: as it
stands, and with its bracket abstraction replaced by the same algorithm
plus Turner's two rules,

    [x](E F) = B E [x]F    when x is not in E
    [x](E F) = C [x]E F    when x is not in F

and reports the atoms of each named term both ways.  Nothing else is
changed: lambda lifting, the recursion scheme and Y (written in S, K and
I) are the same, so the difference is what the two rules alone save.
With the two rules switched off, the code here must give front0's
terms the sizes the library's abstraction gives them, and the script
checks that.  The B C terms are only counted.  No SKIjack tool emits or runs them.
"""
from __future__ import annotations

import sys

sys.setrecursionlimit(1_000_000)

from aviary_kernel.terms import App, Atom  # noqa: E402

import skijack  # noqa: E402
from skijack import spec0  # noqa: E402
from skijack.selfhost import run0, run1  # noqa: E402

S, K, I, B, C = (Atom(n) for n in "SKIBC")


closed = {}                 # id -> True when the term holds no variable at all
keep = []                   # terms whose ids are cached, held so ids stay valid


def is_closed(t) -> bool:
    k = id(t)
    if k not in closed:
        closed[k] = (not t.name.startswith("\x00v:")) if isinstance(t, Atom) \
            else (is_closed(t.fn) and is_closed(t.arg))
        keep.append(t)
    return closed[k]


BC = True                   # False: the same code with the two rules off


def abstract_bc(x: str, body):
    has = {}

    def free(t) -> bool:
        if is_closed(t):
            return False
        k = id(t)
        if k not in has:
            has[k] = (t.name == x) if isinstance(t, Atom) else (free(t.fn) or free(t.arg))
        return has[k]

    memo = {}

    def go(t):
        k = id(t)
        if k in memo:
            return memo[k]
        if not free(t):
            r = App(K, t)
        elif isinstance(t, Atom):
            r = I
        elif isinstance(t.arg, Atom) and t.arg.name == x and not free(t.fn):
            r = t.fn
        elif BC and not free(t.fn):
            r = App(App(B, t.fn), go(t.arg))
        elif BC and not free(t.arg):
            r = App(App(C, go(t.fn)), t.arg)
        else:
            r = App(App(S, go(t.fn)), go(t.arg))
        memo[k] = r
        return r

    return go(body)


def atoms(t, memo):
    k = id(t)
    if k not in memo:
        memo[k] = 1 if isinstance(t, Atom) else atoms(t.fn, memo) + atoms(t.arg, memo)
    return memo[k]


def sizes(source: str):
    terms = run0.reference(source)
    m = {}
    return {n: atoms(t, m) for n, t in terms.items()}, terms


def main() -> int:
    print(f"skijack from {skijack.__file__}")
    plain_abs = spec0.bracket_abstract
    for label, path in (("front0", run0.FRONT), ("front1", run1.FRONT)):
        src = path.read_text()
        spec0.bracket_abstract = plain_abs
        ski, _ = sizes(src)
        spec0.bracket_abstract = abstract_bc
        if label == "front0":
            # with the two rules off, this code must give the library's terms
            global BC
            BC = False
            off, _ = sizes(src)
            BC = True
            assert off == ski, "the abstraction here is not the library's"
            print("  with B and C off, the sizes are the library's: yes")
        bc, _ = sizes(src)
        spec0.bracket_abstract = plain_abs
        assert ski.keys() == bc.keys()
        tot_s, tot_b = sum(ski.values()), sum(bc.values())
        print(f"{label}: {len(ski)} names")
        print(f"  front:      S K I {ski['front']:>12,}   with B C {bc['front']:>12,}"
              f"   ratio {ski['front'] / bc['front']:.2f}")
        print(f"  all names:  S K I {tot_s:>12,}   with B C {tot_b:>12,}"
              f"   ratio {tot_s / tot_b:.2f}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
