#!/usr/bin/env python3
"""Compare lean-ski's front end with skijack's on a source file.

    python3 checks/lean_agree.py --front /path/to/lean-ski/.lake/build/bin/front FILE...

The ``skijack`` this imports is whichever Python finds first: set
``PYTHONPATH`` to a checkout's ``python`` directory to check that checkout
and not an installed release.

`front FILE ascii` (lean-ski `bench/Front.lean`) prints every name and its
term in prefix form, as the Lean function `Front.compileWith` computes it
in compiled code.  This script compiles FILE with `skijack` (checking on)
and compares names and terms, term for term.
"""
import argparse, hashlib, subprocess, sys

sys.setrecursionlimit(1_000_000)
import skijack
from aviary_kernel.terms import App


def prefix(t):
    out, stack = [], [t]
    while stack:
        x = stack.pop()
        if isinstance(x, App):
            out.append("`")
            stack.append(x.arg)
            stack.append(x.fn)
        else:
            out.append(x.name)
    return "".join(out)


def lean_terms(front, path):
    p = subprocess.run([front, path, "ascii"], capture_output=True, text=True)
    lines = p.stdout.splitlines()
    assert lines and lines[0].startswith("compile "), p.stderr[:300]
    if lines[0] == "compile refused":
        return None, lines
    n = int(lines[0].split()[2])
    rows = [l.split(" ", 1) for l in lines[1:1 + n]]
    return rows, lines[1 + n:]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--front", required=True)
    ap.add_argument("files", nargs="+")
    a = ap.parse_args()
    bad = 0
    for f in a.files:
        rows, rest = lean_terms(a.front, f)
        text = open(f).read()
        try:
            want = skijack.compile(text, lexicon="ascii").terms
        except skijack.SkijackError as e:
            want = None
        if rows is None or want is None:
            ok = rows is None and want is None
            print(f"{f}: {'both refuse' if ok else 'ONE REFUSES'}")
            bad += not ok
            continue
        lean = {}
        for n, t in rows:
            lean.setdefault(n, t)
        names_ok = set(lean) == set(want)
        differ = [n for n in want if n in lean and lean[n] != prefix(want[n])]
        atoms = sum(lean[n].count("S") + lean[n].count("K") + lean[n].count("I") for n in lean)
        print(f"{f}: Lean {len(lean)} names, skijack {len(want)}; "
              f"names {'same' if names_ok else 'DIFFER'}; "
              f"{len(want) - len(differ)} of {len(want)} terms identical ({atoms:,} atoms in all); "
              f"Lean's checker: {rest[0] if rest else '?'}")
        if not names_ok:
            print("  only Lean:", sorted(set(lean) - set(want))[:8], " only skijack:", sorted(set(want) - set(lean))[:8])
        if differ:
            print("  differ:", differ[:10])
        bad += (not names_ok) + bool(differ)
    print("PASS" if not bad else f"FAIL ({bad})")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
