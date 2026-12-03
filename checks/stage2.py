#!/usr/bin/env python3
"""The second-stage check of the paper's self-hosting section.

    python3 checks/stage2.py --avon /path/to/avon/build/avon

Stage 1 runs the front end as the Python compiler built it, on the front
end's own source, and keeps the terms it emits (``avon front0 --emit``).
Stage 2 loads the *emitted* compiler and the *emitted* templates and runs
them on the same source.  The check is that stage 2's output is stage 1's:
the same names in the same order with the same structural hashes, the same
emitted terms and the same emitted templates, byte for byte.

Between the stages this script only re-serializes: it reads the DAG text of
``terms.tsv`` and writes Avon's SKIT container.  No compiler runs in Python
between stage 1 and stage 2, and stage 2 reads no file Python's compiler
wrote.

It also runs front0 as front1 emitted it, by plain graph reduction with no
templates and no jets, on front0's own source.

The ``skijack`` this imports is whichever Python finds first: set
``PYTHONPATH`` to a checkout's ``python`` directory to check that checkout
and not an installed release.

Needs the ``skijack`` package (for the SKIT writer and the stage-1 term) and
an Avon binary.
"""
from __future__ import annotations

import argparse
import filecmp
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import time

sys.setrecursionlimit(1_000_000)

from aviary_kernel.terms import App  # noqa: E402

from skijack.export import jam  # noqa: E402
from skijack.selfhost import run0, run1  # noqa: E402

NAMES = ("front", "SCons", "SNil", "Code", "Lo", "Hi")


def leaves():
    """The three atoms, taken from a compiled term so they are the
    package's own objects."""
    found = {}
    stack = [run0.compiled()["front"]]
    seen = set()
    while stack and len(found) < 3:
        t = stack.pop()
        if id(t) in seen:
            continue
        seen.add(id(t))
        if isinstance(t, App):
            stack.append(t.fn)
            stack.append(t.arg)
        else:
            found[t.name] = t
    return found


def read_dag(text: str, atom):
    """A term from ``dag 0=S 1=K 2=1.0 ... @n``, sharing kept."""
    words = text.split()
    assert words[0] == "dag" and words[-1].startswith("@"), text[:60]
    node = {}
    for w in words[1:-1]:
        i, rhs = w.split("=")
        if rhs in atom:
            node[i] = atom[rhs]
        else:
            f, x = rhs.split(".")
            node[i] = App(node[f], node[x])
    return node[words[-1][1:]]


def run(avon: str, args, source: pathlib.Path):
    t0 = time.time()
    p = subprocess.run([avon, "front0", *args, str(source)],
                       capture_output=True, text=True)
    m = re.search(r"^contractions (\d+)$", p.stderr, re.M)
    if p.returncode != 0 or not m:
        raise SystemExit(f"avon front0 failed: {p.stderr.strip()[:600]}")
    rows = [tuple(line.split("\t")) for line in p.stdout.splitlines()]
    return rows, int(m.group(1)), time.time() - t0


def term_dir_from(emitted: pathlib.Path, out: pathlib.Path, atom, with_templates: bool):
    """Avon's term directory, from an --emit directory and nothing else."""
    out.mkdir()
    want = set(NAMES)
    for line in (emitted / "terms.tsv").read_text().splitlines():
        name, _hash, dag = line.split("\t")
        if name in want:
            (out / f"{name}.skit").write_bytes(jam(read_dag(dag, atom)))
            want.discard(name)
    if want:
        raise SystemExit(f"the emitted terms lack {sorted(want)}")
    if with_templates:
        for f in ("templates.tsv", "template_terms.tsv"):
            shutil.copy(emitted / f, out / f)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--avon", required=True)
    ap.add_argument("--keep", help="keep the working files in this directory")
    a = ap.parse_args()
    work = pathlib.Path(a.keep or tempfile.mkdtemp(prefix="stage2-"))
    work.mkdir(parents=True, exist_ok=True)
    atom = leaves()
    fail = 0

    # ---- front1 on its own source
    src1 = run1.FRONT
    d1 = run1.term_dir()                       # Python's front1 and templates
    e1, e2 = work / "emit1", work / "emit2"
    for e in (e1, e2):
        shutil.rmtree(e, ignore_errors=True)
        e.mkdir()
    rows1, steps1, secs1 = run(a.avon, [f"--templates={d1}", "--data", f"--emit={e1}", str(d1)], src1)
    print(f"stage 1: Python-built front1 on its source: {len(rows1)} names, "
          f"{steps1:,} contractions, {secs1:.0f}s")

    d2 = work / "dir2"
    shutil.rmtree(d2, ignore_errors=True)
    term_dir_from(e1, d2, atom, with_templates=True)
    rows2, steps2, secs2 = run(a.avon, [f"--templates={d2}", "--data", f"--emit={e2}", str(d2)], src1)
    print(f"stage 2: emitted front1, emitted templates, on its source: {len(rows2)} names, "
          f"{steps2:,} contractions, {secs2:.0f}s")

    same_rows = rows1 == rows2
    same_files = {f: filecmp.cmp(e1 / f, e2 / f, shallow=False)
                  for f in ("terms.tsv", "templates.tsv", "template_terms.tsv")}
    print(f"  names and hashes, in order: {'same' if same_rows else 'DIFFER'}")
    for f, ok in same_files.items():
        print(f"  {f}: {'byte-identical' if ok else 'DIFFER'}")
    fail += (not same_rows) + sum(not ok for ok in same_files.values())

    # ---- front0, as front1 emits it, by plain graph reduction
    src0 = run0.FRONT
    e0 = work / "emit0"
    shutil.rmtree(e0, ignore_errors=True)
    e0.mkdir()
    rows0, steps0, secs0 = run(a.avon, [f"--templates={d2}", "--data", f"--emit={e0}", str(d2)], src0)
    print(f"front0's source compiled by the emitted front1: {len(rows0)} names, "
          f"{steps0:,} contractions, {secs0:.0f}s")
    d0 = work / "dir0"
    shutil.rmtree(d0, ignore_errors=True)
    term_dir_from(e0, d0, atom, with_templates=False)
    rows0b, steps0b, secs0b = run(a.avon, [str(d0)], src0)      # no templates, no jets
    print(f"that front0 on its own source, no templates, no jets: {len(rows0b)} names, "
          f"{steps0b:,} contractions, {secs0b:.0f}s")
    ok0 = rows0 == rows0b
    print(f"  names and hashes, in order: {'same' if ok0 else 'DIFFER'}")
    fail += not ok0

    # ---- and against Python's, for the record
    ref0 = run0.reference(src0.read_text())
    from skijack.dictionary import structural_hash
    want0 = {n: structural_hash(t) for n, t in ref0.items()}
    ok_py = dict(rows0b) == want0
    print(f"  against the Python implementation's hashes: {'same' if ok_py else 'DIFFER'}")
    fail += not ok_py

    if not a.keep:
        shutil.rmtree(work, ignore_errors=True)
    print("PASS" if not fail else f"FAIL ({fail})")
    return 1 if fail else 0


if __name__ == "__main__":
    sys.exit(main())
