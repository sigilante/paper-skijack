#!/usr/bin/env python3
"""The fixed point of front0, decided by a term.

    AVON=/path/to/avon PYTHONPATH=/path/to/skijack/python \\
      python3 checks/fixed_inside.py [--write DIR]

The check of the paper's self-hosting section is made by the host: it
reads what the front end emits, rebuilds the terms and compares hashes.
This script makes a narrower check inside the calculus.  It appends a
few declarations to the source of ``front0`` (``ADDED`` below): an
object type (with the outcome type the compiler requires beside it,
unused here), an equality between an emitted term and a quoted one, the
quotation ``<front>`` of the front end's own compiled term, and

    fixed s = "front s emits, under the name front, data equal to <front>"

``fixed`` compiles to a closed S K I term.  Applied to the characters of
the *unmodified* source of ``front0`` it reduces to ``Yes`` or ``No``,
and the host reads that one Boolean by applying it to two atoms.

Controls: the same term applied to the source with one equation changed
must answer ``No``; on that source ``front`` must still succeed and emit
an entry named ``front`` (``reach``), so that the ``No`` comes from the
comparison and not from a refusal; and ``same`` must tell two small
terms apart.  The Yes/No decisions use no hash; the script uses one
only to confirm that the additions leave the term ``front`` unchanged.

What this does not show: it compares one name, ``front``, of the 492;
the host still builds the input and reads the answer; and the reducer
shares subterms (``SKIJACK_AVON_STRATEGY=share`` is set here).
"""
from __future__ import annotations

import os
import pathlib
import sys
import time

os.environ.setdefault("SKIJACK_REDUCER", "avon")
os.environ.setdefault("SKIJACK_AVON_STRATEGY", "share")
sys.setrecursionlimit(1_000_000)

from aviary_kernel.terms import App, Atom  # noqa: E402

import skijack  # noqa: E402
from skijack.dictionary import structural_hash  # noqa: E402
from skijack.probe import fast_reduce  # noqa: E402
from skijack.run import _fresh_env  # noqa: E402

FRONT = pathlib.Path(skijack.__file__).parent / "selfhost" / "front0.ascii.ski"


def name_literal(text: str) -> str:
    out = "NNil"
    for ch in reversed(text):
        bits = " ".join("Hi" if (ord(ch) >> i) & 1 else "Lo" for i in range(6, -1, -1))
        out = f"(NCons (Code {bits}) {out})"
    return out


ADDED = f"""
term === S | K | I | App term term
maybe === Nothing | Just term
eqName a b = a |> {{ NNil (b |> {{ NNil Yes ; NCons d s No }}) ; NCons c r (b |> {{ NNil No ; NCons d s (andB (eqCode c d) (eqName r s)) }}) }}
same t q = t |> {{ TS (q |> {{ S Yes ; K No ; I No ; App g y No }}) ; TK (q |> {{ S No ; K Yes ; I No ; App g y No }}) ; TI (q |> {{ S No ; K No ; I Yes ; App g y No }}) ; TV n No ; TA p (p |> {{ Ap e f (q |> {{ S No ; K No ; I No ; App g y (same e g |> {{ Yes (same f y) ; No No }}) }}) }}) }}
quoted := <front>
small := <S K>
nameFront := {name_literal("front")}
pick n q os = os |> {{ ONil No ; OCons m t r (eqName n m |> {{ Yes (same t q) ; No (pick n q r) }}) }}
fixed s = front s |> {{ ROk os (pick nameFront quoted os) ; RErr No }}
ctlYes = same (TA (Ap TS TK)) small
ctlNo = same (TA (Ap TS TI)) small
found n os = os |> {{ ONil No ; OCons m t r (eqName n m |> {{ Yes Yes ; No (found n r) }}) }}
reach s = front s |> {{ ROk os (found nameFront os) ; RErr No }}
"""


def main() -> int:
    text = FRONT.read_text()
    plain = skijack.compile(text, lexicon="ascii")
    exp = skijack.compile(text + ADDED, lexicon="ascii")
    same_front = structural_hash(exp.terms["front"]) == structural_hash(plain.terms["front"])
    print(f"skijack from {pathlib.Path(skijack.__file__).parent}")
    print(f"front: {plain.sizes['front']:,} atoms; with the additions it is "
          f"{'the same term' if same_front else 'A DIFFERENT TERM'}")
    print(f"fixed: {exp.sizes['fixed']:,} atoms; same: {exp.sizes['same']:,} atoms")
    env = _fresh_env()
    yes, no = Atom("\x00yes"), Atom("\x00no")

    def source(s: str):
        t = exp.terms["SNil"]
        code, lo, hi, cons = (exp.terms[k] for k in ("Code", "Lo", "Hi", "SCons"))
        for ch in reversed(s):
            c = code
            for i in range(6, -1, -1):
                c = App(c, hi if (ord(ch) >> i) & 1 else lo)
            t = App(App(cons, c), t)
        return t

    def ask(term):
        t0 = time.time()
        r = fast_reduce(App(App(term, yes), no), env, whnf_only=True,
                        max_steps=None, max_size=None)
        ans = "Yes" if r.term is yes else "No" if r.term is no else f"? ({r.status.name})"
        return ans, r.steps, time.time() - t0

    ok = same_front
    for label, term, want in (
            ("control: same (S K) <S K>", exp.terms["ctlYes"], "Yes"),
            ("control: same (S I) <S K>", exp.terms["ctlNo"], "No"),
            ("fixed, on front0's source", App(exp.terms["fixed"], source(text)), "Yes"),
            ("fixed, on the source with one equation changed",
             App(exp.terms["fixed"], source(changed(text))), "No"),
            ("control: front accepts the changed source and emits an entry named front",
             App(exp.terms["reach"], source(changed(text))), "Yes")):
        ans, steps, secs = ask(term)
        good = ans == want
        ok = ok and good
        print(f"{label}: {ans} after {steps:,} contractions, {secs:.0f}s"
              f"{'' if good else '   <-- expected ' + want}")
    if len(sys.argv) > 2 and sys.argv[1] == "--write":
        write(pathlib.Path(sys.argv[2]), text, exp, source(text))
    print("PASS" if ok else "FAIL")
    return 0 if ok else 1


def write(out: pathlib.Path, text: str, exp, src) -> None:
    """The program and its terms as files, for examination without this
    script: the source, the term ``fixed``, and ``fixed`` applied to the
    characters of front0's source, both in Avon's SKIT container."""
    from skijack.export import jam
    out.mkdir(parents=True, exist_ok=True)
    (out / "fixed.ascii.ski").write_text(text + ADDED)
    (out / "front0.ascii.ski").write_text(text)
    (out / "fixed.skit").write_bytes(jam(exp.terms["fixed"]))
    (out / "fixed-on-front0.skit").write_bytes(jam(App(exp.terms["fixed"], src)))
    (out / "yes.skit").write_bytes(jam(exp.terms["Yes"]))
    (out / "no.skit").write_bytes(jam(exp.terms["No"]))
    for f in sorted(out.iterdir()):
        print(f"wrote {f} ({f.stat().st_size:,} bytes)")


def changed(text: str) -> str:
    """The source with ``andB`` made to answer its first argument: still a
    program front0 accepts, whose ``front`` is another term."""
    old = "andB a b = a |> { Yes b ; No No }"
    assert text.count(old) == 1
    return text.replace(old, "andB a b = a |> { Yes a ; No No }")


if __name__ == "__main__":
    sys.exit(main())
