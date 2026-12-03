"""Lean's front end against skijack on edge programs of mutual recursion and on
random SKIjack-0 programs (the generator of skijack's tests/test_spec0.py).

    cd SKIJACK/python && PYTHONPATH=. python3 PAPER/checks/lean_random.py [N]

FRONT below names lean-ski's built `front` executable.  The files of
edge/ are the programs the review of lean-ski's mutual recursion wrote;
birds.ski is expected to differ (a redeclared combinator name in a cycle,
a known defect of the Lean port).
"""
import sys, random, subprocess, tempfile, os
sys.setrecursionlimit(10**6)
sys.path.insert(0, 'tests'); sys.path.insert(0, '../paper/checks')
import skijack
from test_spec0 import _program
from lean_agree import prefix
FRONT='/Users/neal/Code/ski/lean-ski/.lake/build/bin/front'
EDGES = {
 "even/odd and a 3-cycle": "nat  === Zero | Suc nat\nbool === Yes | No\neven n = n |> { Zero Yes ; Suc k (odd k) }\nodd  n = n |> { Zero No ; Suc k (even k) }\na3 n = n |> { Zero Zero ; Suc k (Suc (b3 k)) }\nb3 n = n |> { Zero Zero ; Suc k (c3 k) }\nc3 n = n |> { Zero Zero ; Suc k (a3 k) }\n",
 "in a core": "nat === Zero | Suc nat\nbool === Yes | No\nc := {\n  ev n = n |> { Zero Yes ; Suc m (od m) }\n  od n = n |> { Zero No ; Suc m (ev m) }\n}\n",
 "member also self-recursive": "nat === Zero | Suc nat\nf n = n |> { Zero Zero ; Suc k (g (f k)) }\ng n = n |> { Zero Zero ; Suc k (f (g k)) }\n",
 "lambda captures a member": "nat === Zero | Suc nat\nf n = (\\x. g x) n\ng n = n |> { Zero Zero ; Suc k (f k) }\n",
 "lambda captures binder and member": "nat === Zero | Suc nat\nf n m = (\\x. g x n) m\ng n m = n |> { Zero m ; Suc k (f k m) }\n",
 "group used by a later equation and definition": "nat === Zero | Suc nat\nh n = f (Suc n)\nf n = n |> { Zero Zero ; Suc k (g k) }\ng n = n |> { Zero Zero ; Suc k (f k) }\nd := h Zero\n",
 "two groups, one naming the other": "nat === Zero | Suc nat\na n = n |> { Zero Zero ; Suc k (b k) }\nb n = n |> { Zero (p Zero) ; Suc k (a k) }\np n = n |> { Zero Zero ; Suc k (q k) }\nq n = n |> { Zero Zero ; Suc k (p k) }\n",
 "member with no binders": "nat === Zero | Suc nat\nf = g\ng n = n |> { Zero Zero ; Suc k (f k) }\n",
 "cycle through a definition (refused)": "nat === Zero | Suc nat\nf x = d\nd := f\n",
}
def lean(src):
    with tempfile.NamedTemporaryFile('w', suffix='.ski', delete=False) as f: f.write(src)
    try: out = subprocess.run([FRONT, f.name, 'ascii'], capture_output=True, text=True).stdout.splitlines()
    finally: os.unlink(f.name)
    if out[0] == 'compile refused': return None
    n = int(out[0].split()[2]); d = {}
    for l in out[1:1+n]:
        k, t = l.split(' ', 1); d.setdefault(k, t)
    return d
def py(src):
    try: e = skijack.compile(src, lexicon='ascii', check=False)
    except skijack.SkijackError: return None
    except RecursionError: return 'limit'
    return {k: prefix(t) for k, t in e.terms.items()}
bad = 0
for name, src in EDGES.items():
    a, b = lean(src), py(src)
    ok = a == b
    print(f"edge {name}: {'both refuse' if ok and a is None else 'same' if ok else 'DIFFER'}")
    if not ok:
        bad += 1
        if a and b: print('   ', sorted(set(a)^set(b))[:6], [k for k in a if k in b and a[k]!=b[k]][:6])
        else: print('   lean', a is None, 'py', b is None)
import glob
ident = refuse = 0
for f in sorted(glob.glob(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'edge', '*.ski'))):
    src = open(f).read(); a, b = lean(src), py(src)
    if a == b:
        ident += a is not None; refuse += a is None
    else:
        bad += 1; print('edge file DIFFERS:', os.path.basename(f))
print(f"edge files: {ident} identical, {refuse} refused by both")
rng = random.Random(20260928); groups = same = refused = 0
N = int(sys.argv[1]) if len(sys.argv) > 1 else 1000
for i in range(N):
    src = _program(rng); a, b = lean(src), py(src)
    if a == b:
        same += 1; refused += a is None
        if b: groups += any('Group' in k or 'group' in k for k in skijack.compile(src, lexicon='ascii', check=False).env.definitions)
    else:
        bad += 1
        if bad < 4: print('DIFFER on random', i, '\n', src)
print(f"random: {same} of {N} agree ({refused} refused by both, {groups} with a mutual group)")
print('PASS' if not bad else f'FAIL ({bad})')
