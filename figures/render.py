"""Render a SKIjack term with the spiral notation of artifact-metacircular-ski/figures.py
(its drawing code is loaded as is, without the part that loads that artifact's own terms).

    PYTHONPATH=<skijack>/python python3 render.py PROGRAM NAME OUTPREFIX [WEIGHT]

writes OUTPREFIX-spiral.svg and OUTPREFIX-full.svg.  With WEIGHT (say 3) it also writes
OUTPREFIX-full-heavy.svg: the every-atom disc with strokes WEIGHT times as wide, leaves
0.6 WEIGHT times as large, and a white ground, for viewing at small sizes."""
import re, sys, pathlib
sys.setrecursionlimit(10_000_000)
import os
# figures.py of the ski-in-ski artifact: FIGURES_PY, or a checkout beside the skijack one
src = pathlib.Path(os.environ.get("FIGURES_PY") or
                   pathlib.Path(__file__).resolve().parents[3] / "artifact-metacircular-ski" / "figures.py").read_text()
a = src.index("_buf = io.StringIO()"); b = src.index("# ---- palette and geometry")
ns = {"__name__": "figures_lib"}
exec(compile(src[:a] + src[b:], "figures.py", "exec"), ns)
import skijack
prog, name, out = sys.argv[1], sys.argv[2], sys.argv[3]
exp = skijack.compile(pathlib.Path(prog).read_text(), "ascii")
t = exp.terms[name]
n = ns["single"](t, f"{name}: {exp.sizes[name]:,} atoms, spiral view", out + "-spiral.svg")
print("spiral leaves drawn:", n, "of", exp.sizes[name])
ns["full"](t, f"{name}: every atom, {exp.sizes[name]:,} atoms", out + "-full.svg")

if len(sys.argv) > 4:
    w = float(sys.argv[4]); lw = 0.6 * w
    num = lambda x: f"{x:.3f}"
    svg = pathlib.Path(out + "-full.svg").read_text()
    svg = re.sub(r'stroke-width="([\d.]+)"', lambda m: f'stroke-width="{num(float(m[1]) * w)}"', svg)
    svg = re.sub(r' r="([\d.]+)"', lambda m: f' r="{num(float(m[1]) * lw)}"', svg)
    def rect(m):
        x, y, wd, ht = (float(m[i]) for i in range(1, 5))
        cx, cy, sd = x + wd / 2, y + ht / 2, wd * lw
        return f'<rect x="{num(cx - sd / 2)}" y="{num(cy - sd / 2)}" width="{num(sd)}" height="{num(sd)}"'
    svg = re.sub(r'<rect x="(-?[\d.]+)" y="(-?[\d.]+)" width="([\d.]+)" height="([\d.]+)"', rect, svg)
    vb = re.search(r'viewBox="(\S+) (\S+) (\S+) (\S+)"', svg)
    ground = f'<rect x="{vb[1]}" y="{vb[2]}" width="{vb[3]}" height="{vb[4]}" fill="#FFFFFF"/>\n'
    svg = svg.replace("</title>\n", "</title>\n" + ground, 1)
    pathlib.Path(out + "-full-heavy.svg").write_text(svg)
