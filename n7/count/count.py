"""For each gap type (h on V, h on W): count h-invariant r-subspaces of V, how many are isotropic for EVERY
h-equivariant beta (forced), and the structure of the rest (their linear isotropy conditions on beta).
Exact mod 7. Usage: python count.py m vparts wparts"""
import os as _os, sys as _sys; _sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))
import sys
from lib import *
m = int(sys.argv[1]); vparts = eval(sys.argv[2]); wparts = eval(sys.argv[3]); r = 7 - m
hV, DV = block_mat(vparts); hW, _ = block_mat(wparts)
d = len(hV)
forms = equivariant_space(hV, hW)
e = len(forms)
lev = invariant_subspaces([DV], d, r)
inv = lev[r]
forced = []; cond = {}
for U in inv:
    rows = isotropy_rows(forms, [list(u) for u in U])
    if not rows: forced.append(U); continue
    R, _ = rref(rows, e)
    cond.setdefault(R, []).append(U)
print("type", m, vparts, wparts, "d", d, "r", r, "e", e, "#inv r-spaces", len(inv),
      "forced", len(forced), "forced mod7", len(forced) % 7, "nonforced", len(inv) - len(forced),
      "distinct cond spaces", len(cond))
codims = {}
for R, Us in cond.items():
    codims.setdefault(len(R), []).append(len(Us))
print("  codim of condition -> list of group sizes:", {k: sorted(v) for k, v in sorted(codims.items())})
