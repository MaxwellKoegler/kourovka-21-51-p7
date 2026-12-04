"""Reproduce the original X2 control's exact system (3 cubic points + extra isotropic C(x)e_3) with my solver."""
from math import comb
from jac_i4 import solve, tensor
pts = [[1, i, comb(i, 2) % 7, comb(i, 3) % 7] for i in range(7)]
Ts = [[tensor(c, l) for c in ([1, 0], [0, 1])] for l in pts[:3] + [[0, 0, 0, 1]]]
d, sols, im, _ = solve(2, 4, Ts, range(4))
print("orig-style X2 control: dimV=%d #sol=%d imgdim=%d" % (d, len(sols), im))
