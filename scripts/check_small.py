"""(C1) gamma-lemma, (C4) conic triples, (C5) chain lemma for L_5/L_6 rotations, all over Z/7, exact."""
from itertools import combinations
p = 7
# (C1): for every Delta subset of Z/7\{0}, |Delta|<=2, Delta cap -Delta empty: exists g with Delta in {g,2g,3g};
#       and then r_k=k*g (k=0..3) satisfies r_i - r_k not in Delta for i<k.
ok = True
for size in (0, 1, 2):
    for Dl in combinations(range(1, p), size):
        if any((-a) % p in Dl for a in Dl): continue
        gs = [g for g in range(1, p) if set(Dl) <= {g, 2*g % p, 3*g % p}]
        if not gs: ok = False; print("C1 FAIL", Dl); continue
        g = gs[0]; r = [k*g % p for k in range(4)]
        if any((r[i]-r[k]) % p in Dl for k in range(4) for i in range(k)): ok = False; print("C1 chain FAIL", Dl)
print("C1 gamma-lemma:", ok)
# (C4): t -> (1, t, t(t-1)/2) mod 7: every 3 distinct t give independent vectors.
inv2 = pow(2, p-2, p)
def pt(t): return (1, t % p, t*(t-1)*inv2 % p)
def det3(a, b, c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0]) + a[2]*(b[0]*c[1]-b[1]*c[0])) % p
print("C4 conic triples independent:", all(det3(pt(a), pt(b), pt(c)) for a, b, c in combinations(range(p), 3)))
# (C5): rotation supports. 5-fold: supports {u+s,u+d+s}; 6-fold: {u+s}. Rank over F_7 of a generic-entry
# pattern is not what we use; we use the 'private coordinate' chain. Verify chain lengths 6 and 7.
def chain_len(supports):
    # greedy check of the explicit order used in the proof: each next support has a coordinate outside union of later ones
    best = 0
    for order in [supports]:
        n = 0
        for k in range(len(order)):
            later = set().union(*order[k+1:]) if k+1 < len(order) else set()
            if order[k] - later: n += 1
        best = max(best, n)
    return best
ok5 = all(chain_len([{(u + k*d) % p, (u + (k+1)*d) % p} for k in range(6)]) == 6 for u in range(p) for d in range(1, p))
ok6 = chain_len([{s} for s in range(p)]) == 7
print("C5 5-fold chain 6:", ok5, " 6-fold chain 7:", ok6)
