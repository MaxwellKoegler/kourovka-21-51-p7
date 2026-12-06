import KChk.Inv
/-!
Lemma N checker: equivariant alternating maps and the classes `K_U`.
Unknowns: `c[(i*d+j)*m+w] = β(e_i,e_j)_w` for `i<j`; the other unknowns are forced to `0`.
-/
namespace KChk

def uidx (d m i j w : Nat) : Nat := (i * d + j) * m + w

def sumRange (n : Nat) (f : Nat → Nat) : Nat := ((List.range n).map f).sum

def aget (a : Array Nat) (i : Nat) : Nat := a.getD i 0

/-- value of `β(e_i,e_j)_w` from the coefficient array `c` -/
def bcA (d m : Nat) (c : Array Nat) (i j w : Nat) : Nat :=
  if i < j then aget c (uidx d m i j w) else if j < i then 6 * aget c (uidx d m j i w) else 0

/-- `β_c(X,Y)_w` -/
def phiA (d m : Nat) (X Y : Array Nat) (w : Nat) (c : Array Nat) : Nat :=
  sumRange d fun i => let xi := aget X i
    if xi == 0 then 0 else xi * sumRange d fun j => aget Y j * bcA d m c i j w

/-- coefficient row of the functional `c ↦ β_c(e_a,e_b)_w` -/
def sgnUnit (n d m a b w : Nat) : List Nat :=
  if a < b then unit n (uidx d m a b w) else if b < a then vsmul 6 (unit n (uidx d m b a w)) else []

def accTerms (terms : List (Nat × List Nat)) : List Nat :=
  terms.foldr (fun t acc => if t.1 % 7 == 0 then acc else vadd (vsmul t.1 t.2) acc) []

/-- `h = 1 + D` on lists -/
def hL (st : List Nat) (d : Nat) (v : List Nat) : List Nat := vadd v (Dl st d v)

/-- coefficient row of `c ↦ β_c(h e_i, h e_j)_w - (h_W β_c(e_i,e_j))_w` -/
def eqnRow (stV : List Nat) (d : Nat) (stW : List Nat) (m : Nat) (i j w : Nat) : List Nat :=
  let n := d * d * m
  let hi := hL stV d (unit d i)
  let hj := hL stV d (unit d j)
  accTerms (((List.range d).flatMap fun a => (List.range d).map fun b =>
      (vget hi a * vget hj b, sgnUnit n d m a b w)) ++
    (List.range m).map fun l => (6 * vget (hL stW m (unit m l)) w, sgnUnit n d m i j l))

def triples (d m : Nat) : List (Nat × Nat × Nat) :=
  (List.range d).flatMap fun i => (List.range d).flatMap fun j => (List.range m).map fun w => (i, j, w)

/-- the linear system cutting out the equivariant alternating maps -/
def eqSystem (stV : List Nat) (d : Nat) (stW : List Nat) (m : Nat) : List (List Nat) :=
  ((triples d m).filter (fun t => !(t.1 < t.2.1))).map (fun t => unit (d * d * m) (uidx d m t.1 t.2.1 t.2.2)) ++
  (triples d m).map fun t => eqnRow stV d stW m t.1 t.2.1 t.2.2

/-- isotropy functionals of `span L`, in the kernel coordinates -/
def gRows (d m : Nat) (K : List (List Nat)) (L : List (List Nat)) : List (List Nat) :=
  let Ka := K.map List.toArray
  (List.range L.length).flatMap fun a => (List.range L.length).flatMap fun b =>
    (List.range m).map fun w => Ka.map fun k => phiA d m (L.getD a []).toArray (L.getD b []).toArray w k % 7

def keyOf (ne : Nat) (g : List (List Nat)) : List (List Nat) := mulRows (elim ne g).2 g

def keyOk (ne : Nat) (g : List (List Nat)) : Bool :=
  let (ps, Y) := elim ne g
  g.all (inSpan ne (mulRows Y g) ps)

def cnt (k : List (List Nat)) (keys : List (List (List Nat))) : Nat :=
  (keys.filter (fun x => x == k)).length

def lemNCheck (stV : List Nat) (d : Nat) (stW : List Nat) (m : Nat) (top : List Elem) : Bool :=
  let n := d * d * m
  let A := eqSystem stV d stW m
  let kc := kernelGen n A
  let ne := kc.K.length
  let gs := top.map fun e => gRows d m kc.K e.1
  let keys := gs.map (keyOf ne)
  kerCheck n A kc && gs.all (keyOk ne) &&
  cnt [] keys % 7 == 1 && keys.all (fun k => k == [] || cnt k keys % 7 == 0)

/-- statistics (for comparison with the paper's table): (e, |I|, forced, sorted class sizes) -/
def lemNStats (stV : List Nat) (d : Nat) (stW : List Nat) (m : Nat) (top : List Elem) :
    Nat × Nat × Nat × List Nat :=
  let n := d * d * m
  let kc := kernelGen n (eqSystem stV d stW m)
  let ne := kc.K.length
  let keys := top.map fun e => keyOf ne (gRows d m kc.K e.1)
  let uniq := keys.eraseDups
  (ne, top.length, keys.count [], ((uniq.filter (· != [])).map keys.count).mergeSort (· ≤ ·))

end KChk
