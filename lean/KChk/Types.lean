import KChk.Types40
/-!
Checker for the Jordan-types lemma (paper Lemma `types`): every joint type is (I), (K), (E) or (L).
-/
namespace KChk

/-- partitions of `n` into parts `≤ mx`, non-increasing (fuel = n) -/
def partsAux : Nat → Nat → Nat → List (List Nat)
  | _, 0, _ => [[]]
  | 0, _ + 1, _ => []
  | f + 1, n + 1, mx => (List.range (min (n + 1) mx)).flatMap fun k =>
      (partsAux f (n - k) (k + 1)).map fun rest => (k + 1) :: rest

def parts (n : Nat) : List (List Nat) := partsAux n n n

/-- index of basis vector `x^c_s` (block `c`, position `s`) -/
def bidx (lam : List Nat) (c s : Nat) : Nat := (starts lam).getD c 0 + s

/-- coefficient value `β_k(e_a,e_b)_w` of a kernel vector `k` -/
def bcv (d m : Nat) (k : Array Nat) (a b w : Nat) : Nat := bcA d m k a b w % 7

/-- target pairs `((c,s),(c',t))` covered by condition (ii) of the interpolation lemma -/
def covered (c s c' t : Nat) : Bool :=
  (List.range (s + 1)).any fun u => (List.range (t + 1)).any fun w =>
    decide (7 ≤ u + w) && (c != c' || s - u != t - w)

def blocks (lam : List Nat) : List (Nat × Nat) :=
  (List.range lam.length).flatMap fun c => (List.range (lam.getD c 0)).map fun s => (c, s)

def condI (lam : List Nat) (m : Nat) (K : List (List Nat)) : Bool :=
  let d := lam.sum
  let Ka := K.map List.toArray
  lam.all (· ≤ 7) &&
  (blocks lam).all fun p => (blocks lam).all fun q =>
    !covered p.1 p.2 q.1 q.2 ||
      (List.range m).all fun w => Ka.all fun k =>
        bcv d m k (bidx lam p.1 p.2) (bidx lam q.1 q.2) w == 0

/-- coordinate functionals of `D^r` -/
def powMat (st : List Nat) (d r : Nat) : List (List Nat) :=
  let cols := (List.range d).map fun j => (List.range r).foldl (fun v _ => Dl st d v) (unit d j)
  (List.range d).map fun c => cols.map fun col => vget col c

def condK (lam : List Nat) (m r : Nat) (K : List (List Nat)) : Bool :=
  let d := lam.sum
  let A := powMat (starts lam) d r
  let kc := kernelGen d A
  let Ka := K.map List.toArray
  kerCheck d A kc &&
  kc.K.all fun x => kc.K.all fun y => (List.range m).all fun w => Ka.all fun k =>
    phiA d m x.toArray y.toArray w k % 7 == 0

def condE (lam : List Nat) : Bool := lam.count 8 == 1 && lam.all (fun a => a == 8 || a ≤ 7)

/-- the case check for one joint type -/
def typeCheck (m z : Nat) (lam mu : List Nat) : Bool :=
  let d := lam.sum
  let n := d * d * m
  let A := eqSystem (starts lam) d (starts mu) m
  let kc := kernelGen n A
  kerCheck n A kc &&
  (condI lam m kc.K || condK lam m (7 - z) kc.K || condE lam ||
    (m == z && types40.contains (lam, mu)))

/-- the case conditions for one `z` (given a kernel basis `K`) -/
def caseCond (m z : Nat) (lam mu : List Nat) (K : List (List Nat)) : Bool :=
  condI lam m K || condK lam m (7 - z) K || condE lam || (m == z && types40.contains (lam, mu))

/-- `typeCheck` for several `z` at once, sharing the kernel computation -/
def typeCheckZ (m : Nat) (zs : List Nat) (lam mu : List Nat) : Bool :=
  let d := lam.sum
  let n := d * d * m
  let A := eqSystem (starts lam) d (starts mu) m
  let kc := kernelGen n A
  kerCheck n A kc && zs.all fun z => caseCond m z lam mu kc.K

theorem typeCheckZ_spec {m z : Nat} {zs lam mu : List Nat} (h : typeCheckZ m zs lam mu = true)
    (hz : z ∈ zs) : typeCheck m z lam mu = true := by
  simp only [typeCheckZ, Bool.and_eq_true, List.all_eq_true] at h
  simp only [typeCheck, h.1, Bool.true_and]
  simpa [caseCond] using h.2 z hz

/-- all cases `2 ≤ m ≤ z ≤ 5`, `1 ≤ d ≤ (m+1)(6-z)`; for fixed `m` the bound is largest at `z = m` -/
def allTypesCheck (_ : Unit) : Bool :=
  (List.range 6).all fun m => !(2 ≤ m) ||
    (List.range ((m + 1) * (6 - m) + 1)).all fun d =>
      d == 0 || (parts d).all fun lam => (parts m).all fun mu =>
        typeCheckZ m ((List.range 6).filter fun z => m ≤ z && d ≤ (m + 1) * (6 - z)) lam mu

end KChk
