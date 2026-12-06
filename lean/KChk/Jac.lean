import KChk.LemN
/-!
# Alternating maps with the Jacobi identity: checker (for Lemmas X1–X3)

Setting: `S = F^s`, `C = F^c`, `Hom(S,C)` = flat `c×s` lists (entry `(a,b)` at `a*s+b`).
Generators `gens` (flat matrices) come in isotropic groups (`groups`: lists of indices).
A basis subset `B` (indices `bidx`) spans: every generator is a certified combination of `B`.
Unknowns: `α(b_p,b_q)_t` for `p < q`, at the compact index `pidx k s p q t`.
Rows: isotropy within each group, and the Jacobi identity for every basis triple.
-/
namespace KChk

def tri : Nat → Nat
  | 0 => 0
  | q + 1 => tri q + q

def pidx (_k s p q t : Nat) : Nat := (tri q + p) * s + t
def nUnk (k s : Nat) : Nat := tri k * s

/-- row of the term `c · α(b_p,b_q)_t` (using alternation for `p ≥ q`) -/
def term (k s c p q t : Nat) : List Nat :=
  if p < q then vsmul c (unit (nUnk k s) (pidx k s p q t))
  else if q < p then vsmul (7 - c % 7) (unit (nUnk k s) (pidx k s q p t))
  else []

def rowOf (k s : Nat) : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => []
  | (c, p, q, t) :: r => vadd (term k s c p q t) (rowOf k s r)

def mget (s : Nat) (M : List Nat) (a b : Nat) : Nat := vget M (a * s + b)

/-- isotropy rows for `α(Σ y_p b_p, Σ z_q b_q) = 0` -/
def isoRows (k s : Nat) (y z : List Nat) : List (List Nat) :=
  (List.range s).map fun t => rowOf k s
    ((List.range k).flatMap fun p => (List.range k).map fun q => (vget y p * vget z q % 7, p, q, t))

/-- Jacobi rows for the basis triple `(p,q,r)` -/
def jacRowsT (k s c : Nat) (B : List (List Nat)) (p q r : Nat) : List (List Nat) :=
  (List.range c).map fun a => rowOf k s
    ((List.range s).map (fun t => (mget s (B.getD p []) a t, q, r, t)) ++
     (List.range s).map (fun t => (mget s (B.getD q []) a t, r, p, t)) ++
     (List.range s).map (fun t => (mget s (B.getD r []) a t, p, q, t)))

def triples3 (k : Nat) : List (Nat × Nat × Nat) :=
  (List.range k).flatMap fun p => (List.range k).flatMap fun q => (List.range k).filterMap fun r =>
    if p < q && q < r then some (p, q, r) else none

def grpPairs (coef : List (List Nat)) (groups : List (List Nat)) : List (List Nat × List Nat) :=
  groups.flatMap fun g => g.flatMap fun a => g.filterMap fun b =>
    if a < b then some (coef.getD a [], coef.getD b []) else none

def jacSystem (s c : Nat) (B : List (List Nat)) (coef : List (List Nat)) (groups : List (List Nat)) :
    List (List Nat) :=
  (grpPairs coef groups).flatMap (fun yz => isoRows B.length s yz.1 yz.2) ++
  (triples3 B.length).flatMap fun pqr => jacRowsT B.length s c B pqr.1 pqr.2.1 pqr.2.2

structure JacCert where
  bidx : List Nat
  coef : List (List Nat)
  kc : KerCert
  W : List (List Nat)
  wps : List Nat

def eqv (d : Nat) (u v : List Nat) : Bool := (List.range d).all fun i => vget u i % 7 == vget v i % 7

def block (k s p q : Nat) (v : List Nat) : List Nat := (List.range s).map fun t => vget v (pidx k s p q t)

def pairsLt (k : Nat) : List (Nat × Nat) :=
  (List.range k).flatMap fun p => (List.range k).filterMap fun q => if p < q then some (p, q) else none

def jacCheck (s c : Nat) (gens : List (List Nat)) (groups : List (List Nat)) (cert : JacCert) : Bool :=
  let B := cert.bidx.map fun i => gens.getD i []
  cert.bidx.all (· < gens.length) &&
  groups.all (fun g => g.all (· < gens.length)) &&
  (List.range gens.length).all (fun a => eqv (c * s) (lincomb (cert.coef.getD a []) B) (gens.getD a [])) &&
  kerCheck (nUnk B.length s) (jacSystem s c B cert.coef groups) cert.kc &&
  pivoted s cert.W cert.wps &&
  cert.kc.K.all fun kv => (pairsLt B.length).all fun pq => inSpan s cert.W cert.wps (block B.length s pq.1 pq.2 kv)

/-! ### untrusted generator -/

def rankOf (d : Nat) (rows : List (List Nat)) : Nat := (elim d rows).1.length

def selBasis (d : Nat) (gens : List (List Nat)) : List Nat := Id.run do
  let mut sel : List Nat := []
  let mut rows : List (List Nat) := []
  for i in List.range gens.length do
    let g := gens.getD i []
    if rankOf d (rows ++ [g]) > rows.length then
      sel := sel ++ [i]
      rows := rows ++ [g]
  return sel

/-- coefficients `x` with `Σ x_p B_p = g` (if any) -/
def solveIn (d : Nat) (B : List (List Nat)) (g : List Nat) : List Nat :=
  let k := B.length
  let rows := (List.range d).map fun i => (B.map fun b => vget b i) ++ [vget g i]
  let K := (kernelGen (k + 1) rows).K
  match K.find? (fun v => vget v k % 7 != 0) with
  | some v => let iv := inv7 (vget v k)
              (List.range k).map fun p => (7 - vget v p * iv % 7) % 7
  | none => List.replicate k 0

def firstNZ (v : List Nat) : Option Nat := (List.range v.length).find? fun i => vget v i % 7 != 0

def jacGen (s c : Nat) (gens : List (List Nat)) (groups : List (List Nat)) : JacCert :=
  let d := c * s
  let bidx := selBasis d gens
  let B := bidx.map fun i => gens.getD i []
  let coef := gens.map fun g => solveIn d B g
  let sys := jacSystem s c B coef groups
  let kc := kernelGen (nUnk B.length s) sys
  let blocks := kc.K.flatMap fun kv => (pairsLt B.length).map fun pq => block B.length s pq.1 pq.2 kv
  match blocks.find? (fun b => (firstNZ b).isSome) with
  | some w =>
    match firstNZ w with
    | some i0 => ⟨bidx, coef, kc, [vsmul (inv7 (vget w i0)) w], [i0]⟩
    | none => ⟨bidx, coef, kc, [], []⟩
  | none => ⟨bidx, coef, kc, [], []⟩

/-- dimension of the solution space and of the image line (diagnostics) -/
def jacStats (s c : Nat) (gens : List (List Nat)) (groups : List (List Nat)) : Nat × Nat × Bool :=
  let cert := jacGen s c gens groups
  (cert.kc.K.length, cert.W.length, jacCheck s c gens groups cert)

/-! ### configurations -/

/-- flat `c×s` matrix of `γ ⊗ ℓ : v ↦ (ℓ·v) γ` -/
def outer (c s : Nat) (γ ℓ : List Nat) : List Nat :=
  (List.range c).flatMap fun a => (List.range s).map fun b => vget γ a * vget ℓ b % 7

def iter (f : List Nat → List Nat) : Nat → List Nat → List Nat
  | 0, v => v
  | n + 1, v => f (iter f n v)

def chooseN : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseN n k + chooseN n (k + 1)

/-- `(binom(i,0), …, binom(i,s-1))` -/
def binomVec (s i : Nat) : List Nat := (List.range s).map fun j => chooseN i j % 7

/-- X1: `u_C = jordanUnip lamC` on `F^3`, `Γ₀ = span G0`; groups `u_C^i Γ₀ ⊗ ℓ_i` -/
def x1Gens (lamC : List Nat) (G0 : List (List Nat)) : List (List Nat) :=
  (List.range 7).flatMap fun i => G0.map fun γ => outer 3 3 (iter (hL (starts lamC) 3) i γ) (binomVec 3 i)

def e2 : List (List Nat) := [[1, 0], [0, 1]]

/-- `m` consecutive groups of size `r` -/
def grpsOf (m r : Nat) : List (List Nat) := (List.range m).map fun i => (List.range r).map fun j => i * r + j

/-- X2: `C = F^2`, groups `C ⊗ m_i` -/
def x2Gens : List (List Nat) :=
  (List.range 7).flatMap fun i => e2.map fun γ => outer 2 4 γ (binomVec 4 i)

/-- normalised: first nonzero entry is `1` -/
def isNorm : List Nat → Bool
  | [] => false
  | a :: t => if a % 7 == 0 then isNorm t else a % 7 == 1

/-- for every normalised functional `f` on `F^3`, X1 for the plane `ker f` -/
def x1Check (_ : Unit) : Bool :=
  [[3], [2, 1], [1, 1, 1]].all fun lamC => (allVecs 3).all fun f =>
    !isNorm f ||
      (let kc := kernelGen 3 [f]
       kerCheck 3 [f] kc &&
       (let gens := x1Gens lamC kc.K
        let groups := grpsOf 7 kc.K.length
        let cert := jacGen 3 3 gens groups
        jacCheck 3 3 gens groups cert && cert.W.isEmpty))

def x2Check (_ : Unit) : Bool :=
  let groups := grpsOf 7 2
  let cert := jacGen 4 2 x2Gens groups
  jacCheck 4 2 x2Gens groups cert && cert.W.isEmpty

end KChk
