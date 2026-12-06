import KChk.Jac
/-!
# Orbit planes (Lemma `orbitplanes`) and Lemma X3: checker code
Planes of `F^4` are pairs `[b0,b1]` pivoted at `p0 < p1` ("last nonzero entry = 1" form).
-/
namespace KChk

/-! ### flat matrices -/

/-- flat `c×s` matrix of a list-level map, read off on unit vectors -/
def matOfFn (c s : Nat) (f : List Nat → List Nat) : List Nat :=
  (List.range c).flatMap fun a => (List.range s).map fun b => vget (f (unit s b)) a % 7

def matMul (c d s : Nat) (A B : List Nat) : List Nat :=
  (List.range c).flatMap fun a => (List.range s).map fun b =>
    sumRange d (fun j => mget d A a j * mget s B j b) % 7

def mvL (c s : Nat) (M v : List Nat) : List Nat :=
  (List.range c).map fun a => sumRange s (fun b => mget s M a b * vget v b) % 7

def powL (d : Nat) (M : List Nat) : Nat → List Nat
  | 0 => matOfFn d d id
  | n + 1 => matMul d d d M (powL d M n)

/-! ### planes -/

def pivCond (b0 b1 : List Nat) (p0 p1 : Nat) : Bool :=
  vget b0 p0 % 7 == 1 && (List.range 4).all (fun j => j ≤ p0 || vget b0 j % 7 == 0) &&
  vget b1 p1 % 7 == 1 && (List.range 4).all (fun j => j ≤ p1 || vget b1 j % 7 == 0) &&
  vget b1 p0 % 7 == 0

def pivPairs : List (Nat × Nat) := (List.range 4).flatMap fun p1 => (List.range p1).map fun p0 => (p0, p1)

def pivPair (b0 b1 : List Nat) : Option (Nat × Nat) :=
  pivPairs.find? fun pp => pivCond b0 b1 pp.1 pp.2

/-- the plane `u^i S₀` -/
def orbPlane (st : List Nat) (b0 b1 : List Nat) (i : Nat) : List (List Nat) :=
  [iter (hL st 4) i b0, iter (hL st 4) i b1]

inductive PlaneCert where
  | eq (i j : Nat) (Y : List (List Nat)) (ps : List Nat)
  | perp (f : List Nat) (gh : List (List Nat × List Nat))
  | cover (k : Nat) (g g' : List Nat)
  | none

def pairs7 : List (Nat × Nat) := pairsLt 7

/-- a "rep" is a pivoted pair `(rows, pivots)` -/
abbrev Rep := List (List Nat) × List Nat

def coverOk (reps : List Rep) (b0 b1 : List Nat) (p0 p1 : Nat) (k : Nat) (g g' : List Nat) : Bool :=
  let st := starts [4]
  k < reps.length &&
  (let R := reps.getD k ([], [])
   R.1.all (fun r => inSpan 4 [b0, b1] [p0, p1] (mvL 4 4 g r)) &&
   R.1.length == 2 && pivoted 4 R.1 R.2 &&
   (List.range 4).all (fun j =>
      eqv 4 (mvL 4 4 g (hL st 4 (unit 4 j))) (hL st 4 (mvL 4 4 g (unit 4 j))) &&
      eqv 4 (mvL 4 4 g' (mvL 4 4 g (unit 4 j))) (unit 4 j) &&
      eqv 4 (mvL 4 4 g (mvL 4 4 g' (unit 4 j))) (unit 4 j)))

def planeCertOk (st : List Nat) (isJ4 : Bool) (reps : List Rep) (b0 b1 : List Nat) (p0 p1 : Nat) :
    PlaneCert → Bool
  | .eq i j Y ps =>
    i < j && j < 7 &&
    (let L := mulRows Y (orbPlane st b0 b1 i)
     pivoted 4 L ps && (orbPlane st b0 b1 j).all (inSpan 4 L ps))
  | .perp f gh =>
    !isZero 4 f && gh.length == 21 &&
    (pairs7.zip gh).all fun x =>
      (orbPlane st b0 b1 x.1.1).all (fun v => dot 4 x.2.1 v % 7 == 0) &&
      (orbPlane st b0 b1 x.1.2).all (fun v => dot 4 x.2.2 v % 7 == 0) &&
      eqv 4 (vadd x.2.1 x.2.2) f
  | .cover k g g' => isJ4 && coverOk reps b0 b1 p0 p1 k g g'
  | .none => false

/-! ### untrusted generator -/

def keyOfRows (rows : List (List Nat)) : List (List Nat) := (canon 4 rows).1

/-- basis of `S_i ∩ S_j` -/
def interVecs (Si Sj : List (List Nat)) : List (List Nat) :=
  let rows := (List.range 4).map fun t => (Si.map fun v => vget v t) ++ (Sj.map fun v => (7 - vget v t % 7) % 7)
  let K := (kernelGen 4 rows).K
  K.map fun ab => lincomb (ab.take 2) Si

def perpCert (st : List Nat) (b0 b1 : List Nat) : Option PlaneCert :=
  let S := (List.range 7).map (orbPlane st b0 b1)
  let ints := pairs7.flatMap fun ij => interVecs (S.getD ij.1 []) (S.getD ij.2 [])
  match (kernelGen 4 ints).K with
  | [] => Option.none
  | f :: _ =>
    let gh := pairs7.map fun ij =>
      let Pi := (kernelGen 4 (S.getD ij.1 [])).K
      let Pj := (kernelGen 4 (S.getD ij.2 [])).K
      let co := solveIn 4 (Pi ++ Pj) f
      (lincomb (co.take Pi.length) Pi, lincomb (co.drop Pi.length) Pj)
    some (.perp f gh)

def eqCert (st : List Nat) (b0 b1 : List Nat) : Option PlaneCert :=
  let S := (List.range 7).map (orbPlane st b0 b1)
  match pairs7.find? (fun ij => keyOfRows (S.getD ij.1 []) == keyOfRows (S.getD ij.2 [])) with
  | some ij => let (ps, Y) := elim 4 (S.getD ij.1 [])
               some (.eq ij.1 ij.2 Y ps)
  | Option.none => Option.none

/-- centraliser of `J₄`: `a₀ + a₁N + a₂N² + a₃N³` (`a₀ ≠ 0`), with inverses -/
def nMat : List Nat := matOfFn 4 4 (Dl (starts [4]) 4)
def idMat : List Nat := matOfFn 4 4 id
def madd (A B : List Nat) : List Nat := vadd A B
def msmul (c : Nat) (A : List Nat) : List Nat := vsmul c A
def polyN (a : List Nat) : List Nat :=
  madd (msmul (vget a 0) idMat) (madd (msmul (vget a 1) nMat)
    (madd (msmul (vget a 2) (matMul 4 4 4 nMat nMat)) (msmul (vget a 3) (matMul 4 4 4 nMat (matMul 4 4 4 nMat nMat)))))
/-- inverse of `a₀(1+M)`, `M` nilpotent: `a₀⁻¹(1 - M + M² - M³)` -/
def polyInv (a : List Nat) : List Nat :=
  let i0 := inv7 (vget a 0)
  let M := polyN [0, vget a 1 * i0 % 7, vget a 2 * i0 % 7, vget a 3 * i0 % 7]
  let M2 := matMul 4 4 4 M M
  let M3 := matMul 4 4 4 M M2
  msmul i0 (madd idMat (madd (msmul 6 M) (madd M2 (msmul 6 M3))))

def centr : List (List Nat × List Nat) :=
  ((allVecs 4).filter fun a => vget a 0 % 7 != 0).map fun a => (polyN a, polyInv a)

def nPows : List (List Nat) :=
  [idMat, nMat, matMul 4 4 4 nMat nMat, matMul 4 4 4 nMat (matMul 4 4 4 nMat nMat)]

/-- find `g = Σ a_i N^i` (`a₀ ≠ 0`) with `g R_k ⊆ ⟨b0,b1⟩` by solving the linear conditions -/
def findCover (reps : List Rep) (b0 b1 : List Nat) (p0 p1 : Nat) : Option PlaneCert :=
  let perp := (kernelGen 4 [b0, b1]).K
  (List.range reps.length).findSome? fun k =>
    let R := (reps.getD k ([], [])).1
    let rows := perp.flatMap fun f => R.map fun r => nPows.map fun M => dot 4 f (mvL 4 4 M r) % 7
    ((kernelGen 4 rows).K.find? fun a => vget a 0 % 7 != 0).bind fun a =>
      let g := polyN a
      let g' := polyInv a
      if coverOk reps b0 b1 p0 p1 k g g' then some (.cover k g g') else none

/-- planes of `F^4` in normal form -/
def allPlanes : List (List Nat × List Nat × Nat × Nat) :=
  (allVecs 4).flatMap fun b0 => (allVecs 4).filterMap fun b1 =>
    (pivPair b0 b1).map fun pp => (b0, b1, pp.1, pp.2)

def isGoodGen (st : List Nat) (b0 b1 : List Nat) : Bool :=
  (eqCert st b0 b1).isNone && (perpCert st b0 b1).isNone

/-- orbit representatives: first good plane of each centraliser orbit -/
def planeReps (_ : Unit) : List Rep := Id.run do
  let st := starts [4]
  let mut reps : List Rep := []
  for x in allPlanes do
    let (b0, b1, p0, p1) := x
    if isGoodGen st b0 b1 then
      if (findCover reps b0 b1 p0 p1).isNone then
        reps := reps ++ [([b0, b1], [p0, p1])]
  return reps

def planeCertGen (st : List Nat) (isJ4 : Bool) (reps : List Rep) (b0 b1 : List Nat) (p0 p1 : Nat) :
    PlaneCert :=
  match eqCert st b0 b1 with
  | some c => c
  | Option.none => match perpCert st b0 b1 with
    | some c => c
    | Option.none => if isJ4 then (findCover reps b0 b1 p0 p1).getD .none else .none

def parts4 : List (List Nat) := [[4], [3, 1], [2, 2], [2, 1, 1], [1, 1, 1, 1]]

/-- Lemma `orbitplanes`: no good plane unless `u ~ J₄`; good planes for `J₄` are covered by the
centraliser orbits of `planeReps` -/
def orbitCheck (_ : Unit) : Bool :=
  let reps := planeReps ()
  parts4.all fun lam =>
    (allVecs 4).all fun b0 => (allVecs 4).all fun b1 =>
      match pivPair b0 b1 with
      | Option.none => true
      | some pp => pivoted 4 [b0, b1] [pp.1, pp.2] &&
          planeCertOk (starts lam) (lam == [4]) reps b0 b1 pp.1 pp.2
            (planeCertGen (starts lam) (lam == [4]) reps b0 b1 pp.1 pp.2)

/-- statistics: (#good planes for J₄, #reps) -/
def orbitStats (_ : Unit) : Nat × Nat :=
  let st := starts [4]
  ((allPlanes.filter fun x => isGoodGen st x.1 x.2.1).length, (planeReps ()).length)

/-! ### Lemma X3 -/

def uCm (lamC : List Nat) : List Nat := matOfFn 2 2 (hL (starts lamC) 2)
def uSm : List Nat := matOfFn 4 4 (hL (starts [4]) 4)

/-- generator `u^i (Σ k_j H_j) = u_C^i ∘ (Σ k_j H_j) ∘ u_S^{6i}` (flat `2×4`) -/
def x3Gen (lamC : List Nat) (H : List (List Nat)) (i : Nat) (k : List Nat) : List Nat :=
  matMul 2 2 4 (powL 2 (uCm lamC) i) (matMul 2 4 4 (lincomb k H) (powL 4 uSm (6 * i)))

def x3Gens (lamC : List Nat) (H Kf : List (List Nat)) : List (List Nat) :=
  (List.range 7).flatMap fun i => Kf.map (x3Gen lamC H i)

/-- basis of `Hom(S/R, C)` (untrusted) with its pivots -/
def annGen (R : List (List Nat)) : List (List Nat) × List Nat :=
  let rows := R.flatMap fun r => (List.range 2).map fun a => outer 2 4 (unit 2 a) r
  let kc := kernelGen 8 rows
  (kc.K, kc.fs)

def annOk (R H : List (List Nat)) (hps : List Nat) : Bool :=
  H.length == 4 && pivoted 8 H hps && H.all fun h => R.all fun r => isZero 2 (mvL 2 4 h r)

/-- Lemma X3 for the orbit representatives, both `u_C`, all 400 hyperplanes `T₀` of `Hom(S/R,C)` -/
def x3Check (_ : Unit) : Bool :=
  (planeReps ()).all fun R =>
    let A := annGen R.1
    annOk R.1 A.1 A.2 &&
    [[2], [1, 1]].all fun lamC => (allVecs 4).all fun f =>
      !isNorm f ||
        (let kf := kernelGen 4 [f]
         kerCheck 4 [f] kf &&
         (let gens := x3Gens lamC A.1 kf.K
          let groups := grpsOf 7 kf.K.length
          let cert := jacGen 4 2 gens groups
          jacCheck 4 2 gens groups cert && decide (cert.W.length ≤ 1)))

/-- statistics: number of X3 configurations with a nonzero solution -/
def x3Stats (_ : Unit) : Nat :=
  ((planeReps ()).flatMap fun R =>
    let A := annGen R.1
    [[2], [1, 1]].flatMap fun lamC => ((allVecs 4).filter isNorm).filterMap fun f =>
      let kf := kernelGen 4 [f]
      let gens := x3Gens lamC A.1 kf.K
      let cert := jacGen 4 2 gens (grpsOf 7 kf.K.length)
      if cert.kc.K.isEmpty then none else some ()).length

end KChk
