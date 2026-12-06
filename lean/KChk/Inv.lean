import KChk.Core
/-!
Enumeration of the invariant subspaces of a nilpotent Jordan operator, with a checker.
An element of a level is `(rows, pivots)`.
-/
namespace KChk

def startsAux : Nat → List Nat → List Nat
  | _, [] => []
  | off, a :: l => off :: startsAux (off + a) l

/-- block starts of the Jordan type `lam` (blocks listed consecutively) -/
def starts (lam : List Nat) : List Nat := startsAux 0 lam

/-- the nilpotent Jordan operator: `(D v)_i = 0` at a block start, `v_{i-1}` otherwise -/
def Dl (st : List Nat) (d : Nat) (v : List Nat) : List Nat :=
  (List.range d).map fun i => if st.contains i then 0 else vget v (i - 1)

abbrev Elem := List (List Nat) × List Nat

def allVecs : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (allVecs n).flatMap fun t => (List.range 7).map fun a => a :: t

/-- normalised coefficient vectors of length `q` (first nonzero entry = 1) -/
def allNorm (q : Nat) : List (List Nat) :=
  (List.range q).flatMap fun i0 => (allVecs (q - 1 - i0)).map fun t => List.replicate i0 0 ++ 1 :: t

/-- canonical (RREF) form of a list of rows. Untrusted. -/
def canon (d : Nat) (rows : List (List Nat)) : Elem :=
  let (ps, Y) := elim d rows
  (mulRows Y rows, ps)

/-- matrix of `x ↦ red L ps (D x)` (rows = output coordinates) -/
def preMat (st : List Nat) (d : Nat) (e : Elem) : List (List Nat) :=
  let cols := (List.range d).map fun j => red e.1 e.2 (Dl st d (unit d j))
  (List.range d).map fun c => cols.map fun col => vget col c

/-- candidate new vectors `y` for extending `e` (untrusted data) -/
structure StepData where
  kc : KerCert
  Q : List (List Nat)
  qps : List Nat

def stepGen (st : List Nat) (d : Nat) (e : Elem) : StepData :=
  let kc := kernelGen d (preMat st d e)
  let Kr := kc.K.map (red e.1 e.2)
  let (qps, QY) := elim d Kr
  ⟨kc, mulRows QY Kr, qps⟩

def candidates (sd : StepData) : List (List Nat) := (allVecs sd.Q.length).map fun nb => lincomb nb sd.Q

def nextLevel (st : List Nat) (d : Nat) (lev : List Elem) : List Elem :=
  let m : Std.HashMap (List (List Nat)) Elem :=
    lev.foldl (fun m e =>
      (candidates (stepGen st d e)).foldl (fun m y =>
        if isZero d y then m else
        let c := canon d (e.1 ++ [y]); m.insert c.1 c) m) {}
  m.toList.map (·.2)

def genLevelsAux (st : List Nat) (d : Nat) : Nat → List Elem → List (List Elem)
  | 0, lev => [lev]
  | k + 1, lev => lev :: genLevelsAux st d k (nextLevel st d lev)

def genLevels (st : List Nat) (d r : Nat) : List (List Elem) := genLevelsAux st d r [([], [])]

/-! ### Checker -/

def checkStep (st : List Nat) (d : Nat) (lev nxt : List Elem) : Bool :=
  let idx : Std.HashMap (List (List Nat)) Nat :=
    (nxt.zipIdx).foldl (fun m p => m.insert p.1.1 p.2) {}
  lev.all fun e =>
    let A := preMat st d e
    let sd := stepGen st d e
    let Kr := sd.kc.K.map (red e.1 e.2)
    kerCheck d A sd.kc && Kr.all (inSpan d sd.Q sd.qps) &&
    (candidates sd).all fun y =>
      isZero d y ||
      match idx.get? (canon d (e.1 ++ [y])).1 with
      | none => false
      | some i => match nxt[i]? with
        | none => false
        | some e'' => (e.1 ++ [y]).all (inSpan d e''.1 e''.2)

def levelsOk (st : List Nat) (d : Nat) : List (List Elem) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => checkStep st d a b && levelsOk st d (b :: rest)

def allPivAux (d : Nat) : Nat → List (List Elem) → Bool
  | _, [] => true
  | k, l :: ls => l.all (fun e => pivoted d e.1 e.2 && e.1.length == k) && allPivAux d (k + 1) ls

def allPiv (d : Nat) (levels : List (List Elem)) : Bool := allPivAux d 0 levels

def pairwiseDistinct (d : Nat) : List Elem → Bool
  | [] => true
  | x :: xs => xs.all (fun y => !(x.1.all (inSpan d y.1 y.2))) && pairwiseDistinct d xs

def topInvariant (st : List Nat) (d : Nat) (top : List Elem) : Bool :=
  top.all fun e => e.1.all fun row => inSpan d e.1 e.2 (Dl st d row)

def checkLevels (st : List Nat) (d r : Nat) (levels : List (List Elem)) : Bool :=
  st.contains 0 && levels.length == r + 1 && levels.head? == some [([], [])] &&
  allPiv d levels && levelsOk st d levels &&
  topInvariant st d (levels.getD r []) && pairwiseDistinct d (levels.getD r [])

end KChk
