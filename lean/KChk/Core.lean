/-
  KChk.Core : computational core over F_7 = ZMod 7, written in plain Lean (no Mathlib) so that it can be
  precompiled to native code.  Vectors are `List Nat`; an entry `a` stands for `(a : ZMod 7)`.
  NOTHING here is trusted: every function is either (a) a plain arithmetic definition whose meaning is
  proved in `Base/LinAlg.lean`, or (b) an untrusted *generator* (Gaussian elimination, enumeration)
  whose output is re-checked by a checker of kind (a).
-/
import Std.Data.HashMap
namespace KChk

def vget (v : List Nat) (i : Nat) : Nat := v.getD i 0

/-- array version of `vget` (for speed); `vgetA_toArray` relates the two -/
def vgetA (a : Array Nat) (i : Nat) : Nat := a.getD i 0

theorem vgetA_toArray (l : List Nat) (i : Nat) : vgetA l.toArray i = vget l i := by
  simp [vgetA, vget, Array.getD, List.getD]
  split <;> simp_all

theorem arr_getD_toArray (l : List Nat) (i d : Nat) : l.toArray.getD i d = l.getD i d := by
  simp [Array.getD, List.getD]
  split <;> simp_all

theorem arr_getD_map_toArray (L : List (List Nat)) (i : Nat) :
    (L.toArray.map List.toArray).getD i #[] = (L.getD i []).toArray := by
  simp [Array.getD, List.getD]
  split <;> simp_all

def vadd : List Nat → List Nat → List Nat
  | [], v => v
  | a :: u, [] => a :: u
  | a :: u, b :: v => ((a + b) % 7) :: vadd u v

def vsmul (c : Nat) (v : List Nat) : List Nat := v.map (fun x => c * x % 7)

def lincomb : List Nat → List (List Nat) → List Nat
  | c :: cs, v :: vs => if c % 7 == 0 then lincomb cs vs else vadd (vsmul c v) (lincomb cs vs)
  | _, _ => []

/-- `y - Σ_i y[ps_i] • L_i` -/
def red (L : List (List Nat)) (ps : List Nat) (y : List Nat) : List Nat :=
  vadd y (vsmul 6 (lincomb (ps.map (vget y)) L))

def isZero (d : Nat) (v : List Nat) : Bool := (List.range d).all fun i => vget v i % 7 == 0

def inSpan (d : Nat) (L : List (List Nat)) (ps : List Nat) (y : List Nat) : Bool :=
  isZero d (red L ps y)

def unit (n i : Nat) : List Nat := (List.range n).map fun j => if j == i then 1 else 0

/-- `L` has pivots `ps`: `L_i[ps_j] = δ_ij` (mod 7), all pivots `< d`. -/
def pivoted (d : Nat) (L : List (List Nat)) (ps : List Nat) : Bool :=
  L.length == ps.length && ps.all (· < d) &&
  let La := L.toArray.map List.toArray
  let pa := ps.toArray
  (List.range L.length).all fun i => (List.range ps.length).all fun j =>
    vgetA (La.getD i #[]) (pa.getD j 0) % 7 == (if i == j then 1 else 0)

/-- dot product of the first `n` coordinates, as a natural number (to be read mod 7) -/
def dot (n : Nat) (a x : List Nat) : Nat :=
  let aa := a.toArray
  let xa := x.toArray
  ((List.range n).map fun j => vgetA aa j * vgetA xa j).sum

def inv7 (a : Nat) : Nat :=
  match a % 7 with
  | 1 => 1 | 2 => 4 | 3 => 5 | 4 => 2 | 5 => 3 | 6 => 6 | _ => 0

/-! ### Untrusted generator: Gauss–Jordan elimination with combination tracking -/

/-- rows are pairs (vector, combination of original rows). Returns (pivot list, combos) for a
reduced echelon form.  Untrusted. -/
def elimGo (ncols : Nat) : Nat → List (List Nat × List Nat) → List (Nat × List Nat × List Nat) →
    List (Nat × List Nat × List Nat)
  | c, rows, acc =>
    if h : c < ncols then
      match rows.findIdx? (fun r => vget r.1 c % 7 != 0) with
      | none => elimGo ncols (c + 1) rows acc
      | some i =>
        let pr := rows.getD i ([], [])
        let iv := inv7 (vget pr.1 c)
        let p1 := vsmul iv pr.1
        let p2 := vsmul iv pr.2
        let el : List Nat × List Nat → List Nat × List Nat := fun r =>
          let f := vget r.1 c % 7
          if f == 0 then r else (vadd r.1 (vsmul (7 - f) p1), vadd r.2 (vsmul (7 - f) p2))
        let rows' := (rows.eraseIdx i).map el
        let acc' := acc.map (fun t => let r := el (t.2.1, t.2.2); (t.1, r.1, r.2))
        elimGo ncols (c + 1) rows' (acc' ++ [(c, p1, p2)])
    else acc
  termination_by c => ncols - c

/-- Gauss–Jordan on `rows` (each of length ≤ ncols): returns (pivots, Y) with `Y·rows` in RREF.
Untrusted (array implementation). -/
def elim (ncols : Nat) (rows : List (List Nat)) : List Nat × List (List Nat) := Id.run do
  let k := rows.length
  let w := ncols + k
  let mut M : Array (Array Nat) := (rows.toArray.mapIdx fun i r =>
    ((List.range ncols).map (fun c => vget r c % 7) ++ (List.range k).map (fun j => if j == i then 1 else 0)).toArray)
  let mut used : Array Bool := Array.replicate k false
  let mut piv : Array (Nat × Nat) := #[]
  for c in [0:ncols] do
    let mut sel : Option Nat := none
    for i in [0:k] do
      if sel.isNone && !(used.getD i true) && (M.getD i #[]).getD c 0 % 7 != 0 then sel := some i
    match sel with
    | none => pure ()
    | some i =>
      let iv := inv7 ((M.getD i #[]).getD c 0)
      let prow := (M.getD i #[]).map (fun x => iv * x % 7)
      M := M.set! i prow
      used := used.set! i true
      for r in [0:k] do
        if r != i then
          let row := M.getD r #[]
          let f := row.getD c 0 % 7
          if f != 0 then
            M := M.set! r ((List.range w).toArray.map fun t => (row.getD t 0 + (7 - f) * prow.getD t 0) % 7)
      piv := piv.push (c, i)
  return (piv.toList.map (·.1), piv.toList.map fun p => ((M.getD p.2 #[]).extract ncols w).toList)

/-- recompute `Y·A` -/
def mulRows (Y A : List (List Nat)) : List (List Nat) := Y.map fun y => lincomb y A

/-! ### Kernel certificates -/

structure KerCert where
  ps : List Nat           -- pivots of R = Y·A
  Y  : List (List Nat)
  fs : List Nat           -- free columns
  K  : List (List Nat)    -- kernel basis, K_s[fs_t] = δ_st

def kernelGen (n : Nat) (A : List (List Nat)) : KerCert :=
  let (ps, Y) := elim n A
  let R := mulRows Y A
  let fs := (List.range n).filter fun c => !ps.contains c
  let K := fs.map fun f => (List.range n).map fun c =>
    if c == f then 1 else
      match ps.findIdx? (· == c) with
      | some i => (7 - vget (R.getD i []) f % 7) % 7
      | none => 0
  ⟨ps, Y, fs, K⟩

def kerCheck (n : Nat) (A : List (List Nat)) (kc : KerCert) : Bool :=
  pivoted n (mulRows kc.Y A) kc.ps &&
  pivoted n kc.K kc.fs &&
  kc.K.all (fun k => A.all fun a => dot n a k % 7 == 0) &&
  (List.range n).all (fun c => kc.ps.contains c || kc.fs.contains c)

end KChk
