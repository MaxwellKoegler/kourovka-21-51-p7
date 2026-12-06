import KChk.LemN
namespace KChk
def lam9 : List (List Nat) := [[9,2],[9,1,1],[9,3],[9,2,1],[9,1,1,1],[10,2],[10,1,1]]
/-- the 40 joint Jordan types (λ, μ) of Lemma N (type (L) of the Jordan-types lemma) -/
def types40 : List (List Nat × List Nat) :=
  (lam9.map fun l => (l, [2])) ++ (lam9.map fun l => (l, [1,1])) ++
  (lam9.map fun l => (l, [3])) ++ (lam9.map fun l => (l, [2,1])) ++ (lam9.map fun l => (l, [1,1,1])) ++
  ([[7,2],[7,1,1],[7,3],[7,2,1],[7,1,1,1]].map fun l => (l, [4]))

def topOf (lam : List Nat) (r : Nat) : List Elem := (genLevels (starts lam) lam.sum r).getD r []

def statsOf (t : List Nat × List Nat) : Nat × Nat × Nat × List Nat :=
  let m := t.2.sum
  lemNStats (starts t.1) t.1.sum (starts t.2) m (topOf t.1 (7 - m))
end KChk

namespace KChk
/-- the complete check for one joint type: enumeration of `I` and the class congruences -/
def fullCheck (t : List Nat × List Nat) : Bool :=
  let m := t.2.sum
  let r := 7 - m
  let d := t.1.sum
  let lev := genLevels (starts t.1) d r
  checkLevels (starts t.1) d r lev && lemNCheck (starts t.1) d (starts t.2) m (lev.getD r [])
end KChk
