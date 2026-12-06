import Base.Group.Minimality
import Base.Group.HomCyclic
/-!
# Corollary `cyclic` (abstract form)

With `E = C_Q(A) = C(A) ⊓ Q`: if `A ⊴ P` is abelian, `A ≤ Q`, `[A, Q]` is central in `Q` and
cyclic, then the hypotheses of `minimality` for `E` are contradictory. In the paper, `hmin`
(no admissible `B' ⊴ M` of order `|B|` inside `E`) holds whenever `E < Q`, i.e. whenever
`A ≰ Z(Q)`; so the corollary yields `A ≤ Z(Q)`.
-/
open Subgroup Kourovka
open scoped commutatorElement

namespace K7.Grp

variable {P : Type*} [Group P] [Finite P] {p : ℕ} [hp : Fact p.Prime]

theorem cyclic_corollary {M B A Q : Subgroup P} (hP : IsPGroup p P)
    (hBM : B ≤ M) (hBn : NormalIn M B) (hBab : IsAbelianSubgroup B) (hBQ : B ≤ Q)
    [hA : A.Normal] [(centralizer (A : Set P) ⊓ Q).Normal] (hAab : IsAbelianSubgroup A)
    (hAQ : A ≤ Q) (hAM : A ≤ M)
    (hcen : ∀ c ∈ ⁅A, Q⁆, ∀ q ∈ Q, c * q = q * c) [IsCyclic ↥(⁅A, Q⁆ : Subgroup P)]
    (Adm : Subgroup P → Prop)
    (hadm : ∀ B', B' ≤ (B ⊓ (centralizer (A : Set P) ⊓ Q)) ⊔ A → Adm B')
    (hmin : ∀ B', B' ≤ M → NormalIn M B' → IsAbelianSubgroup B' → Adm B' →
      Nat.card B' = Nat.card B → ¬ B' ≤ centralizer (A : Set P) ⊓ Q) : False := by
  have hAE : A ≤ centralizer (A : Set P) ⊓ Q :=
    le_inf (fun x hx => mem_centralizer_iff.2 fun y hy => hAab y hy x hx) hAQ
  have hEc : ∀ e ∈ centralizer (A : Set P) ⊓ Q, ∀ a ∈ A, e * a = a * e :=
    fun e he a ha => (mem_centralizer_iff.1 (mem_inf.1 he).1 a ha).symm
  have h1 := minimality hP hBM hBn hBab hAab hAE hAM hEc Adm hadm hmin
  have h2 := cyclic_count hAQ hBQ hAab hBab hcen
  have hBE : B ⊓ (centralizer (A : Set P) ⊓ Q) = B ⊓ centralizer (A : Set P) := by
    rw [inf_comm (centralizer _) Q, ← inf_assoc, inf_eq_left.2 hBQ]
  rw [hBE] at h1
  linarith

end K7.Grp
