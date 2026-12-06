import Base.Group.Reduction7
/-!
# Toward Lemma `Velem` (§9.1): first steps

For a minimal configuration (n = 7) with `Z = Z(Q) ≤ B`:
* `exists_A`: (F1) a normal abelian `A` with `Z < A ≤ Q`, `|A : Z| = 7`;
* `card_ZQ_le`: `|Z| ≤ 7^5` (if `|Z| = 7^6`, such an `A` would be normal admissible of order
  `7^7`; the paper's "`z = 6` ⇒ `r = 1`" step);
* `ZQ_not_cyclic`: if `Q` has class `≤ 2`, then `Z` is not cyclic (Step 1 of Lemma `Velem`,
  via Corollary `cyclic`).
The exponent part of Lemma `Velem` (case (a)) is not yet formalized (`VelemStep7`).
-/
open Subgroup Kourovka
open scoped commutatorElement

namespace K7.Grp
namespace Config

variable {P : Type*} [Group P] [Finite P] {e : Bool}

lemma card_ZQ_le6 (hP : IsPGroup 7 P) (c : Config P e 7)
    (hno : ∀ K : Subgroup P, K.Normal → Adm e K → Nat.card K ≠ 7 ^ 7) :
    Nat.card c.ZQ ≤ 7 ^ 6 :=
  card_le_of_no hP (k := 6) hno (adm_le_Q hP c hno inf_le_right
    (fun x hx y hy => (c.mem_ZQ.1 hx).2 y (c.mem_ZQ.1 hy).1))

/-- (F1): a normal abelian `A`, `Z < A ≤ Q`, `|A : Z| = 7` -/
lemma exists_A (hP : IsPGroup 7 P) (c : Config P e 7)
    (hno : ∀ K : Subgroup P, K.Normal → Adm e K → Nat.card K ≠ 7 ^ 7) {z : ℕ}
    (hz : Nat.card c.ZQ = 7 ^ z) :
    ∃ A : Subgroup P, A.Normal ∧ c.ZQ ≤ A ∧ A ≤ c.Q ∧ Nat.card A = 7 ^ (z + 1) ∧
      IsAbelianSubgroup A ∧ ∃ x ∈ A, x ∉ c.ZQ := by
  have hZQ : c.ZQ ≤ c.Q := inf_le_right
  have hz6 := c.card_ZQ_le6 hP hno
  rw [hz] at hz6
  have hz6' := (Nat.pow_le_pow_iff_right (by norm_num)).1 hz6
  obtain ⟨q, hq⟩ := (hP.to_subgroup c.Q).exists_card_eq
  have hq7 : 7 ^ 7 ≤ 7 ^ q := hq ▸ c.Bcard ▸ card_le_of_le c.B_le_Q
  have hq7' := (Nat.pow_le_pow_iff_right (by norm_num)).1 hq7
  obtain ⟨A, hAn, hZA, hAQ, hAc⟩ := exists_normal_between hP hZQ (k := z + 1)
    (by rw [hz]; exact Nat.pow_dvd_pow 7 (by omega)) (by rw [hq]; exact Nat.pow_dvd_pow 7 (by omega))
  have hAab : IsAbelianSubgroup A := abelian_of_central_index (p := 7) hZA
    (by rw [hAc, hz]; ring) (fun l hl k hk => (c.mem_ZQ.1 hl).2 k (hAQ hk))
  refine ⟨A, hAn, hZA, hAQ, hAc, hAab, ?_⟩
  by_contra h
  push_neg at h
  have := card_le_of_le h
  rw [hAc, hz] at this
  have := Nat.pow_le_pow_iff_right (by norm_num : 1 < 7) |>.1 this
  omega

/-- `|Z(Q)| ≤ 7^5` -/
theorem card_ZQ_le5 (hP : IsPGroup 7 P) (c : Config P e 7)
    (hno : ∀ K : Subgroup P, K.Normal → Adm e K → Nat.card K ≠ 7 ^ 7) :
    Nat.card c.ZQ ≤ 7 ^ 5 := by
  obtain ⟨z, hz⟩ := (hP.to_subgroup c.ZQ).exists_card_eq
  have hz6 := c.card_ZQ_le6 hP hno
  rw [hz] at hz6 ⊢
  have hz6' := (Nat.pow_le_pow_iff_right (by norm_num)).1 hz6
  refine Nat.pow_le_pow_right (by norm_num) ?_
  by_contra h
  have hz' : z = 6 := by omega
  obtain ⟨A, hAn, -, hAQ, hAc, hAab, -⟩ := c.exists_A hP hno hz
  exact hno A hAn (adm_le_Q hP c hno hAQ hAab) (by rw [hAc, hz'])

/-- Step 1 of Lemma `Velem`: in class `≤ 2`, `Z(Q)` is not cyclic -/
theorem ZQ_not_cyclic (hP : IsPGroup 7 P) (c : Config P e 7) (hm : c.IsMinimal)
    (hno : ∀ K : Subgroup P, K.Normal → Adm e K → Nat.card K ≠ 7 ^ 7)
    (hcl : ⁅c.Q, c.Q⁆ ≤ c.ZQ) : ¬ IsCyclic c.ZQ := by
  intro hcyc
  obtain ⟨z, hz⟩ := (hP.to_subgroup c.ZQ).exists_card_eq
  obtain ⟨A, hAn, -, hAQ, -, hAab, x, hxA, hxZ⟩ := c.exists_A hP hno hz
  have hAQZ : ⁅A, c.Q⁆ ≤ c.ZQ := (commutator_mono hAQ le_rfl).trans hcl
  haveI : IsCyclic ↥(⁅A, c.Q⁆ : Subgroup P) :=
    isCyclic_of_injective (inclusion hAQZ) (inclusion_injective hAQZ)
  have := cyclic7 hP c hm hno hAab hAQ (fun y hy q hq => (c.mem_ZQ.1 (hAQZ hy)).2 q hq)
  exact hxZ (c.mem_ZQ.2 ⟨hAQ hxA, this x hxA⟩)

end Config
end K7.Grp
