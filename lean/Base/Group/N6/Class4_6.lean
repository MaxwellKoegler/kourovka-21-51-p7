import Base.Group.N6.Config6
/-!
# n = 6, class four (§6)

As `class4_7`: `A = γ₃Z` is abelian, normal, admissible, so `|A| ≤ 7^5` (eq 31); Lemma 61
(`|A| ≠ 7^5`, via `T1_6`); so `|A : Z| ≤ 7^3` (`Z ≠ 1`). The Frattini quotient + conic lemma
(`le_of_triple`, uniform `conic_mem`) give `A ≤ B`, hence `A ≤ L₇ = Z` and `γ₄ = 1`.
Minimality is not used.
-/
open Subgroup Kourovka
open scoped commutatorElement

namespace K7.Grp

variable {P : Type*} [Group P] [Finite P]

/-- **Class four (n = 6)**: for a configuration (n = 6) with `Z(Q) ≤ B` and class `≤ 4`, the
class is `≤ 3`. -/
theorem class4_6 (hP : IsPGroup 7 P) {e : Bool} (c : Config P e 6)
    (hno : ∀ K : Subgroup P, K.Normal → Adm e K → Nat.card K ≠ 7 ^ 6) (hZB : c.ZQ ≤ c.B)
    (h4 : c.Q.lowerCentralSeries 4 = ⊥) : c.Q.lowerCentralSeries 3 = ⊥ := by
  classical
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  haveI := c.Q_normal
  obtain ⟨-, hZL⟩ := Config.ZQ_eq_L6 hP c hno hZB
  have hZ : ∀ z ∈ c.ZQ, ∀ q ∈ c.Q, z * q = q * z := fun z hz => (c.mem_ZQ.1 hz).2
  have hZQ : c.ZQ ≤ c.Q := inf_le_right
  have hZab : IsAbelianSubgroup c.ZQ := fun x hx y hy => hZ x hx y (hZQ hy)
  have hZQc : ⁅c.ZQ, c.Q⁆ = ⊥ := by
    rw [eq_bot_iff, commutator_le]
    intro z hz q hq
    rw [mem_bot, commutatorElement_eq_one_iff_mul_comm]; exact hZ z hz q hq
  by_contra hne
  have h3Z : c.Q.lowerCentralSeries 3 ≤ c.ZQ := fun x hx =>
    c.mem_ZQ.2 ⟨lcs_le_Q _ 3 hx, central_of_lcs h4 hx⟩
  have h5 : c.Q.lowerCentralSeries 5 = ⊥ :=
    eq_bot_iff.2 (h4 ▸ lowerCentralSeries_antitone _ (by norm_num))
  have h3ab : IsAbelianSubgroup (c.Q.lowerCentralSeries 2) := by
    intro x hx y hy
    have h := commutator_lcs_le c.Q 2 2 (commutator_mem_commutator hx hy)
    rw [show 2 + 2 + 1 = 5 by rfl, h5, mem_bot, commutatorElement_eq_one_iff_mul_comm] at h
    exact h
  set A := c.Q.lowerCentralSeries 2 ⊔ c.ZQ with hA
  have hAab : IsAbelianSubgroup A :=
    sup_abelian h3ab hZab (fun x hx z hz => (hZ z hz x (lcs_le_Q _ 2 hx)).symm)
  have hAQ : A ≤ c.Q := sup_le (lcs_le_Q _ 2) hZQ
  have hAadm : Adm e A := Config.adm_le_Q6 hP c hno hAQ hAab
  have hcommA : ⁅A, c.Q⁆ = c.Q.lowerCentralSeries 3 := by
    rw [hA, commutator_sup_right, hZQc, sup_bot_eq, ← lowerCentralSeries_succ]
  have hA6 : Nat.card A ≤ 7 ^ 5 := card_le_of_no hP (k := 5) hno hAadm
  -- if `A` is central in `Q`, then `γ₄ = 1`
  have hAcen : (∀ a ∈ A, ∀ q ∈ c.Q, a * q = q * a) → False := by
    intro hcen
    apply hne
    rw [lowerCentralSeries_succ, eq_bot_iff, commutator_le]
    intro a ha q hq
    rw [mem_bot, commutatorElement_eq_one_iff_mul_comm]
    exact hcen a (mem_sup_left ha) q hq
  -- Lemma 61: `|A| ≠ 7^5`
  have hA5 : Nat.card A ≤ 7 ^ 4 := by
    obtain ⟨a, ha⟩ := (hP.to_subgroup A).exists_card_eq
    rw [ha] at hA6 ⊢
    have ha6 := (Nat.pow_le_pow_iff_right (by norm_num)).1 hA6
    refine Nat.pow_le_pow_right (by norm_num) ?_
    by_contra hlt
    have hAc : Nat.card A = 7 ^ 5 := by rw [ha, show a = 5 by omega]
    have hT1 := Config.T1_6 hP c hno hAadm hAc hAQ
    have h1A : c.Q.lowerCentralSeries 1 ≤ A := by
      intro x hx
      rw [← hT1]
      refine mem_inf.2 ⟨mem_centralizer_iff.2 fun y hy => ?_, lcs_le_Q _ 1 hx⟩
      have hyA : A ≤ centralizer {x} := by
        refine sup_le (fun y hy => ?_) (fun z hz => ?_)
        · rw [mem_centralizer_singleton_iff]
          have h := commutator_lcs_le c.Q 1 2 (commutator_mem_commutator hx hy)
          rw [show 1 + 2 + 1 = 4 by rfl, h4, mem_bot, commutatorElement_eq_one_iff_mul_comm] at h
          exact h.symm
        · rw [mem_centralizer_singleton_iff]; exact hZ z hz x (lcs_le_Q _ 1 hx)
      exact mem_centralizer_singleton_iff.1 (hyA hy)
    have h23 : c.Q.lowerCentralSeries 2 ≤ c.Q.lowerCentralSeries 3 := by
      calc c.Q.lowerCentralSeries 2 = ⁅c.Q.lowerCentralSeries 1, c.Q⁆ := rfl
        _ ≤ ⁅A, c.Q⁆ := commutator_mono h1A le_rfl
        _ = _ := hcommA
    apply hne
    rw [eq_bot_iff, ← h4, lowerCentralSeries_succ]
    exact commutator_mono h23 le_rfl
  -- `Z ≠ 1`, as `γ₄ ≤ Z` and `γ₄ ≠ 1`
  have hZ7 : 7 ≤ Nat.card c.ZQ := by
    obtain ⟨z, hz⟩ := (hP.to_subgroup c.ZQ).exists_card_eq
    rw [hz]
    rcases Nat.eq_zero_or_pos z with rfl | hz0
    · rw [pow_zero, card_eq_one] at hz
      exact absurd (eq_bot_iff.2 (hz ▸ h3Z)) hne
    · calc 7 = 7 ^ 1 := by norm_num
        _ ≤ 7 ^ z := Nat.pow_le_pow_right (by norm_num) hz0
  -- the Frattini-quotient/conic argument: `A ≤ B`
  set X : Set P := ⋃ i, (c.Bi i : Set P)
  have hQX : c.Q = closure X := iSup_eq_closure _
  have hF2 : c.Q.lowerCentralSeries 2 ≤ closure (leftComm X 2) ⊔ c.Q.lowerCentralSeries 3 := by
    haveI : (closure X).Normal := hQX ▸ c.Q_normal
    have := lcs_le_closure_leftComm X 2
    rwa [← hQX] at this
  set T : Set P := {y | y ∈ leftComm X 2 ∧ y ≠ 1}
  have hTA : T ⊆ A := by
    rintro y ⟨hy, -⟩
    have := leftComm_le X 2 hy
    rw [← hQX] at this
    exact mem_sup_left this
  have hgen : A ≤ closure T ⊔ c.ZQ := by
    refine sup_le (hF2.trans (sup_le ?_ (h3Z.trans le_sup_right))) le_sup_right
    refine (closure_le _).2 fun y hy => ?_
    by_cases h1 : y = 1
    · rw [h1]; exact one_mem _
    · exact mem_sup_left (subset_closure ⟨hy, h1⟩)
  have hAB : A ≤ c.B := by
    refine le_of_triple hP c.g hAab (fun x hx => ?_) le_sup_right (fun x hx => ?_) hZB
      (by nlinarith) T hTA hgen ?_
    · have := (inferInstance : A.Normal).conj_mem x hx c.g⁻¹
      rwa [inv_inv] at this
    · have := c.ZQ_normal.conj_mem x hx c.g⁻¹
      rwa [inv_inv] at this
    · rintro t ⟨ht, ht1⟩
      rcases leftComm_mem c.Bi_le_Q c.normBy c.Bi_abelian 2 t ht with h | ⟨J, hJ, htJ⟩
      · exact absurd h ht1
      obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 hJ
      have hv : ∀ i j : ZMod 7, i ≠ j → (⟨i.val, ZMod.val_lt i⟩ : Fin 7) ≠ ⟨j.val, ZMod.val_lt j⟩ :=
        fun i j hij h => hij (ZMod.val_injective _ (Fin.mk.inj h))
      refine ⟨⟨x.val, ZMod.val_lt x⟩, ⟨y.val, ZMod.val_lt y⟩, ⟨z.val, ZMod.val_lt z⟩,
        hv _ _ hxy, hv _ _ hyz, hv _ _ hxz, ?_, ?_, ?_⟩
      · exact (c.mem_Bi x t).1 (htJ x (by simp))
      · exact (c.mem_Bi y t).1 (htJ y (by simp))
      · exact (c.mem_Bi z t).1 (htJ z (by simp))
  -- then `A ≤ B_i` for all `i`, so `A ≤ L₇ = Z`
  apply hAcen
  intro a ha q hq
  have haZ : a ∈ c.ZQ := by
    rw [hZL]
    refine mem_Lr_seven.2 fun i => ?_
    rw [c.mem_Bi]
    apply hAB
    have := (inferInstance : A.Normal).conj_mem a ha (c.g ^ i.val)⁻¹
    rwa [inv_inv] at this
  exact hZ a haZ q hq

end K7.Grp
