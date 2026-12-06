import Base.Group.Class3
/-!
# n = 6: configurations (`Config P e 6`) and the derived lemmas

The hypothesis `hno6` (paper (eq 31)): no normal admissible subgroup of `P` of order `7^6`.
For a configuration with `n = 6` we derive the n = 7-style statements:
* `Q_card6`: `|Q| ≥ 7^7` (`Q ≠ B`, as `B` is not normal);
* `L4_card6`: `|L₄| ≤ 7^5`;
* **`top_layers6`** (Lemma 33): the abstract `top_layers` applies; `L₅ = L₆ = L₇ ≤ Z(Q)`,
  class `≤ 5`, exponent 7 of `Q` in case (b);
* `adm_le_Q6`, `minimality6`, `cyclic6`, `T1_6` (`|A| = 7^5 ⇒ C_Q(A) = A`), `ZinB6`, `ZQ_eq_L6`,
  `exists_minimal6`.
-/
open Subgroup Kourovka
open scoped commutatorElement

namespace K7.Grp
namespace Config

variable {P : Type*} [Group P] [Finite P] {e : Bool}

/-- `Q ≠ B`, so `|Q| ≥ 7^7` -/
lemma Q_card6 (hP : IsPGroup 7 P) (c : Config P e 6)
    (hno : ∀ K : Subgroup P, K.Normal → Adm e K → Nat.card K ≠ 7 ^ 6) : 7 ^ 7 ≤ Nat.card c.Q := by
  obtain ⟨q, hq⟩ := (hP.to_subgroup c.Q).exists_card_eq
  have h6 : 7 ^ 6 ≤ 7 ^ q := hq ▸ c.Bcard ▸ card_le_of_le c.B_le_Q
  have h6' := (Nat.pow_le_pow_iff_right (by norm_num)).1 h6
  rw [hq]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  by_contra h
  have hq6 : q = 6 := by omega
  have hQB : c.Q = c.B := (eq_of_le_of_card_ge c.B_le_Q (by rw [hq, c.Bcard, hq6])).symm
  exact hno c.Q c.Q_normal (hQB ▸ c.Badm) (by rw [hq, hq6])

lemma L4_card6 [Fact (Nat.Prime 7)] (hP : IsPGroup 7 P) (c : Config P e 6)
    (hno : ∀ K : Subgroup P, K.Normal → Adm e K → Nat.card K ≠ 7 ^ 6) :
    Nat.card (Lr c.Bi 4) ≤ 7 ^ 5 :=
  card_le_of_no hP (k := 5) hno c.L4_adm

/-- **Lemma 33 for configurations** (n = 6): `L₅ = L₆ = L₇ ≤ Z(Q)`, `γ₆(Q) = 1`, and in case (b)
`Q` has exponent 7. -/
theorem top_layers6 [Fact (Nat.Prime 7)] (hP : IsPGroup 7 P) (c : Config P e 6)
    (hno : ∀ K : Subgroup P, K.Normal → Adm e K → Nat.card K ≠ 7 ^ 6) :
    Lr c.Bi 5 = Lr c.Bi 7 ∧ Lr c.Bi 6 = Lr c.Bi 7 ∧ (∀ x ∈ Lr c.Bi 7, ∀ q ∈ c.Q, x * q = q * x) ∧
      c.Q.lowerCentralSeries 5 = ⊥ ∧ (e = true → ∀ x ∈ c.Q, x ^ 7 = 1) := by
  obtain ⟨h5, h6, hc⟩ := top_layers hP (B := c.Bi) (Q := c.Q) rfl c.normBy c.Bi_abelian c.hg
    ((c.L4_card6 hP hno).trans (by norm_num)) (c.Q_card6 hP hno) (fun K hKn hKQ hKab hcl hKc => by
      haveI := hKn
      obtain ⟨K', hK'n, hK'K, hK'c⟩ := exists_normal_le hP (N := K) (k := 6)
        (by rw [hKc]; exact Nat.pow_dvd_pow 7 (by norm_num))
      exact hno K' hK'n ⟨fun x hx y hy => hKab x (hK'K hx) y (hK'K hy),
        fun he x hx => c.Q_exp hcl he x (hKQ (hK'K hx))⟩ hK'c)
  have hcl5 : c.Q.lowerCentralSeries 5 = ⊥ := by
    apply le_bot_iff.1
    rw [lowerCentralSeries_succ, commutator_le]
    intro x hx q hq
    have hx7 : x ∈ Lr c.Bi 7 := h5 ▸ lcs_le_Lr (B := c.Bi) rfl c.normBy c.Bi_abelian 4 hx
    rw [mem_bot, commutatorElement_eq_one_iff_mul_comm]
    exact hc x hx7 q hq
  have hcl6 : c.Q.lowerCentralSeries 6 = ⊥ :=
    le_bot_iff.1 (hcl5 ▸ c.Q.lowerCentralSeries_antitone (by norm_num : 5 ≤ 6))
  exact ⟨h5, h6, hc, hcl5, c.Q_exp hcl6⟩

/-- in a configuration with `n = 6`, every abelian subgroup of `Q` is admissible -/
lemma adm_le_Q6 [Fact (Nat.Prime 7)] (hP : IsPGroup 7 P) (c : Config P e 6)
    (hno : ∀ K : Subgroup P, K.Normal → Adm e K → Nat.card K ≠ 7 ^ 6)
    {X : Subgroup P} (hX : X ≤ c.Q) (hab : IsAbelianSubgroup X) : Adm e X :=
  ⟨hab, fun he x hx => (top_layers6 hP c hno).2.2.2.2 he x (hX hx)⟩

lemma hadm_centralizer6 [Fact (Nat.Prime 7)] (hP : IsPGroup 7 P) (c : Config P e 6)
    (hno : ∀ K : Subgroup P, K.Normal → Adm e K → Nat.card K ≠ 7 ^ 6)
    {A : Subgroup P} [A.Normal] (hAab : IsAbelianSubgroup A) (hAQ : A ≤ c.Q) :
    ∀ B', B' ≤ (c.B ⊓ (centralizer (A : Set P) ⊓ c.Q)) ⊔ A → Adm e B' := by
  intro B' hB'
  refine Adm.mono (adm_le_Q6 hP c hno ?_ ?_) hB'
  · exact sup_le (inf_le_left.trans c.B_le_Q) hAQ
  · refine sup_abelian (fun x hx y hy => c.Badm.1 x (mem_inf.1 hx).1 y (mem_inf.1 hy).1) hAab ?_
    intro x hx a ha
    exact (mem_centralizer_iff.1 (mem_inf.1 (mem_inf.1 hx).2).1 a ha).symm

/-- **Minimality lemma, configuration form** (n = 6) -/
theorem minimality6 [Fact (Nat.Prime 7)] (hP : IsPGroup 7 P) (c : Config P e 6)
    (hm : c.IsMinimal) (hno : ∀ K : Subgroup P, K.Normal → Adm e K → Nat.card K ≠ 7 ^ 6)
    {A : Subgroup P} [A.Normal] (hAab : IsAbelianSubgroup A) (hAQ : A ≤ c.Q)
    (hAZ : ¬ ∀ a ∈ A, ∀ q ∈ c.Q, a * q = q * a) :
    Nat.card (c.B ⊓ (centralizer (A : Set P) ⊓ c.Q) : Subgroup P) * Nat.card A <
      Nat.card c.B * Nat.card (A ⊓ c.B : Subgroup P) := by
  have hAE : A ≤ centralizer (A : Set P) ⊓ c.Q :=
    le_inf (fun x hx => mem_centralizer_iff.2 fun y hy => hAab y hy x hx) hAQ
  have hEc : ∀ e ∈ centralizer (A : Set P) ⊓ c.Q, ∀ a ∈ A, e * a = a * e :=
    fun e he a ha => (mem_centralizer_iff.1 (mem_inf.1 he).1 a ha).symm
  exact minimality hP c.BM c.Bn c.Badm.1 hAab hAE (hAQ.trans c.Q_le_M) hEc (Adm e)
    (hadm_centralizer6 hP c hno hAab hAQ) (c.hmin_of_minimal hm (c.card_lt_of_not_central hAZ))

/-- **Corollary `cyclic`, configuration form** (n = 6) -/
theorem cyclic6 [Fact (Nat.Prime 7)] (hP : IsPGroup 7 P) (c : Config P e 6)
    (hm : c.IsMinimal) (hno : ∀ K : Subgroup P, K.Normal → Adm e K → Nat.card K ≠ 7 ^ 6)
    {A : Subgroup P} [A.Normal] (hAab : IsAbelianSubgroup A) (hAQ : A ≤ c.Q)
    (hcen : ∀ x ∈ ⁅A, c.Q⁆, ∀ q ∈ c.Q, x * q = q * x) [IsCyclic ↥(⁅A, c.Q⁆ : Subgroup P)] :
    ∀ a ∈ A, ∀ q ∈ c.Q, a * q = q * a := by
  by_contra hAZ
  exact cyclic_corollary hP c.BM c.Bn c.Badm.1 c.B_le_Q hAab hAQ (hAQ.trans c.Q_le_M) hcen
    (Adm e) (hadm_centralizer6 hP c hno hAab hAQ)
    (c.hmin_of_minimal hm (c.card_lt_of_not_central hAZ))

/-- **Lemma `T1`, configuration form** (n = 6): `A ⊴ P` admissible of order `7^5`, `A ≤ Q` ⇒
`C_Q(A) = A`. -/
theorem T1_6 [Fact (Nat.Prime 7)] (hP : IsPGroup 7 P) (c : Config P e 6)
    (hno : ∀ K : Subgroup P, K.Normal → Adm e K → Nat.card K ≠ 7 ^ 6)
    {A : Subgroup P} [A.Normal] (hA : Adm e A) (hAc : Nat.card A = 7 ^ 5) (hAQ : A ≤ c.Q) :
    centralizer (A : Set P) ⊓ c.Q = A :=
  centralizer_eq_self hP hAQ hA.1 hAc (Adm e) (fun K hKQ hK => adm_le_Q6 hP c hno hKQ hK)
    (fun K hKn _ hK => hno K hKn hK)

/-- **Lemma `ZinB`, configuration form** (n = 6) -/
theorem ZinB6 [Fact (Nat.Prime 7)] (hP : IsPGroup 7 P) (c : Config P e 6)
    (hm : c.IsMinimal) (hno : ∀ K : Subgroup P, K.Normal → Adm e K → Nat.card K ≠ 7 ^ 6) :
    ∃ c' : Config P e 6, c'.M = c.M ∧ c'.g = c.g ∧ c'.Q = c.Q ∧ c'.IsMinimal ∧ c.ZQ ≤ c'.B := by
  have hZab : IsAbelianSubgroup c.ZQ := fun x hx y hy =>
    (c.mem_ZQ.1 hx).2 y (c.mem_ZQ.1 hy).1
  have hZQ : c.ZQ ≤ c.Q := inf_le_right
  have hZc : Nat.card c.ZQ ≤ 7 ^ 6 :=
    (card_le_of_no hP (k := 5) hno (adm_le_Q6 hP c hno hZQ hZab)).trans (by norm_num)
  obtain ⟨B', hZB', hB'BZ, hB'n, hB'ab, hB'c⟩ := exists_config_above hP c.BM c.Bn c.Badm.1
    (hZQ.trans c.Q_le_M) hZab (fun z hz b hb => (c.mem_ZQ.1 hz).2 b (c.B_le_Q hb)) c.Bcard hZc
  have hB'Q : B' ≤ c.Q := hB'BZ.trans (sup_le c.B_le_Q hZQ)
  set c' := c.withB B' (hB'Q.trans c.Q_le_M) hB'n (adm_le_Q6 hP c hno hB'Q hB'ab) hB'c
  have hQ' : c'.Q = c.Q := eq_of_le_of_card_ge (c'.Q_le_of_normal hB'Q) (hm c')
  refine ⟨c', rfl, rfl, hQ', fun c'' => hQ' ▸ hm c'', hZB'⟩

/-- consequences of `Z(Q) ≤ B` (n = 6): `Z(Q) ≤ B_i` for all `i`, and `Z(Q) = L₇` -/
theorem ZQ_eq_L6 [Fact (Nat.Prime 7)] (hP : IsPGroup 7 P) (c : Config P e 6)
    (hno : ∀ K : Subgroup P, K.Normal → Adm e K → Nat.card K ≠ 7 ^ 6) (hZB : c.ZQ ≤ c.B) :
    (∀ i, c.ZQ ≤ c.Bi i) ∧ c.ZQ = Lr c.Bi 7 := by
  have hZi : ∀ i, c.ZQ ≤ c.Bi i := by
    intro i x hx
    rw [mem_Bi]
    apply hZB
    have := c.ZQ_normal.conj_mem x hx (c.g ^ i.val)⁻¹
    rwa [inv_inv] at this
  refine ⟨hZi, le_antisymm (fun x hx => mem_Lr_seven.2 fun i => hZi i hx) ?_⟩
  intro x hx
  exact c.mem_ZQ.2 ⟨Lr_le c.Bi_le_Q (by norm_num) hx, (top_layers6 hP c hno).2.2.1 x hx⟩

/-- `|Z(Q)| ≤ 7^5` -/
lemma card_ZQ6 [Fact (Nat.Prime 7)] (hP : IsPGroup 7 P) (c : Config P e 6)
    (hno : ∀ K : Subgroup P, K.Normal → Adm e K → Nat.card K ≠ 7 ^ 6) :
    Nat.card c.ZQ ≤ 7 ^ 5 :=
  card_le_of_no hP (k := 5) hno (adm_le_Q6 hP c hno inf_le_right
    (fun x hx y hy => (c.mem_ZQ.1 hx).2 y (c.mem_ZQ.1 hy).1))

end Config

/-- a configuration with `|Q|` least exists as soon as one exists (any `n`) -/
lemma exists_minimal_n {P : Type} [Group P] [Finite P] {e : Bool} {n : ℕ} (c : Config P e n) :
    ∃ c₀ : Config P e n, c₀.IsMinimal := by
  classical
  have hex : ∃ k, ∃ c' : Config P e n, Nat.card c'.Q = k := ⟨_, c, rfl⟩
  obtain ⟨c₀, hc₀⟩ := Nat.find_spec hex
  refine ⟨c₀, fun c' => ?_⟩
  rw [hc₀]
  exact Nat.find_min' hex ⟨c', rfl⟩

end K7.Grp
