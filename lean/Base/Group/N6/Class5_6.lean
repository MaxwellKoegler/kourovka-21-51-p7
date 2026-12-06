import Base.Group.N6.Config6
/-!
# n = 6, Proposition B: class at most 4

For a configuration (n = 6) with `Z = Z(Q) ≤ B`: `γ₅(Q) = 1` (Mathlib: `Q.lowerCentralSeries 4 = ⊥`).
Proof as `class5_7`: if `γ₅ ≠ 1`, then `γ₅ ≤ L₅ = Z`; (F2) + `leftComm_mem` + `label_choice` +
`chain4` give `7^4·|Z| ≤ |γ₄Z|`. `γ₃Z` is abelian, normal and admissible, so `|γ₃Z| ≤ 7^5`
(eq 31), and `γ₃Z > γ₄Z`; hence `|Z| = 1`, so `γ₄ ≤ Z = 1`: contradiction.
(The paper proves `L₄ ≤ Z(Q)` directly; with `Z(Q) ≤ B` the same chain argument applied to `γ₄`
is shorter and suffices. Minimality of the configuration is not needed here.)
-/
open Subgroup Kourovka
open scoped commutatorElement

namespace K7.Grp

variable {P : Type*} [Group P]

/-- **Proposition B (n = 6)**, in the form `class ≤ 4`: for a configuration (n = 6) with
`Z(Q) ≤ B`, `γ₅(Q) = 1`. -/
theorem class5_6 [Finite P] (hP : IsPGroup 7 P) {e : Bool} (c : Config P e 6)
    (hno : ∀ K : Subgroup P, K.Normal → Adm e K → Nat.card K ≠ 7 ^ 6) (hZB : c.ZQ ≤ c.B) :
    c.Q.lowerCentralSeries 4 = ⊥ := by
  classical
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  haveI := c.Q_normal
  obtain ⟨h5, -, -, hcl5, -⟩ := Config.top_layers6 hP c hno
  obtain ⟨-, hZL⟩ := Config.ZQ_eq_L6 hP c hno hZB
  have hZ : ∀ z ∈ c.ZQ, ∀ q ∈ c.Q, z * q = q * z := fun z hz => (c.mem_ZQ.1 hz).2
  have hZQ : c.ZQ ≤ c.Q := inf_le_right
  have hZab : IsAbelianSubgroup c.ZQ := fun x hx y hy => hZ x hx y (hZQ hy)
  have h4Z : c.Q.lowerCentralSeries 4 ≤ c.ZQ := by
    rw [hZL, ← h5]; exact lcs_le_Lr rfl c.normBy c.Bi_abelian 4
  have hZQc : ⁅c.ZQ, c.Q⁆ = ⊥ := by
    rw [eq_bot_iff, commutator_le]
    intro z hz q hq
    rw [mem_bot, commutatorElement_eq_one_iff_mul_comm]; exact hZ z hz q hq
  by_contra hne
  -- Step 1: a commutator `t ∈ B_J ∩ γ₄`, `|J| = 4`, with `[t, b'] ≠ 1`, `b' ∈ B_{j'}`
  set X : Set P := ⋃ i, (c.Bi i : Set P)
  have hQX : c.Q = closure X := iSup_eq_closure _
  have hF2 : c.Q.lowerCentralSeries 3 ≤ closure (leftComm X 3) ⊔ c.Q.lowerCentralSeries 4 := by
    haveI : (closure X).Normal := hQX ▸ c.Q_normal
    have := lcs_le_closure_leftComm X 3
    rwa [← hQX] at this
  obtain ⟨J, hJ, t, htJ, ht3, j', hj'J, b', hb', htb'⟩ : ∃ J : Finset (ZMod 7), J.card = 4 ∧
      ∃ t, (∀ i ∈ J, t ∈ c.Bi i) ∧ t ∈ c.Q.lowerCentralSeries 3 ∧
        ∃ j', j' ∉ J ∧ ∃ b' ∈ c.Bi j', t * b' ≠ b' * t := by
    by_contra hall
    push Not at hall
    apply hne
    have hlc : ∀ y ∈ leftComm X 3, c.Q ≤ centralizer {y} := by
      intro y hy
      have hy3 : y ∈ c.Q.lowerCentralSeries 3 := by
        have := leftComm_le X 3 hy; rwa [← hQX] at this
      rw [hQX, closure_le]
      intro x hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
      rw [SetLike.mem_coe, mem_centralizer_singleton_iff]
      rcases leftComm_mem c.Bi_le_Q c.normBy c.Bi_abelian 3 y hy with rfl | ⟨J, hJ, hyJ⟩
      · simp
      · by_cases hiJ : i ∈ J
        · exact c.Bi_abelian i x hi y (hyJ i hiJ)
        · exact (hall J hJ y hyJ hy3 i hiJ x hi).symm
    have hcen : c.Q.lowerCentralSeries 3 ≤ centralizer (c.Q : Set P) := by
      refine hF2.trans (sup_le ((closure_le _).2 fun y hy => ?_) ?_)
      · rw [SetLike.mem_coe, mem_centralizer_iff]
        intro q hq
        exact (mem_centralizer_singleton_iff.1 (hlc y hy hq))
      · intro x hx
        rw [mem_centralizer_iff]
        intro q hq
        exact (hZ x (h4Z hx) q hq).symm
    rw [lowerCentralSeries_succ, eq_bot_iff, commutator_le]
    intro a ha q hq
    rw [mem_bot, commutatorElement_eq_one_iff_mul_comm]
    exact (mem_centralizer_iff.1 (hcen ha) q hq).symm
  -- the label `j` and the chain
  set 𝒩 := Finset.univ.filter (fun k => k ∉ J ∧ ∃ y ∈ c.Bi k, t * y ≠ y * t) with h𝒩
  have hj'N : j' ∈ 𝒩 := by simp only [h𝒩, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hj'J, b', hb', htb'⟩
  have hNc : 𝒩.card ≤ 3 := by
    have : 𝒩 ⊆ Jᶜ := fun k hk => Finset.mem_compl.2 (Finset.mem_filter.1 hk).2.1
    have h2 := Finset.card_le_card this
    rw [Finset.card_compl, hJ, ZMod.card] at h2
    omega
  obtain ⟨j, hjN, γ, hγ⟩ := label_choice 𝒩 ⟨j', hj'N⟩ hNc
  obtain ⟨-, -, b, hb, htb⟩ := Finset.mem_filter.1 hjN
  set r : Fin 4 → ℕ := fun k => (((k : ℕ) : ZMod 7) * γ).val with hr
  have hrc : ∀ k, ((r k : ℕ) : ZMod 7) = ((k : ℕ) : ZMod 7) * γ := fun k => ZMod.natCast_zmod_val _
  set tt : Fin 4 → P := fun k => c.g ^ r k * t * (c.g ^ r k)⁻¹
  set bb : Fin 4 → P := fun k => c.g ^ r k * b * (c.g ^ r k)⁻¹
  have hbbQ : ∀ k, bb k ∈ c.Q := fun k => c.Q_normal.conj_mem b (c.Bi_le_Q j hb) _
  have hchain := chain4 hP (Z := c.ZQ) (H := c.Q.lowerCentralSeries 3 ⊔ c.ZQ) tt bb le_sup_right
    (fun k => mem_sup_left ((lowerCentralSeries_normal c.Q 3).conj_mem t ht3 _))
    (fun k z hz => hZ z hz _ (hbbQ k))
    (by
      intro i k hik
      set y := (c.g ^ r i)⁻¹ * bb k * c.g ^ r i
      have hbk : bb k ∈ c.Bi (j + ((k : ℕ) : ZMod 7) * γ) := by
        rw [← hrc k]; exact (conj_mem_iff c.hg (r k) j b).1 hb
      have hy : y ∈ c.Bi (j + ((k : ℕ) : ZMod 7) * γ - ((i : ℕ) : ZMod 7) * γ) := by
        rw [conj_mem_iff c.hg (r i), hrc i, sub_add_cancel]
        convert hbk using 1
        simp only [y]; group
      have hty : t * y = y * t := by
        by_contra hty
        by_cases hmJ : j + ((k : ℕ) : ZMod 7) * γ - ((i : ℕ) : ZMod 7) * γ ∈ J
        · exact hty (c.Bi_abelian _ t (htJ _ hmJ) y hy)
        · have hmN : j + ((k : ℕ) : ZMod 7) * γ - ((i : ℕ) : ZMod 7) * γ ∈ 𝒩 :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hmJ, y, hy, hty⟩
          exact hγ _ hmN i k hik (by ring)
      calc tt i * bb k = c.g ^ r i * (t * y) * (c.g ^ r i)⁻¹ := by simp only [tt, y]; group
        _ = c.g ^ r i * (y * t) * (c.g ^ r i)⁻¹ := by rw [hty]
        _ = bb k * tt i := by simp only [tt, y]; group)
    (by
      intro k h
      apply htb
      have : c.g ^ r k * (t * b) * (c.g ^ r k)⁻¹ = c.g ^ r k * (b * t) * (c.g ^ r k)⁻¹ := by
        calc c.g ^ r k * (t * b) * (c.g ^ r k)⁻¹ = tt k * bb k := by simp only [tt, bb]; group
          _ = bb k * tt k := h
          _ = _ := by simp only [tt, bb]; group
      simpa using this)
  -- Step 2: `γ₃Z` abelian of order `≤ 7^6`, `γ₃Z > γ₄Z`, so `|Z| = 7`
  have h3ab : IsAbelianSubgroup (c.Q.lowerCentralSeries 2) := by
    intro x hx y hy
    have h := commutator_lcs_le c.Q 2 2 (commutator_mem_commutator hx hy)
    rw [show 2 + 2 + 1 = 5 by rfl, hcl5, mem_bot, commutatorElement_eq_one_iff_mul_comm] at h
    exact h
  have h3Zab : IsAbelianSubgroup (c.Q.lowerCentralSeries 2 ⊔ c.ZQ) :=
    sup_abelian h3ab hZab (fun x hx z hz => (hZ z hz x (lcs_le_Q _ 2 hx)).symm)
  have h3Zc : Nat.card (c.Q.lowerCentralSeries 2 ⊔ c.ZQ : Subgroup P) ≤ 7 ^ 5 :=
    card_le_of_no hP (k := 5) hno
      (Config.adm_le_Q6 hP c hno (sup_le (lcs_le_Q _ 2) hZQ) h3Zab)
  have hcomm4 : ⁅c.Q.lowerCentralSeries 3 ⊔ c.ZQ, c.Q⁆ = c.Q.lowerCentralSeries 4 := by
    rw [commutator_sup_right, hZQc, sup_bot_eq, ← lowerCentralSeries_succ]
  have hlt : c.Q.lowerCentralSeries 3 ⊔ c.ZQ < c.Q.lowerCentralSeries 2 ⊔ c.ZQ := by
    refine lt_of_le_of_ne (sup_le_sup_right (lowerCentralSeries_antitone _ (by norm_num)) _)
      fun heq => hne ?_
    have h34 : c.Q.lowerCentralSeries 3 ≤ c.Q.lowerCentralSeries 4 := by
      calc c.Q.lowerCentralSeries 3 = ⁅c.Q.lowerCentralSeries 2, c.Q⁆ := rfl
        _ ≤ ⁅c.Q.lowerCentralSeries 2 ⊔ c.ZQ, c.Q⁆ := commutator_mono le_sup_left le_rfl
        _ = c.Q.lowerCentralSeries 4 := by rw [← heq, hcomm4]
    rw [eq_bot_iff, ← hcl5, lowerCentralSeries_succ]
    exact commutator_mono h34 le_rfl
  have hc1 := card_mul_le_of_lt' hP hlt
  have hZ1 : Nat.card c.ZQ ≤ 1 := by
    have : 7 ^ 5 * Nat.card c.ZQ ≤ 7 ^ 5 := by nlinarith
    omega
  apply hne
  rw [card_le_one_iff_eq_bot] at hZ1
  exact eq_bot_iff.2 (hZ1 ▸ h4Z)

end K7.Grp
