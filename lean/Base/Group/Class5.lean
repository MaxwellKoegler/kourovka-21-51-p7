import Base.Group.Velem7
import Base.Group.F2
/-!
# Proposition n7class5 (§8.1): `Q` has class at most 4

For a minimal configuration (n = 7) with `Z = Z(Q) ≤ B`: `γ₅(Q) = 1`
(Mathlib indexing: `Q.lowerCentralSeries 4 = ⊥`).

Proof (paper): if `γ₅ ≠ 1`, then `γ₅ ≤ L₅ = Z`.
* Step 1 (`|γ₄Z : Z| ≥ 7^4`): by (F2) `γ₄` is generated mod `γ₅` by left-normed commutators
  `[a₁,a₂,a₃,a₄]`, `a_l ∈ B_{i_l}`; such a commutator is `1` or lies in `B_I`, `|I| = 4`
  (`leftComm_mem`). As `[γ₄, Q] ≠ 1`, one of them, `t ∈ B_I`, has `[t, b'] ≠ 1` for some
  `b' ∈ B_{j'}`. The label lemma (`label_choice`, `decide`) gives `j` and `r_k = kγ` and the
  chain argument of Proposition B (`chain4`) gives `7^4 · |Z| ≤ |γ₄Z|`.
* Step 2: `γ₃Z` is abelian, normal, admissible, so `|γ₃Z| ≤ 7^6`; `γ₃Z > γ₄Z`; hence `|Z| = 7`,
  and Corollary `cyclic` for `γ₄Z` gives `γ₅ = 1`.
-/
open Subgroup Kourovka
open scoped commutatorElement

namespace K7.Grp

variable {P : Type*} [Group P]

/-- the label choice of Proposition B: for `𝒩 ⊆ ZMod 7` nonempty with `|𝒩| ≤ 3` there are
`j ∈ 𝒩` and `γ` with `iγ - kγ ≠ j - n` for all `n ∈ 𝒩`, `i < k ≤ 3` (Lemma `gamma` plus the
midpoint argument; checked by `decide`) -/
theorem label_choice : ∀ 𝒩 : Finset (ZMod 7), 𝒩.Nonempty → 𝒩.card ≤ 3 →
    ∃ j ∈ 𝒩, ∃ γ : ZMod 7, ∀ n ∈ 𝒩, ∀ i k : Fin 4, i < k →
      ((i : ℕ) : ZMod 7) * γ - ((k : ℕ) : ZMod 7) * γ ≠ j - n := by
  decide +kernel

/-- `[a, b] ∈ N` if `a ∈ N` and `b` normalises `N` -/
lemma comm_mem_left {N : Subgroup P} {a b : P} (ha : a ∈ N) (hb : ∀ n ∈ N, b * n * b⁻¹ ∈ N) :
    ⁅a, b⁆ ∈ N := by
  rw [commutatorElement_def]
  have := hb a⁻¹ (inv_mem ha)
  rw [show a * b * a⁻¹ * b⁻¹ = a * (b * a⁻¹ * b⁻¹) by group]
  exact mul_mem ha this

lemma comm_mem_right {N : Subgroup P} {a b : P} (hb : b ∈ N) (ha : ∀ n ∈ N, a * n * a⁻¹ ∈ N) :
    ⁅a, b⁆ ∈ N := by
  rw [commutatorElement_def]
  exact mul_mem (ha b hb) (inv_mem hb)

/-- a strict chain `Z < A₀ < A₁ < A₂ < A₃ ≤ H` detected by centralisers -/
lemma chain4 [Finite P] {p : ℕ} [Fact p.Prime] (hP : IsPGroup p P) {Z H : Subgroup P}
    (t b : Fin 4 → P) (hZH : Z ≤ H) (htH : ∀ k, t k ∈ H)
    (hZb : ∀ k, ∀ z ∈ Z, z * b k = b k * z)
    (hlow : ∀ i k, i < k → t i * b k = b k * t i) (hdiag : ∀ k, t k * b k ≠ b k * t k) :
    p ^ 4 * Nat.card Z ≤ Nat.card H := by
  set A : ℕ → Subgroup P := fun m => Z ⊔ closure {x | ∃ i : Fin 4, (i : ℕ) < m ∧ t i = x}
    with hA
  have hAH : ∀ m, A m ≤ H := fun m => sup_le hZH ((closure_le _).2 (by
    rintro _ ⟨i, -, rfl⟩; exact htH i))
  have hmono : ∀ m m', m ≤ m' → A m ≤ A m' := fun m m' h =>
    sup_le_sup le_rfl (closure_mono (by rintro _ ⟨i, hi, rfl⟩; exact ⟨i, by omega, rfl⟩))
  have hstep : ∀ k : Fin 4, p * Nat.card (A k) ≤ Nat.card (A (k + 1)) := by
    intro k
    refine card_mul_le_of_lt' hP (lt_of_le_of_ne (hmono _ _ (by omega)) fun h => ?_)
    have hc : A k ≤ centralizer {b k} := by
      refine sup_le (fun z hz => ?_) ((closure_le _).2 ?_)
      · rw [mem_centralizer_singleton_iff]; exact hZb k z hz
      · rintro _ ⟨i, hi, rfl⟩
        rw [SetLike.mem_coe, mem_centralizer_singleton_iff]
        exact hlow i k (by rw [Fin.lt_def]; exact hi)
    have hk : t k ∈ A (k + 1) := mem_sup_right (subset_closure ⟨k, by omega, rfl⟩)
    rw [← h] at hk
    exact hdiag k (mem_centralizer_singleton_iff.1 (hc hk))
  have h0 : A 0 = Z := by
    simp only [hA, not_lt_zero, false_and, exists_false, Set.ofPred_false,
      Subgroup.closure_empty, sup_bot_eq]
  have s0 : p * Nat.card (A 0) ≤ Nat.card (A 1) := hstep 0
  have s1 : p * Nat.card (A 1) ≤ Nat.card (A 2) := hstep 1
  have s2 : p * Nat.card (A 2) ≤ Nat.card (A 3) := hstep 2
  have s3 : p * Nat.card (A 3) ≤ Nat.card (A 4) := hstep 3
  rw [h0] at s0
  have := hAH 4
  have h4 := card_le_of_le this
  calc p ^ 4 * Nat.card Z = p * (p * (p * (p * Nat.card Z))) := by ring
    _ ≤ Nat.card H := by
      have := Nat.mul_le_mul_left p (Nat.mul_le_mul_left p (Nat.mul_le_mul_left p s0))
      have := Nat.mul_le_mul_left p (Nat.mul_le_mul_left p s1)
      have := Nat.mul_le_mul_left p s2
      nlinarith

/-- left-normed commutators of elements of the `B_i` are `1` or lie in some `B_J`, `|J| = n+1` -/
lemma leftComm_mem {Q : Subgroup P} {B : ZMod 7 → Subgroup P} (hBQ : ∀ i, B i ≤ Q)
    (hn : ∀ i, NormBy Q (B i)) (hab : ∀ i, ∀ x ∈ B i, ∀ y ∈ B i, x * y = y * x) (n : ℕ) :
    ∀ y ∈ leftComm (⋃ i, (B i : Set P)) n,
      y = 1 ∨ ∃ J : Finset (ZMod 7), J.card = n + 1 ∧ ∀ i ∈ J, y ∈ B i := by
  classical
  induction n with
  | zero =>
    intro y hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hy
    exact Or.inr ⟨{i}, rfl, by simpa using hi⟩
  | succ n ih =>
    rintro _ ⟨y, hy, x, hx, rfl⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
    rcases ih y hy with rfl | ⟨J, hJ, hyJ⟩
    · left; simp
    · obtain ⟨j0, hj0⟩ := Finset.card_pos.1 (by omega : 0 < J.card)
      have hyQ : y ∈ Q := hBQ j0 (hyJ j0 hj0)
      by_cases hiJ : i ∈ J
      · left; rw [commutatorElement_eq_one_iff_mul_comm]; exact hab i y (hyJ i hiJ) x hi
      · right
        refine ⟨insert i J, by rw [Finset.card_insert_of_notMem hiJ, hJ], ?_⟩
        intro m hm
        rcases Finset.mem_insert.1 hm with rfl | hm
        · exact comm_mem_right hi (fun z hz => hn _ y hyQ z hz)
        · exact comm_mem_left (hyJ m hm) (fun z hz => hn m x (hBQ i hi) z hz)

lemma lcs_le_Q (Q : Subgroup P) (k : ℕ) : Q.lowerCentralSeries k ≤ Q :=
  lowerCentralSeries_antitone Q (Nat.zero_le k)

/-- **Proposition n7class5**: for a minimal configuration (n = 7) with `Z(Q) ≤ B`, `Q` has class
`≤ 4`. -/
theorem class5_7 [Finite P] (hP : IsPGroup 7 P) {e : Bool} (c : Config P e 7) (hm : c.IsMinimal)
    (hno : ∀ K : Subgroup P, K.Normal → Adm e K → Nat.card K ≠ 7 ^ 7) (hZB : c.ZQ ≤ c.B) :
    c.Q.lowerCentralSeries 4 = ⊥ := by
  classical
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  haveI := c.Q_normal
  obtain ⟨h5, -, -, hcl5, -⟩ := Config.top_layers7 hP c hno
  obtain ⟨-, hZL⟩ := Config.ZQ_eq_L7 hP c hno hZB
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
  have h3Zc : Nat.card (c.Q.lowerCentralSeries 2 ⊔ c.ZQ : Subgroup P) ≤ 7 ^ 6 :=
    card_le_of_no hP (k := 6) hno
      (Config.adm_le_Q hP c hno (sup_le (lcs_le_Q _ 2) hZQ) h3Zab)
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
  have hZ7 : Nat.card c.ZQ = 7 := by
    obtain ⟨z, hz⟩ := (hP.to_subgroup c.ZQ).exists_card_eq
    have hz1 : z ≠ 0 := by
      rintro rfl
      apply hne
      rw [pow_zero, card_eq_one] at hz
      exact eq_bot_iff.2 (hz ▸ h4Z)
    have : 7 ^ 4 * 7 ^ z * 7 ≤ 7 ^ 6 := by
      rw [← hz]; nlinarith
    have hz' : z ≤ 1 := by
      by_contra h
      have : 7 ^ 4 * 7 ^ 2 * 7 ≤ 7 ^ 4 * 7 ^ z * 7 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega)))
      omega
    rw [hz, show z = 1 by omega, pow_one]
  -- Corollary `cyclic` for `γ₄Z`
  haveI : IsCyclic c.ZQ := isCyclic_of_prime_card hZ7
  have hle : ⁅c.Q.lowerCentralSeries 3 ⊔ c.ZQ, c.Q⁆ ≤ c.ZQ := hcomm4 ▸ h4Z
  haveI : IsCyclic ↥(⁅c.Q.lowerCentralSeries 3 ⊔ c.ZQ, c.Q⁆ : Subgroup P) :=
    isCyclic_of_injective (inclusion hle) (inclusion_injective hle)
  have h4ab : IsAbelianSubgroup (c.Q.lowerCentralSeries 3 ⊔ c.ZQ) := fun x hx y hy =>
    h3Zab x (sup_le_sup_right (lowerCentralSeries_antitone _ (by norm_num)) _ hx) y
      (sup_le_sup_right (lowerCentralSeries_antitone _ (by norm_num)) _ hy)
  have hcen := Config.cyclic7 hP c hm hno h4ab (sup_le (lcs_le_Q _ 3) hZQ)
    (fun x hx q hq => hZ x (hle hx) q hq)
  apply hne
  rw [lowerCentralSeries_succ, eq_bot_iff, commutator_le]
  intro a ha q hq
  rw [mem_bot, commutatorElement_eq_one_iff_mul_comm]
  exact hcen a (mem_sup_left ha) q hq

end K7.Grp
