import Mathlib
/-!
# (F2): generation of `γ_c` modulo `γ_{c+1}`, and `[γ_i, γ_j] ≤ γ_{i+j}`

Commutators are Mathlib's `⁅a, b⁆ = a b a⁻¹ b⁻¹` (the paper uses `a⁻¹b⁻¹ab`; generation
statements are insensitive to the convention).

Via the three-subgroup lemma modulo a normal subgroup (Mathlib has the `⊥` version,
`commutator_commutator_eq_bot_of_rotate`). Mathlib indexes the lower central series from `0`
(`Q.lowerCentralSeries 0 = Q`), so the paper's `γ_i(Q)` is `Q.lowerCentralSeries (i-1)` and the
statement reads `⁅γ'_a, γ'_b⁆ ≤ γ'_{a+b+1}`. `Q` is a normal subgroup of the ambient group (the
paper's `Q ⊴ P`), so all terms are normal in `P`.
-/
open Subgroup
open scoped commutatorElement

namespace K7.Grp

variable {G : Type*} [Group G]

/-- three-subgroup lemma modulo a normal subgroup -/
theorem three_subgroup {H₁ H₂ H₃ N : Subgroup G} [N.Normal]
    (h1 : ⁅⁅H₂, H₃⁆, H₁⁆ ≤ N) (h2 : ⁅⁅H₃, H₁⁆, H₂⁆ ≤ N) : ⁅⁅H₁, H₂⁆, H₃⁆ ≤ N := by
  have key : ∀ A B C : Subgroup G, ⁅⁅A, B⁆, C⁆ ≤ N ↔
      ⁅⁅A.map (QuotientGroup.mk' N), B.map (QuotientGroup.mk' N)⁆,
        C.map (QuotientGroup.mk' N)⁆ = ⊥ := by
    intro A B C
    rw [← map_commutator, ← map_commutator, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  rw [key] at h1 h2 ⊢
  exact commutator_commutator_eq_bot_of_rotate h1 h2

/-- `[γ_i(Q), γ_j(Q)] ≤ γ_{i+j}(Q)` (Mathlib indexing) -/
theorem commutator_lcs_le (Q : Subgroup G) [Q.Normal] (a b : ℕ) :
    ⁅Q.lowerCentralSeries a, Q.lowerCentralSeries b⁆ ≤ Q.lowerCentralSeries (a + b + 1) := by
  induction b generalizing a with
  | zero => exact le_rfl
  | succ b ih =>
    rw [lowerCentralSeries_succ, commutator_comm, show a + (b + 1) + 1 = a + b + 1 + 1 by omega]
    apply three_subgroup
    · rw [commutator_comm Q, ← lowerCentralSeries_succ]
      have := ih (a + 1)
      rwa [show a + 1 + b + 1 = a + b + 1 + 1 by omega] at this
    · rw [lowerCentralSeries_succ]
      exact commutator_mono_left (ih a)

/-- one generation step: `⁅closure S ⊔ C, closure T⁆` is generated modulo `N` by the `⁅s, t⁆`,
provided `⁅C, closure T⁆ ≤ N` and `⁅A, B⁆` is central modulo `N` in `⟨A, B⟩`. -/
theorem commutator_closure_le {S T : Set G} {C N : Subgroup G} [hN : N.Normal]
    (hC : ⁅C, closure T⁆ ≤ N)
    (hA : ⁅⁅closure S ⊔ C, closure T⁆, closure S ⊔ C⁆ ≤ N)
    (hB : ⁅⁅closure S ⊔ C, closure T⁆, closure T⁆ ≤ N) :
    ⁅closure S ⊔ C, closure T⁆ ≤ closure {g | ∃ s ∈ S, ∃ t ∈ T, ⁅s, t⁆ = g} ⊔ N := by
  set A := closure S ⊔ C
  set B := closure T
  set L := closure {g | ∃ s ∈ S, ∃ t ∈ T, ⁅s, t⁆ = g} ⊔ N
  have hNL : N ≤ L := le_sup_right
  -- conjugating an element of `⁅A,B⁆ ∩ L` by `A` or `B` stays in `L`
  have hconj : ∀ y ∈ ⁅A, B⁆, ∀ g, (g ∈ A ∨ g ∈ B) → y ∈ L → g * y * g⁻¹ ∈ L := by
    intro y hy g hg hyL
    have : g * y * g⁻¹ = y * ⁅y⁻¹, g⁆ := by rw [commutatorElement_def]; group
    rw [this]
    refine mul_mem hyL (hNL ?_)
    rcases hg with hg | hg
    · exact hA (commutator_mem_commutator (inv_mem hy) hg)
    · exact hB (commutator_mem_commutator (inv_mem hy) hg)
  -- generators of `A` against all of `B`
  have hs : ∀ s ∈ S, ∀ b ∈ B, ⁅s, b⁆ ∈ L := by
    intro s hsS b hb
    have hsA : s ∈ A := mem_sup_left (subset_closure hsS)
    induction hb using closure_induction with
    | mem t ht => exact mem_sup_left (subset_closure ⟨s, hsS, t, ht, rfl⟩)
    | one => rw [commutatorElement_one_right]; exact one_mem _
    | mul b1 b2 hb1 hb2 ih1 ih2 =>
      have : ⁅s, b1 * b2⁆ = ⁅s, b1⁆ * (b1 * ⁅s, b2⁆ * b1⁻¹) := by
        simp only [commutatorElement_def]; group
      rw [this]
      exact mul_mem ih1 (hconj _ (commutator_mem_commutator hsA hb2) _ (Or.inr hb1) ih2)
    | inv b hb ih =>
      have : ⁅s, b⁻¹⁆ = b⁻¹ * ⁅s, b⁆⁻¹ * b⁻¹⁻¹ := by
        simp only [commutatorElement_def]; group
      rw [this]
      exact hconj _ (inv_mem (commutator_mem_commutator hsA hb)) _ (Or.inr (inv_mem hb))
        (inv_mem ih)
  have hAeq : A = closure (S ∪ (C : Set G)) := by rw [Subgroup.closure_union, closure_eq]
  rw [commutator_le]
  intro a ha b hb
  have ha' : a ∈ closure (S ∪ (C : Set G)) := hAeq ▸ ha
  induction ha' using closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact hs x hx b hb
    · exact hNL (hC (commutator_mem_commutator hx hb))
  | one => rw [commutatorElement_one_left]; exact one_mem _
  | mul a1 a2 h1 h2 ih1 ih2 =>
    have h1A : a1 ∈ A := hAeq ▸ h1
    have h2A : a2 ∈ A := hAeq ▸ h2
    have : ⁅a1 * a2, b⁆ = (a1 * ⁅a2, b⁆ * a1⁻¹) * ⁅a1, b⁆ := by
      simp only [commutatorElement_def]; group
    rw [this]
    exact mul_mem (hconj _ (commutator_mem_commutator h2A hb) _ (Or.inl h1A) (ih2 h2A)) (ih1 h1A)
  | inv a h ih =>
    have hA' : a ∈ A := hAeq ▸ h
    have : ⁅a⁻¹, b⁆ = a⁻¹ * ⁅a, b⁆⁻¹ * a⁻¹⁻¹ := by
      simp only [commutatorElement_def]; group
    rw [this]
    exact hconj _ (inv_mem (commutator_mem_commutator hA' hb)) _ (Or.inl (inv_mem hA'))
      (inv_mem (ih hA'))

/-- left-normed commutators `⁅⁅x₀, x₁⁆, …, x_n⁆` of elements of `X` -/
def leftComm (X : Set G) : ℕ → Set G
  | 0 => X
  | n + 1 => {g | ∃ y ∈ leftComm X n, ∃ x ∈ X, ⁅y, x⁆ = g}

lemma leftComm_le (X : Set G) (n : ℕ) :
    leftComm X n ⊆ (closure X).lowerCentralSeries n := by
  induction n with
  | zero => exact subset_closure
  | succ n ih =>
    rintro _ ⟨y, hy, x, hx, rfl⟩
    exact commutator_mem_commutator (ih hy) (subset_closure hx)

/-- **(F2)**: if `Q = ⟨X⟩` is normal, `γ_{n+1}(Q)` is generated modulo `γ_{n+2}(Q)` by the
left-normed commutators of length `n+1` in `X` (Mathlib indexing: `Q.lowerCentralSeries n`). -/
theorem lcs_le_closure_leftComm (X : Set G) [(closure X).Normal] (n : ℕ) :
    (closure X).lowerCentralSeries n ≤
      closure (leftComm X n) ⊔ (closure X).lowerCentralSeries (n + 1) := by
  set Q := closure X
  induction n with
  | zero => exact le_sup_left
  | succ n ih =>
    have hA : closure (leftComm X n) ⊔ Q.lowerCentralSeries (n + 1) = Q.lowerCentralSeries n :=
      le_antisymm (sup_le ((closure_le _).2 (leftComm_le X n))
        (lowerCentralSeries_antitone Q (Nat.le_succ n))) ih
    rw [lowerCentralSeries_succ, ← hA]
    have := commutator_closure_le (S := leftComm X n) (T := X) (C := Q.lowerCentralSeries (n + 1))
      (N := Q.lowerCentralSeries (n + 2)) (le_of_eq rfl)
      (by
        rw [hA, ← lowerCentralSeries_succ, commutator_comm]
        exact (commutator_lcs_le Q n (n + 1)).trans (lowerCentralSeries_antitone Q (by omega)))
      (by rw [hA]; exact le_rfl)
    exact this
