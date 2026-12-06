import Mathlib
/-!
# Small finite lemmas of the paper, by `decide`

* Lemma `gamma` (label lemma, Section 3).
* The determinant claim behind Lemma `conic` (Section 3): the points `(1, i, i(i-1)/2)` of `F_7^3`,
  `i ∈ F_7`, are pairwise in general position (any three are linearly independent).
* Lemma `fixedpoints` (Section 9) is Mathlib's `IsPGroup.card_modEq_card_fixedPoints`.
-/

namespace Kourovka

/-- **Label lemma** (Lemma `gamma`), for `Δ = {a, b}` (`a = b` allowed; `Δ = ∅` is trivial):
if `a, b ≠ 0` and `Δ ∩ (-Δ) = ∅` (i.e. `b ≠ -a`), then some `γ ≠ 0` has `Δ ⊆ {γ, 2γ, 3γ}`, and the
labels `r_k = kγ` (`k = 0..3`) satisfy `r_i - r_k ∉ Δ ∪ {0}` for `i < k`. -/
theorem label_lemma : ∀ a b : ZMod 7, a ≠ 0 → b ≠ 0 → b ≠ -a →
    ∃ γ : ZMod 7, γ ≠ 0 ∧ (a = γ ∨ a = 2 * γ ∨ a = 3 * γ) ∧ (b = γ ∨ b = 2 * γ ∨ b = 3 * γ) ∧
      ∀ i k : Fin 4, i < k → ∀ x : ZMod 7, x = ((i : ℕ) : ZMod 7) * γ - ((k : ℕ) : ZMod 7) * γ →
        x ≠ 0 ∧ x ≠ a ∧ x ≠ b := by
  decide

/-- determinant behind the conic lemma: for pairwise distinct `a, b, c ∈ F_7`, the vectors
`(1, t, t(t-1)/2)` are linearly independent (here `1/2 = 4` in `F_7`). -/
theorem conic_det : ∀ a b c : ZMod 7, a ≠ b → b ≠ c → a ≠ c →
    Matrix.det !![1, a, 4 * a * (a - 1); 1, b, 4 * b * (b - 1); 1, c, 4 * c * (c - 1)] ≠ 0 := by
  intro a b c; rw [Matrix.det_fin_three]; simp only [Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val',
    Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
  revert a b c; decide

/-- Lemma `fixedpoints` (Section 9): Mathlib. -/
theorem fixedpoints {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] (hG : IsPGroup p G) (X : Type*)
    [MulAction G X] [Finite X] : Nat.card X ≡ Nat.card (MulAction.fixedPoints G X) [MOD p] :=
  hG.card_modEq_card_fixedPoints X

end Kourovka
