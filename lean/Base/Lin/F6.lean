import Mathlib
/-!
# (F6): decomposable bivectors in dimension 4 (matrix form)

A bivector `z ∈ Λ²F^4` is recorded by its skew-symmetric coefficient matrix `Z`
(`z = Σ_{k<l} Z k l · e_k ∧ e_l`); `z ∧ z = 2·pf(Z)·e₀∧e₁∧e₂∧e₃`. (F6) says: if `Z ≠ 0` and
`pf Z = 0`, then `Z = x yᵀ − y xᵀ` (i.e. `z = x ∧ y`), and the plane `⟨x, y⟩` is the range of `Z`,
hence determined by `z`: if `g Z gᵀ = Z` then `g ⟨x,y⟩ = ⟨x,y⟩`. Moreover a bilinear `β` that
kills `z` (`Σ_{k<l} Z k l β(e_k,e_l) = 0`) and is alternating kills `(x, y)`.
Stated over any field `K` (used for `K = ZMod 7`).
-/
namespace K7.Lin

variable {K : Type*} [Field K]

/-- the Pfaffian of a `4×4` matrix (meaningful for skew `Z`) -/
def pf (Z : Fin 4 → Fin 4 → K) : K := Z 0 1 * Z 2 3 - Z 0 2 * Z 1 3 + Z 0 3 * Z 1 2

/-- skew-symmetric with zero diagonal -/
def IsSkew (Z : Fin 4 → Fin 4 → K) : Prop := ∀ i j, Z i j = - Z j i

lemma skew_diag {Z : Fin 4 → Fin 4 → K} (h : IsSkew Z) [NeZero (2 : K)] (i : Fin 4) :
    Z i i = 0 := by
  have := h i i
  have h2 : (2 : K) * Z i i = 0 := by linear_combination this
  rcases mul_eq_zero.1 h2 with h2 | h2
  · exact absurd h2 (NeZero.ne 2)
  · exact h2

/-- the Plücker relation: for skew `Z` with `pf Z = 0`,
`Z k l · Z i j = Z k i · Z l j − Z k j · Z l i` -/
lemma plucker {Z : Fin 4 → Fin 4 → K} [NeZero (2 : K)] (hs : IsSkew Z) (hpf : pf Z = 0)
    (i j k l : Fin 4) : Z k l * Z i j = Z k i * Z l j - Z k j * Z l i := by
  have hd := skew_diag hs
  have e10 := hs 1 0; have e20 := hs 2 0; have e30 := hs 3 0
  have e21 := hs 2 1; have e31 := hs 3 1; have e32 := hs 3 2
  have d0 := hd 0; have d1 := hd 1; have d2 := hd 2; have d3 := hd 3
  unfold pf at hpf
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, e10, e20, e30, e21, e31, e32,
      d0, d1, d2, d3] at hpf ⊢ <;>
    (first | ring1 | linear_combination hpf | linear_combination -hpf)

/-- **(F6)** decomposition: if `Z i j ≠ 0`, then with `x = Z(·, i)` and `y = Z(·, j) / Z i j`,
`Z k l = x k * y l - y k * x l`. -/
theorem decomp {Z : Fin 4 → Fin 4 → K} [NeZero (2 : K)] (hs : IsSkew Z) (hpf : pf Z = 0)
    {i j : Fin 4} (hij : Z i j ≠ 0) (k l : Fin 4) :
    Z k l = Z k i * (Z l j / Z i j) - (Z k j / Z i j) * Z l i := by
  have := plucker hs hpf i j k l
  field_simp
  linear_combination this

/-- the two vectors of the decomposition -/
def dx (Z : Fin 4 → Fin 4 → K) (i : Fin 4) : Fin 4 → K := fun k => Z k i
def dy (Z : Fin 4 → Fin 4 → K) (i j : Fin 4) : Fin 4 → K := fun l => Z l j / Z i j

lemma decomp' {Z : Fin 4 → Fin 4 → K} [NeZero (2 : K)] (hs : IsSkew Z) (hpf : pf Z = 0)
    {i j : Fin 4} (hij : Z i j ≠ 0) (k l : Fin 4) :
    Z k l = dx Z i k * dy Z i j l - dy Z i j k * dx Z i l := by
  rw [decomp hs hpf hij k l]; simp only [dx, dy]

lemma dxy_li {Z : Fin 4 → Fin 4 → K} [NeZero (2 : K)] (hs : IsSkew Z)
    {i j : Fin 4} (hij : Z i j ≠ 0) : LinearIndependent K ![dx Z i, dy Z i j] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have hi := congrFun hab i
  have hj := congrFun hab j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dx, dy, Pi.zero_apply, skew_diag hs] at hi hj
  rw [div_self hij] at hi
  have hb : b = 0 := by simpa using hi
  subst hb
  rw [zero_mul, add_zero, hs j i] at hj
  have : Z i j ≠ 0 := hij
  refine ⟨?_, rfl⟩
  rcases mul_eq_zero.1 hj with h | h
  · exact h
  · exact absurd (neg_eq_zero.1 h) this

/-- the plane of a decomposable bivector is the range of `Z`, so it is invariant under every `g`
fixing `z` (`g Z gᵀ = Z`, with `h = g^{-T}`): `g (Z v) = Z (h v)`. -/
lemma fix_range (Z g h : Matrix (Fin 4) (Fin 4) K) (hg : g * Z * g.transpose = Z)
    (hh : g.transpose * h = 1) (v : Fin 4 → K) :
    g.mulVec (Z.mulVec v) = Z.mulVec (h.mulVec v) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  congr 1
  calc g * Z = g * Z * (g.transpose * h) := by rw [hh, Matrix.mul_one]
    _ = (g * Z * g.transpose) * h := by simp only [Matrix.mul_assoc]
    _ = Z * h := by rw [hg]

lemma range_eq_span {Z : Fin 4 → Fin 4 → K} [NeZero (2 : K)] (hs : IsSkew Z) (hpf : pf Z = 0)
    {i j : Fin 4} (hij : Z i j ≠ 0) :
    LinearMap.range (Matrix.of Z).mulVecLin = Submodule.span K {dx Z i, dy Z i j} := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    have : (Matrix.of Z).mulVecLin v =
        (∑ l, dy Z i j l * v l) • dx Z i - (∑ l, dx Z i l * v l) • dy Z i j := by
      funext k
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [decomp' hs hpf hij k l]; ring
    rw [this]
    exact sub_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rw [Submodule.span_le]
    rintro _ (rfl | rfl)
    · refine ⟨Pi.single i 1, ?_⟩
      funext k
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, dx]
      rw [Finset.sum_eq_single i (fun b _ hb => by simp [Pi.single_apply, hb]) (by simp)]
      simp
    · refine ⟨Pi.single j (Z i j)⁻¹, ?_⟩
      funext k
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, dy]
      rw [Finset.sum_eq_single j (fun b _ hb => by simp [Pi.single_apply, hb]) (by simp)]
      simp [div_eq_mul_inv]

/-- isotropy: if an alternating `B` (`B k l = β(e_k, e_l)`) kills `z`, it kills `(x, y)`. -/
lemma kills_pair {W : Type*} [AddCommGroup W] [Module K W] [NeZero (2 : K)]
    {Z : Fin 4 → Fin 4 → K} (hs : IsSkew Z) (hpf : pf Z = 0) {i j : Fin 4} (hij : Z i j ≠ 0)
    (B : Fin 4 → Fin 4 → W) (hB : ∀ k l, B k l = - B l k)
    (hz : ∑ k, ∑ l, Z k l • B k l = 0) :
    ∑ k, ∑ l, (dx Z i k * dy Z i j l) • B k l = 0 := by
  set S := ∑ k, ∑ l, (dx Z i k * dy Z i j l) • B k l
  have h2 : ∑ k, ∑ l, Z k l • B k l = (2 : K) • S := by
    have hsw : ∑ k, ∑ l, (dy Z i j k * dx Z i l) • B k l = - S := by
      rw [Finset.sum_comm]
      simp only [S, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      rw [hB l k, smul_neg, mul_comm]
    simp only [decomp' hs hpf hij, sub_smul, Finset.sum_sub_distrib, hsw, two_smul, sub_neg_eq_add,
      S]
  rw [h2] at hz
  rcases smul_eq_zero.1 hz with h | h
  · exact absurd h (NeZero.ne 2)
  · exact h

end K7.Lin
