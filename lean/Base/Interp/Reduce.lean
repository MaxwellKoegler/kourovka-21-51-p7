import Base.Interp.Minors
/-!
# Interpolation lemma, part 2: reduction to independent leading coefficients

For a polynomial matrix `R` (rows `R i : Fin d → F[X]`) with a nonzero maximal minor, there is
`w` whose rows span the same `F[X]`-module, all of whose maximal minors are `c • (minors of R)`
for a constant `c ≠ 0`, and whose row-leading-coefficient vectors are linearly independent.
-/
open Polynomial Matrix Finset

namespace K7.Interp

variable {K : Type*} [Field K]

/-- degree of a row -/
noncomputable def rdeg {r d : ℕ} (w : Fin r → Fin d → K[X]) (i : Fin r) : ℕ :=
  univ.sup fun j => (w i j).natDegree

/-- leading coefficient vector of a row -/
noncomputable def lcr {r d : ℕ} (w : Fin r → Fin d → K[X]) (i : Fin r) : Fin d → K :=
  fun j => (w i j).coeff (rdeg w i)

lemma le_rdeg {r d : ℕ} (w : Fin r → Fin d → K[X]) (i : Fin r) (j : Fin d) :
    (w i j).natDegree ≤ rdeg w i :=
  le_sup (f := fun j => (w i j).natDegree) (mem_univ j)

lemma det_updateRow_sum {Rg : Type*} [CommRing Rg] {r : ℕ} (M : Matrix (Fin r) (Fin r) Rg)
    (i0 : Fin r) (g : Fin r → Rg) :
    (M.updateRow i0 (∑ i, g i • M i)).det = g i0 * M.det := by
  classical
  have key : ∀ s : Finset (Fin r), (M.updateRow i0 (∑ i ∈ s, g i • M i)).det =
      (if i0 ∈ s then g i0 else 0) * M.det := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [sum_empty, Finset.notMem_empty, if_false, zero_mul]
      exact det_eq_zero_of_row_eq_zero i0 fun j => by simp
    | insert a s ha ih =>
      rw [sum_insert ha, det_updateRow_add, det_updateRow_smul, ih]
      by_cases hai : a = i0
      · subst hai; rw [updateRow_eq_self]; simp [ha]
      · have : (M.updateRow i0 (M a)).det = 0 :=
          det_zero_of_row_eq (i := a) (j := i0) hai (by simp [updateRow_apply, hai])
        rw [this]; simp [mem_insert, Ne.symm hai]
  simpa using key univ

lemma submatrix_updateRow {Rg : Type*} {r d : ℕ} (w : Matrix (Fin r) (Fin d) Rg) (i0 : Fin r)
    (v : Fin d → Rg) (J : Fin r → Fin d) :
    (w.updateRow i0 v).submatrix id J = (w.submatrix id J).updateRow i0 (fun k => v (J k)) := by
  ext i k; by_cases h : i = i0 <;> simp [updateRow_apply, h]

/-- the reduction invariant -/
structure RedInv {r d : ℕ} (R w : Fin r → Fin d → K[X]) : Prop where
  minors : ∃ c : K, c ≠ 0 ∧ ∀ J : Fin r → Fin d,
    (Matrix.submatrix (Matrix.of w) id J).det = C c * (Matrix.submatrix (Matrix.of R) id J).det
  spanR : ∀ i, R i ∈ Submodule.span K[X] (Set.range w)
  spanW : ∀ i, w i ∈ Submodule.span K[X] (Set.range R)

theorem exists_reduced {r d : ℕ} (R : Fin r → Fin d → K[X]) (J0 : Fin r → Fin d)
    (hJ0 : (Matrix.submatrix (Matrix.of R) id J0).det ≠ 0) :
    ∃ w, RedInv R w ∧ LinearIndependent K (lcr w) := by
  classical
  -- strong induction on the total degree
  suffices H : ∀ n, ∀ w, RedInv R w → ∑ i, rdeg w i = n → ∃ w', RedInv R w' ∧
      LinearIndependent K (lcr w') by
    exact H _ R ⟨⟨1, one_ne_zero, fun J => by simp⟩, fun i => Submodule.subset_span ⟨i, rfl⟩,
      fun i => Submodule.subset_span ⟨i, rfl⟩⟩ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hw hn
  by_cases hli : LinearIndependent K (lcr w)
  · exact ⟨w, hw, hli⟩
  obtain ⟨a, hsum, i1, hi1⟩ := Fintype.not_linearIndependent_iff.1 hli
  obtain ⟨c, hc, hmin⟩ := hw.minors
  -- the row of maximal degree among the support of `a`
  set S := univ.filter fun i => a i ≠ 0
  have hS : S.Nonempty := ⟨i1, by simp [S, hi1]⟩
  obtain ⟨i0, hi0S, hi0max⟩ := S.exists_max_image (rdeg w) hS
  have ha0 : a i0 ≠ 0 := by simpa [S] using hi0S
  set e := rdeg w i0
  set g : Fin r → K[X] := fun i => if a i = 0 then 0 else C (a i) * X ^ (e - rdeg w i)
  set v : Fin d → K[X] := ∑ i, g i • w i
  have hg0 : g i0 = C (a i0) := by
    simp only [g, if_neg ha0]; rw [show e - rdeg w i0 = 0 from Nat.sub_self _, pow_zero, mul_one]
  set w' := Function.update w i0 v
  have hw'min : ∀ J, (Matrix.submatrix (Matrix.of w') id J).det =
      C (a i0 * c) * (Matrix.submatrix (Matrix.of R) id J).det := by
    intro J
    have : Matrix.of w' = (Matrix.of w).updateRow i0 v := by
      ext i j; by_cases h : i = i0 <;> simp [w', updateRow_apply, h, Function.update_apply]
    rw [this, submatrix_updateRow]
    have hv : (fun k => v (J k)) = ∑ i, g i • (Matrix.submatrix (Matrix.of w) id J) i := by
      funext k; simp [v, Finset.sum_apply]
    rw [hv, det_updateRow_sum, hmin, hg0, C_mul]; ring
  -- coefficientwise degree bounds for `v`
  have hdeg : ∀ j, (v j).natDegree ≤ e := by
    intro j
    simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    by_cases hai : a i = 0
    · simp [g, hai]
    · have hie : rdeg w i ≤ e := hi0max i (by simp [S, hai])
      simp only [g, hai, if_false]
      calc (C (a i) * X ^ (e - rdeg w i) * w i j).natDegree
          ≤ (C (a i) * X ^ (e - rdeg w i)).natDegree + (w i j).natDegree := natDegree_mul_le
        _ ≤ (e - rdeg w i) + rdeg w i := add_le_add (natDegree_C_mul_X_pow_le _ _) (le_rdeg w i j)
        _ = e := by omega
  have hcoef : ∀ j, (v j).coeff e = 0 := by
    intro j
    have : (v j).coeff e = ∑ i, a i * lcr w i j := by
      simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, finsetSum_coeff]
      refine sum_congr rfl fun i _ => ?_
      by_cases hai : a i = 0
      · simp [g, hai]
      · have hie : rdeg w i ≤ e := hi0max i (by simp [S, hai])
        simp only [g, hai, if_false, lcr]
        rw [mul_assoc, coeff_C_mul]
        congr 1
        rw [coeff_X_pow_mul', if_pos (by omega)]
        congr 1; omega
    rw [this]
    have := congrFun hsum j
    simpa [Finset.sum_apply] using this
  -- `e ≥ 1`, else `v = 0` and the minor at `J0` would vanish
  have he : 1 ≤ e := by
    by_contra he0
    have hv0 : v = 0 := by
      funext j
      have h1 := hdeg j
      have : v j = C ((v j).coeff 0) := eq_C_of_natDegree_le_zero (by omega)
      rw [this, show (0 : ℕ) = e by omega, hcoef j]; simp
    have := hw'min J0
    have hz : (Matrix.submatrix (Matrix.of w') id J0).det = 0 := by
      apply det_eq_zero_of_row_eq_zero i0
      intro k; simp [w', hv0]
    rw [hz] at this
    exact hJ0 (by
      have h2 : C (a i0 * c) ≠ 0 := by rw [Ne, C_eq_zero]; exact mul_ne_zero ha0 hc
      exact (mul_eq_zero.1 this.symm).resolve_left h2)
  have hdeg' : rdeg w' i0 < e := by
    have : rdeg w' i0 ≤ e - 1 := by
      unfold rdeg
      refine Finset.sup_le fun j _ => ?_
      simp only [w', Function.update_self]
      have h1 := hdeg j
      have h2 := hcoef j
      by_contra hlt
      have : (v j).natDegree = e := by omega
      rw [← this, coeff_natDegree, leadingCoeff_eq_zero] at h2
      rw [h2, natDegree_zero] at this; omega
    omega
  -- new invariant
  have hw' : RedInv R w' := by
    refine ⟨⟨a i0 * c, mul_ne_zero ha0 hc, hw'min⟩, ?_, ?_⟩
    · -- old rows lie in the new span
      have hold : ∀ i, w i ∈ Submodule.span K[X] (Set.range w') := by
        intro i
        by_cases hi : i = i0
        · subst hi
          have hvdec : v = g i • w i + ∑ k ∈ univ.erase i, g k • w' k := by
            simp only [v]
            rw [← Finset.add_sum_erase _ _ (mem_univ i)]
            congr 1
            refine sum_congr rfl fun k hk => ?_
            simp [w', Function.update_apply, (mem_erase.1 hk).1]
          have : w i = C (a i)⁻¹ • (v - ∑ k ∈ univ.erase i, g k • w' k) := by
            rw [hvdec, hg0, add_sub_cancel_right, smul_smul, ← C_mul, inv_mul_cancel₀ ha0, C_1,
              one_smul]
          rw [this]
          refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
          · exact Submodule.subset_span ⟨i, by simp [w']⟩
          · exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
              (Submodule.subset_span ⟨k, rfl⟩)
        · have : w i = w' i := by simp [w', hi]
          rw [this]; exact Submodule.subset_span ⟨i, rfl⟩
      intro i
      exact Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact hold k) (hw.spanR i)
    · intro i
      by_cases hi : i = i0
      · subst hi
        simp only [w', Function.update_self]
        exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hw.spanW k)
      · simp only [w', Function.update_of_ne hi]; exact hw.spanW i
  have hlt : ∑ i, rdeg w' i < n := by
    rw [← hn, ← Finset.add_sum_erase _ _ (mem_univ i0), ← Finset.add_sum_erase _ _ (mem_univ i0)]
    have : ∑ i ∈ univ.erase i0, rdeg w' i = ∑ i ∈ univ.erase i0, rdeg w i := by
      refine sum_congr rfl fun i hi => ?_
      simp only [rdeg, w', Function.update_of_ne (mem_erase.1 hi).1]
    rw [this]; omega
  exact ih _ hlt w' hw' rfl

end K7.Interp
