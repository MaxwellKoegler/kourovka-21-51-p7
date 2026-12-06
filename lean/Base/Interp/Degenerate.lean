import Base.Interp.Reduce
/-!
# Interpolation lemma, part 3: the degeneration step (matrix form)

`B` (rows of an `r`-subspace `U ⊆ F^d`) is echelon with pivots `p`; `A ∈ M_d(F[X])` is
unitriangular with `A(0) = 1`; `R = A·B` (rows `R i = A (B i)`), and the rows of `R` are
pairwise isotropic for the polynomial extension of a bilinear map with structure constants `b`.
Then either every specialisation `R(t₀)` stays in `U`, or there is an isotropic `r`-subspace
(rows `L`) all of whose minors at selections `J` with `bm p ≤ bm J` vanish.
This replaces the Plücker-coordinate argument of the paper (Step 4 of Lemma `interp`).
-/
open Polynomial Matrix Finset

namespace K7.Interp

variable {K : Type*} [Field K]

lemma bm_inj {r d : ℕ} {J p : Fin r → Fin d} (hJ : StrictMono J) (hp : StrictMono p)
    (h : bm J = bm p) : J = p := by
  have himg : ∀ f : Fin r → Fin d, StrictMono f →
      bm f = ∑ x ∈ univ.image (fun i => (f i : ℕ)), 2 ^ x := by
    intro f hf
    rw [sum_image fun a _ b _ hab => hf.injective (Fin.ext hab)]; rfl
  rw [himg J hJ, himg p hp] at h
  have h2 := Finset.geomSum_injective (le_refl 2) h
  have hJ' : StrictMono fun i => (J i : ℕ) := fun a b hab => hJ hab
  have hp' : StrictMono fun i => (p i : ℕ) := fun a b hab => hp hab
  have : (fun i => (J i : ℕ)) = fun i => (p i : ℕ) := by
    rw [← StrictMono.range_inj_of_wellFoundedLT hJ' hp']
    ext x; constructor
    · rintro ⟨i, rfl⟩
      have : (J i : ℕ) ∈ univ.image (fun i => (p i : ℕ)) := h2 ▸ mem_image_of_mem _ (mem_univ i)
      obtain ⟨j, _, hj⟩ := mem_image.1 this; exact ⟨j, hj⟩
    · rintro ⟨i, rfl⟩
      have : (p i : ℕ) ∈ univ.image (fun i => (J i : ℕ)) := h2.symm ▸ mem_image_of_mem _ (mem_univ i)
      obtain ⟨j, _, hj⟩ := mem_image.1 this; exact ⟨j, hj⟩
  funext i; exact Fin.ext (congrFun this i)

/-- polynomial extension of a bilinear map with structure constants `b` -/
noncomputable def bext {d m : ℕ} (b : Fin d → Fin d → Fin m → K) :
    (Fin d → K[X]) →ₗ[K[X]] (Fin d → K[X]) →ₗ[K[X]] (Fin m → K[X]) :=
  LinearMap.mk₂ K[X] (fun v v' l => ∑ j, ∑ k, C (b j k l) * v j * v' k)
    (fun v₁ v₂ v' => by funext l; simp [add_mul, mul_add, sum_add_distrib])
    (fun c v v' => by funext l; simp [mul_sum, mul_assoc, mul_left_comm])
    (fun v v₁ v₂ => by funext l; simp [add_mul, mul_add, sum_add_distrib])
    (fun c v v' => by funext l; simp [mul_sum, mul_assoc, mul_left_comm])

lemma bext_apply {d m : ℕ} (b : Fin d → Fin d → Fin m → K) (v v' : Fin d → K[X]) (l : Fin m) :
    bext b v v' l = ∑ j, ∑ k, C (b j k l) * v j * v' k := rfl

theorem degenerate {r d m : ℕ} (B : Fin r → Fin d → K) (p : Fin r → Fin d) (hp : StrictMono p)
    (hE : ∀ i k, p i < k → B i k = 0) (hpiv : ∀ i, B i (p i) ≠ 0)
    (A : Fin d → Fin d → K[X]) (hA1 : ∀ j k, k < j → A j k = 0) (hA2 : ∀ k, A k k = 1)
    (hA0 : ∀ j k, (A j k).eval 0 = if j = k then 1 else 0)
    (b : Fin d → Fin d → Fin m → K)
    (hiso : ∀ i i', bext b (fun j => ∑ k, A j k * C (B i k)) (fun j => ∑ k, A j k * C (B i' k)) = 0) :
    (∀ t₀ : K, ∀ i, (fun j => (∑ k, A j k * C (B i k)).eval t₀) ∈
        Submodule.span K (Set.range B)) ∨
    ∃ L : Fin r → Fin d → K, LinearIndependent K L ∧
      (∀ i i' l, ∑ j, ∑ k, b j k l * L i j * L i' k = 0) ∧
      ∀ J : Fin r → Fin d, StrictMono J → bm p ≤ bm J → (Matrix.submatrix (Matrix.of L) id J).det = 0 := by
  classical
  set R : Fin r → Fin d → K[X] := fun i j => ∑ k, A j k * C (B i k)
  have hRE : Echelon (Matrix.of R) p := by
    intro i k' hk'
    simp only [Matrix.of_apply, R]
    refine sum_eq_zero fun k _ => ?_
    rcases lt_or_ge k k' with h | h
    · rw [hA1 _ _ h, zero_mul]
    · rw [hE i k (lt_of_lt_of_le hk' h), C_0, mul_zero]
  have hRp : ∀ i, R i (p i) = C (B i (p i)) := by
    intro i
    simp only [R]
    rw [sum_eq_single (p i)]
    · rw [hA2, one_mul]
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with h | h
      · rw [hA1 _ _ h, zero_mul]
      · rw [hE i k h, C_0, mul_zero]
    · simp
  have hdetp : (Matrix.submatrix (Matrix.of R) id p).det = C (∏ i, B i (p i)) := by
    rw [det_pivot hp hRE, map_prod]; simp [hRp]
  have hdetp0 : (Matrix.submatrix (Matrix.of R) id p).det ≠ 0 := by
    rw [hdetp, Ne, C_eq_zero]; exact prod_ne_zero_iff.2 fun i _ => hpiv i
  have hdetJ : ∀ J : Fin r → Fin d, StrictMono J → bm p < bm J →
      (Matrix.submatrix (Matrix.of R) id J).det = 0 :=
    fun J hJ hlt => det_eq_zero_of_bm_gt hp hJ hRE hlt
  obtain ⟨w, hw, hli⟩ := exists_reduced R p hdetp0
  obtain ⟨c, hc, hmin⟩ := hw.minors
  -- B has independent rows
  have hBli : LinearIndependent K B := by
    have hBp : (Matrix.submatrix (Matrix.of B) id p).det ≠ 0 := by
      have hEB : Echelon (Matrix.of B) p := fun i k hk => hE i k hk
      rw [det_pivot hp hEB]; exact prod_ne_zero_iff.2 fun i _ => hpiv i
    have := Matrix.linearIndependent_rows_of_det_ne_zero hBp
    exact LinearIndependent.of_comp (LinearMap.funLeft K K p) this
  by_cases hE0 : ∑ i, rdeg w i = 0
  · -- all rows of `w` are constant
    left
    have hconst : ∀ i j, w i j = C (lcr w i j) := by
      intro i j
      have h1 : rdeg w i = 0 := by
        have := Finset.sum_eq_zero_iff.1 hE0 i (mem_univ i); exact this
      have h2 := le_rdeg w i j
      rw [h1] at h2
      simp only [lcr, h1]
      exact eq_C_of_natDegree_le_zero h2
    set S := Submodule.span K (Set.range (lcr w))
    have heval : ∀ t₀ i, (fun j => (R i j).eval t₀) ∈ S := by
      intro t₀ i
      obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun K[X]).1 (hw.spanR i)
      have : (fun j => (R i j).eval t₀) = ∑ k, (q k).eval t₀ • lcr w k := by
        funext j
        rw [← hq]
        simp [Finset.sum_apply, hconst, eval_finsetSum]
      rw [this]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    have hB : ∀ i, B i ∈ S := by
      intro i
      have := heval 0 i
      convert this using 1
      funext j
      simp only [R, eval_finsetSum, eval_mul, eval_C, hA0]
      simp
    have hle : Submodule.span K (Set.range B) ≤ S := Submodule.span_le.2 (by
      rintro _ ⟨i, rfl⟩; exact hB i)
    have heq : Submodule.span K (Set.range B) = S := by
      apply Submodule.eq_of_le_of_finrank_le hle
      rw [finrank_span_eq_card hBli]
      exact (finrank_span_le_card _).trans (by
        rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by simp))
    intro t₀ i
    rw [heq]; exact heval t₀ i
  · right
    have hE1 : 1 ≤ ∑ i, rdeg w i := by omega
    refine ⟨lcr w, hli, ?_, ?_⟩
    · -- isotropy of leading coefficients
      have hwiso : ∀ i i', bext b (w i) (w i') = 0 := by
        intro i i'
        obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun K[X]).1 (hw.spanW i)
        obtain ⟨q', hq'⟩ := (Submodule.mem_span_range_iff_exists_fun K[X]).1 (hw.spanW i')
        have hiso' : ∀ i i', bext b (R i) (R i') = 0 := hiso
        rw [← hq, ← hq']
        simp [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hiso']
      intro i i' l
      have h := congrFun (hwiso i i') l
      rw [bext_apply] at h
      have := congrArg (fun P => P.coeff (rdeg w i + rdeg w i')) h
      simp only [finsetSum_coeff, Pi.zero_apply, coeff_zero] at this
      rw [← this]
      refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
      symm
      rw [mul_assoc, coeff_C_mul, coeff_mul_of_le (le_rdeg w i j) (le_rdeg w i' k)]
      simp only [lcr]; ring
    · intro J hJ hle
      have hcoef := coeff_det_of_le (Matrix.submatrix (Matrix.of w) id J) (rdeg w)
        (fun i j => le_rdeg w i (J j))
      have hL : (Matrix.of fun i j => ((Matrix.submatrix (Matrix.of w) id J) i j).coeff (rdeg w i)) =
          Matrix.submatrix (Matrix.of (lcr w)) id J := by
        ext i j; rfl
      rw [hL] at hcoef
      rw [← hcoef, hmin J, coeff_C_mul]
      rcases lt_or_eq_of_le hle with h | h
      · rw [hdetJ J hJ h]; simp
      · rw [bm_inj hJ hp h.symm, hdetp, coeff_C, if_neg (by omega)]; simp

end K7.Interp
