import Base.Class2
/-!
# Interpolation lemma, part 5: Step 2 (the polynomial family preserves isotropy)

`bp u = X(X-1)…(X-u+1)/u!` (`u ≤ 6`), `h(t) = Σ_{u<7} bp u (t) D^u`.  For `h` satisfying
condition (ii) of Lemma `interp` (`CondII`), the polynomial
`Q φ x y = Σ_{u,w<7} bp u · bp w · φ(β(D^u x, D^w y))` has degree `≤ 6`; it agrees with
`φ(β(h^c x, h^c y))` at `t = c ∈ {0,…,6}`; hence it vanishes when those values vanish.
-/
open Polynomial Module KChk Finset

namespace K7.Interp

/-- the binomial polynomial `X choose u` over `F_7` (`u ≤ 6`) -/
noncomputable def bp (u : ℕ) : F[X] := descPochhammer F u * C ((u.factorial : F))⁻¹

lemma bp_natDegree_le (u : ℕ) : (bp u).natDegree ≤ u :=
  (natDegree_mul_le).trans (by simp [descPochhammer_natDegree])

lemma fact_ne_zero {u : ℕ} (hu : u < 7) : ((u.factorial : ℕ) : F) ≠ 0 := by
  interval_cases u <;> decide

lemma bp_eval_nat {u : ℕ} (hu : u < 7) (n : ℕ) : (bp u).eval (n : F) = (n.choose u : F) := by
  simp only [bp, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial]
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_comm (u.factorial : F),
    mul_assoc, mul_inv_cancel₀ (fact_ne_zero hu), mul_one]

section

variable {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

/-- the bilinear polynomial map `Q φ` -/
noncomputable def Qmap (β : V →ₗ[F] V →ₗ[F] W) (D : Module.End F V) (φ : W →ₗ[F] F) :
    V →ₗ[F] V →ₗ[F] F[X] :=
  ∑ u ∈ range 7, ∑ w ∈ range 7,
    ((β.compl₁₂ (D ^ u) (D ^ w)).compr₂ (φ.smulRight (1 : F[X]))).compr₂
      (LinearMap.mulLeft F (bp u * bp w))

lemma Qmap_apply (β : V →ₗ[F] V →ₗ[F] W) (D : Module.End F V) (φ : W →ₗ[F] F) (x y : V) :
    Qmap β D φ x y = ∑ u ∈ range 7, ∑ w ∈ range 7,
      bp u * bp w * C (φ (β ((D ^ u) x) ((D ^ w) y))) := by
  simp only [Qmap, LinearMap.sum_apply, LinearMap.compr₂_apply,
    LinearMap.compl₁₂_apply, LinearMap.smulRight_apply, LinearMap.mulLeft_apply]
  refine sum_congr rfl fun u _ => sum_congr rfl fun w _ => ?_
  rw [smul_eq_C_mul, mul_one]

/-- binomial expansion of `h^c` for `c < 7` -/
lemma pow_binom (D : Module.End F V) {c : ℕ} (hc : c < 7) :
    (1 + D) ^ c = ∑ u ∈ range 7, ((c.choose u : ℕ) : F) • D ^ u := by
  rw [add_comm, (Commute.one_right D).add_pow]
  have : range 7 = range (c + 1) ∪ (Finset.Ico (c + 1) 7) := by
    rw [range_eq_Ico, range_eq_Ico, Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
  rw [this, sum_union (by
    rw [range_eq_Ico]; exact Finset.Ico_disjoint_Ico_consecutive _ _ _)]
  rw [sum_eq_zero (s := Finset.Ico (c + 1) 7) (fun u hu => by
    rw [Nat.choose_eq_zero_of_lt (by simp at hu; omega)]; simp), add_zero]
  refine sum_congr rfl fun u _ => ?_
  rw [one_pow, mul_one, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, Nat.cast_comm]

lemma Qmap_eval (β : V →ₗ[F] V →ₗ[F] W) (D : Module.End F V) (φ : W →ₗ[F] F) (x y : V)
    {c : ℕ} (hc : c < 7) :
    (Qmap β D φ x y).eval (c : F) = φ (β (((1 + D) ^ c) x) (((1 + D) ^ c) y)) := by
  rw [Qmap_apply, pow_binom D hc]
  simp only [eval_finsetSum, eval_mul, eval_C]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun u hu => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [bp_eval_nat (Finset.mem_range.1 hu), bp_eval_nat (Finset.mem_range.1 hw)]
  ring

/-- a bilinear map lands in `S` if it does on a spanning family -/
lemma bilin_mem_of_span {M : Type*} [AddCommGroup M] [Module F M] (Bl : V →ₗ[F] V →ₗ[F] M)
    (S : Submodule F M) {ι : Type*} (v : ι → V) (hv : Submodule.span F (Set.range v) = ⊤)
    (h : ∀ a b, Bl (v a) (v b) ∈ S) (x y : V) : Bl x y ∈ S := by
  have : Bl.compr₂ S.mkQ = 0 := by
    refine LinearMap.ext_on_range hv fun a => LinearMap.ext_on_range hv fun b => ?_
    simp only [LinearMap.compr₂_apply, Submodule.mkQ_apply, LinearMap.zero_apply]
    exact (Submodule.Quotient.mk_eq_zero S).2 (h a b)
  have h2 := congrArg (fun T => T x y) this
  simp only [LinearMap.compr₂_apply, Submodule.mkQ_apply, LinearMap.zero_apply] at h2
  exact (Submodule.Quotient.mk_eq_zero S).1 h2

end

/-- **Step 2** of Lemma `interp` -/
theorem step2 {G : Type*} [Group G] {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W]
    [Module F W] (ρV : Representation F G V) (β : V →ₗ[F] V →ₗ[F] W) (halt : ∀ x, β x x = 0)
    (s : G) (hs : CondII ρV β s) (φ : W →ₗ[F] F) (x y : V)
    (hxy : ∀ c : ℕ, c < 7 → φ (β ((ρV s ^ c) x) ((ρV s ^ c) y)) = 0) :
    Qmap β (ρV s - 1) φ x y = 0 := by
  classical
  obtain ⟨lam, e, hlam, he, h7, hcond⟩ := hs
  set D := ρV s - 1
  set z : ℕ × ℕ → V := fun q => e.symm (bvec lam q.1 q.2)
  have hz : Submodule.span F (Set.range z) = ⊤ := by
    have h1 := span_bvec lam
    have hmap : Submodule.span F (Set.range z) =
        (Submodule.span F (Set.range fun q : ℕ × ℕ => bvec lam q.1 q.2)).map
          (e.symm : (Fin lam.sum → F) →ₗ[F] V) := by
      rw [Submodule.map_span, ← Set.range_comp]; rfl
    rw [hmap, h1, Submodule.map_top]
    exact LinearEquiv.range e.symm
  have hDz : ∀ c i u, (D ^ u) (z (c, i)) = z (c, i + u) := by
    intro c i u
    apply e.injective
    simp only [z, D]
    rw [transport_pow (ρV s) e he, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      jnil_pow_bvec hlam]
  -- degree bound
  have hdeg : ∀ x y, Qmap β D φ x y ∈ degreeLE F 6 := by
    refine bilin_mem_of_span (Qmap β D φ) _ z hz ?_
    rintro ⟨c, i⟩ ⟨c', j⟩
    rw [Qmap_apply]
    simp only [hDz]
    by_cases hne : (c, i) = (c', j)
    · -- antisymmetry: the sum vanishes
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hne
      set S := ∑ u ∈ range 7, ∑ w ∈ range 7,
        bp u * bp w * C (φ (β (z (c, i + u)) (z (c, i + w))))
      have hS : S = -S := by
        conv_rhs => rw [show S = ∑ w ∈ range 7, ∑ u ∈ range 7,
          bp u * bp w * C (φ (β (z (c, i + u)) (z (c, i + w)))) from Finset.sum_comm]
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun u _ => ?_
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun w _ => ?_
        rw [K7.alt_antisymm' β halt, map_neg, C_neg, mul_neg, mul_comm (bp u) (bp w)]
      have h2 : C (2 : F) * S = 0 := by
        rw [show (C (2 : F)) = 1 + 1 by rw [show (2 : F) = 1 + 1 by norm_num, C_add, C_1],
          add_mul, one_mul]
        nth_rewrite 2 [hS]; ring
      have hS0 : S = 0 := (mul_eq_zero.1 h2).resolve_left (C_ne_zero.2 (by decide))
      rw [hS0]; exact zero_mem _
    · refine Submodule.sum_mem _ fun u hu => Submodule.sum_mem _ fun w hw => ?_
      rw [mem_degreeLE]
      by_cases huw : 7 ≤ u + w
      · rw [hcond c c' i j u w hne huw, map_zero, C_0, mul_zero, degree_zero]; exact bot_le
      · refine (degree_le_natDegree).trans ?_
        have : (bp u * bp w * C (φ (β (z (c, i + u)) (z (c', j + w))))).natDegree ≤ 6 := by
          refine (natDegree_mul_le).trans ?_
          rw [natDegree_C, add_zero]
          refine (natDegree_mul_le).trans ?_
          have := bp_natDegree_le u; have := bp_natDegree_le w; omega
        exact_mod_cast this
  have hdeg6 : (Qmap β D φ x y).natDegree < Fintype.card (Fin 7) := by
    have := hdeg x y
    rw [mem_degreeLE] at this
    have h6 : (Qmap β D φ x y).natDegree ≤ 6 := natDegree_le_of_degree_le (by exact_mod_cast this)
    simp; omega
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun c : Fin 7 => ((c : ℕ) : F)) ?_ ?_
    hdeg6
  · intro a b hab
    have := congrArg ZMod.val hab
    simp only [ZMod.val_natCast_of_lt a.2, ZMod.val_natCast_of_lt b.2] at this
    exact Fin.ext this
  · intro c
    rw [Qmap_eval β D φ x y c.2]
    have : 1 + D = ρV s := by simp [D]
    rw [this]; exact hxy c c.2

end K7.Interp
