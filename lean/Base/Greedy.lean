import Base.LinAlg
/-!
# Fixed vectors (F1) and the greedy lemma (paper, Lemma `greedy`)

* `exists_fixed_ne_zero`: a finite 7-group acting linearly on a nonzero finite-dimensional
  `F_7`-space fixes a nonzero vector (standard fact (F1)).
* `greedy`: if `r ≥ 1` and `d ≥ (m+1)(r-1)+1` (`d = dim V`, `m = dim W`), there is an
  `H`-invariant isotropic `r`-subspace.
-/
open Module

namespace K7

variable {G : Type*} [Group G]

/-- (F1) -/
theorem exists_fixed_ne_zero [Finite G] (hG : IsPGroup 7 G) {V : Type*} [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] [Nontrivial V] (ρ : Representation F G V) :
    ∃ v : V, v ≠ 0 ∧ ∀ g, ρ g v = v := by
  classical
  letI : MulAction G V :=
    { smul := fun g v => ρ g v
      one_smul := fun v => by show ρ 1 v = v; simp
      mul_smul := fun g h v => by show ρ (g * h) v = ρ g (ρ h v); simp }
  haveI : Finite V := Module.finite_of_finite F
  have e := hG.card_modEq_card_fixedPoints V
  have hV : Nat.card V = 7 ^ finrank F V := by
    rw [Module.natCard_eq_pow_finrank (K := F)]; simp
  have hpos : 0 < finrank F V := Module.finrank_pos
  have h0 : Nat.card (MulAction.fixedPoints G V) % 7 = 0 := by
    have := e.symm; unfold Nat.ModEq at this; rw [this, hV]
    obtain ⟨k, hk⟩ : ∃ k, finrank F V = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    rw [hk, pow_succ]; simp
  haveI : Finite (MulAction.fixedPoints G V) := inferInstance
  have hmem0 : (0 : V) ∈ MulAction.fixedPoints G V := fun g => by show ρ g 0 = 0; simp
  have hc1 : 1 < Nat.card (MulAction.fixedPoints G V) := by
    have : 0 < Nat.card (MulAction.fixedPoints G V) := Nat.card_pos_iff.2 ⟨⟨⟨0, hmem0⟩⟩, inferInstance⟩
    omega
  haveI := Finite.one_lt_card_iff_nontrivial.1 hc1
  obtain ⟨⟨v, hv⟩, hne⟩ := exists_ne (⟨0, hmem0⟩ : MulAction.fixedPoints G V)
  refine ⟨v, fun h => hne (Subtype.ext h), fun g => hv g⟩

lemma alt_antisymm' {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (β : V →ₗ[F] V →ₗ[F] W) (halt : ∀ x, β x x = 0) (x y : V) : β x y = - β y x := by
  have := halt (x + y)
  simp only [map_add, LinearMap.add_apply, halt, zero_add, add_zero] at this
  rw [add_comm] at this; exact eq_neg_of_add_eq_zero_left this

/-- one step of the greedy construction -/
lemma greedy_step [Finite G] (hG : IsPGroup 7 G)
    {V W : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (ρV : Representation F G V) (ρW : Representation F G W)
    (β : V →ₗ[F] V →ₗ[F] W) (halt : ∀ x, β x x = 0) (hβ : ∀ g x y, β (ρV g x) (ρV g y) = ρW g (β x y))
    (U : Submodule F V) (hinv : ∀ g, ∀ x ∈ U, ρV g x ∈ U) (hiso : ∀ x ∈ U, ∀ y ∈ U, β x y = 0)
    (hdim : (finrank F W + 1) * finrank F U < finrank F V) :
    ∃ U' : Submodule F V, finrank F U' = finrank F U + 1 ∧ (∀ g, ∀ x ∈ U', ρV g x ∈ U') ∧
      ∀ x ∈ U', ∀ y ∈ U', β x y = 0 := by
  classical
  set j := finrank F U
  set m := finrank F W
  -- the orthogonal of U
  let C : Submodule F V := ⨅ u : U, LinearMap.ker (β.flip u)
  have hmemC : ∀ x, x ∈ C ↔ ∀ u ∈ U, β x u = 0 := by
    intro x
    simp only [C, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.flip_apply, Subtype.forall]
  have hUC : U ≤ C := fun x hx => (hmemC x).2 fun u hu => hiso x hx u hu
  have hCinv : ∀ g, C ≤ C.comap (ρV g) := by
    intro g x hx
    rw [Submodule.mem_comap, hmemC]
    intro u hu
    have hu' : ρV g (ρV g⁻¹ u) = u := by rw [← Module.End.mul_apply, ← map_mul]; simp
    rw [← hu', hβ, (hmemC x).1 hx _ (hinv _ _ hu), map_zero]
  -- dimension of C
  let b := Module.finBasis F U
  let Φ : V →ₗ[F] (Fin j → W) := LinearMap.pi fun i => β.flip (b i)
  have hkerC : LinearMap.ker Φ ≤ C := by
    intro x hx
    rw [hmemC]; intro u hu
    have hx' : ∀ i, β x (b i) = 0 := fun i => congrFun (LinearMap.mem_ker.1 hx) i
    have : (⟨u, hu⟩ : U) = ∑ i, (b.repr ⟨u, hu⟩ i) • b i := (b.sum_repr _).symm
    have hu2 : u = ∑ i, (b.repr ⟨u, hu⟩ i) • (b i : V) := by
      have := congrArg Subtype.val this
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this; exact this
    rw [hu2, map_sum]; simp [hx']
  have hrk := LinearMap.finrank_range_add_finrank_ker Φ
  have hrange : finrank F (LinearMap.range Φ) ≤ j * m := by
    have := Submodule.finrank_le (LinearMap.range Φ)
    simpa [Module.finrank_pi_fintype, mul_comm] using this
  have hCdim : finrank F V - j * m ≤ finrank F C := by
    have := Submodule.finrank_mono hkerC; omega
  -- the quotient C / U
  let ρC := ρV.subrepresentation C hCinv
  let U' : Submodule F C := U.comap C.subtype
  have hU'inv : ∀ g, U' ≤ U'.comap (ρC g) := by
    intro g y hy
    simp only [U', Submodule.mem_comap, Submodule.subtype_apply] at hy ⊢
    exact hinv g _ hy
  let ρQ := ρC.quotient U' hU'inv
  have hU'dim : finrank F U' = j := (Submodule.comapSubtypeEquivOfLe hUC).finrank_eq
  have hQ := Submodule.finrank_quotient_add_finrank U'
  haveI : Nontrivial (C ⧸ U') := by
    apply Module.nontrivial_of_finrank_pos (R := F)
    have : j < finrank F C := by
      have : (m + 1) * j = j * m + j := by ring
      omega
    omega
  obtain ⟨q, hq0, hqfix⟩ := exists_fixed_ne_zero hG ρQ
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective U' q
  set x : V := (y : V)
  have hxC : x ∈ C := y.2
  have hxU : x ∉ U := by
    intro h; apply hq0; rw [Submodule.Quotient.mk_eq_zero]; exact h
  have hfix : ∀ g, ρV g x - x ∈ U := by
    intro g
    have h1 := hqfix g
    simp only [ρQ, Representation.quotient_apply, Submodule.mapQ_apply] at h1
    have h2 := (Submodule.Quotient.eq U').1 h1
    simpa [U', ρC] using h2
  have hx0 : x ≠ 0 := fun h => hxU (h ▸ U.zero_mem)
  refine ⟨U ⊔ F ∙ x, ?_, ?_, ?_⟩
  · have hinf : U ⊓ (F ∙ x) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro v ⟨hvU, hvx⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hvx
      by_contra hne
      have hc : c ≠ 0 := fun h => hne (by simp [h])
      apply hxU
      have := U.smul_mem c⁻¹ hvU
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
    have := Submodule.finrank_sup_add_finrank_inf_eq U (F ∙ x)
    rw [hinf, finrank_bot, finrank_span_singleton hx0] at this
    omega
  · intro g z hz
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 hz
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    rw [map_add, map_smul]
    have : ρV g x = (ρV g x - x) + x := by abel
    rw [this, smul_add, ← add_assoc]
    refine add_mem (add_mem (Submodule.mem_sup_left (hinv g u hu)) (Submodule.mem_sup_left
      (U.smul_mem c (hfix g)))) (Submodule.mem_sup_right (Submodule.smul_mem _ c
      (Submodule.mem_span_singleton_self x)))
  · intro z hz z' hz'
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 hz
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    obtain ⟨u', hu', w', hw', rfl⟩ := Submodule.mem_sup.1 hz'
    obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.1 hw'
    have hxu : ∀ v ∈ U, β x v = 0 := (hmemC x).1 hxC
    have hux : β u x = 0 := by rw [alt_antisymm' β halt, hxu u hu, neg_zero]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hiso u hu u' hu',
      hux, hxu u' hu', halt, smul_zero, add_zero]

/-- **Greedy lemma.** -/
theorem greedy [Finite G] (hG : IsPGroup 7 G)
    {V W : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (ρV : Representation F G V) (ρW : Representation F G W)
    (β : V →ₗ[F] V →ₗ[F] W) (halt : ∀ x, β x x = 0) (hβ : ∀ g x y, β (ρV g x) (ρV g y) = ρW g (β x y))
    (r : ℕ) (hr : 1 ≤ r) (hd : (finrank F W + 1) * (r - 1) + 1 ≤ finrank F V) :
    ∃ U : Submodule F V, finrank F U = r ∧ (∀ g, ∀ x ∈ U, ρV g x ∈ U) ∧
      ∀ x ∈ U, ∀ y ∈ U, β x y = 0 := by
  have key : ∀ j ≤ r, ∃ U : Submodule F V, finrank F U = j ∧ (∀ g, ∀ x ∈ U, ρV g x ∈ U) ∧
      ∀ x ∈ U, ∀ y ∈ U, β x y = 0 := by
    intro j
    induction j with
    | zero => intro _; exact ⟨⊥, finrank_bot F V, fun g x hx => by
        rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero], fun x hx y _ => by
        rw [Submodule.mem_bot] at hx; rw [hx, map_zero, LinearMap.zero_apply]⟩
    | succ j ih =>
      intro hj
      obtain ⟨U, hU, hinv, hiso⟩ := ih (by omega)
      have hdim : (finrank F W + 1) * finrank F U < finrank F V := by
        rw [hU]
        have : (finrank F W + 1) * j ≤ (finrank F W + 1) * (r - 1) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      obtain ⟨U', h1, h2, h3⟩ := greedy_step hG ρV ρW β halt hβ U hinv hiso hdim
      exact ⟨U', by rw [h1, hU], h2, h3⟩
  exact key r le_rfl

end K7
