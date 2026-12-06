import Base.Vanishing
import Base.TypeLGen
import Base.JordanTools
/-!
# Milestone 2a: the n = 7 class-two argument, linear-algebra form (paper §9)

`class2_core` derives a contradiction from the linear-algebra data of §9 ("the class-two
setting"), using greedy (Lemma `n7reductions`(i)), the Jordan-types lemma, the vanishing lemma
(`n7reductions`(ii)), invariant flags (`n7reductions`(iv)), propagation, and the type-(L) count.
The interpolation lemma (`n7reductions`(iii)) enters as the hypothesis `InterpolationLemma`
(a `Prop`, proved separately — see STATUS.md).
-/
open Module KChk

namespace K7

/-- condition (i)+(ii) of Lemma `interp` for `h`: some Jordan basis of `h` on `V` has all blocks
of length `≤ 7` and `β(x^c_{i+u}, x^{c'}_{j+w}) = 0` whenever `(c,i) ≠ (c',j)`, `u + w ≥ 7`. -/
def CondII {G : Type*} [Group G] {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W]
    [Module F W] (ρV : Representation F G V) (β : V →ₗ[F] V →ₗ[F] W) (h : G) : Prop :=
  ∃ (lam : List ℕ) (e : V ≃ₗ[F] (Fin lam.sum → F)), IsPart lam ∧
    (∀ v, e (ρV h v) = jordanUnip lam (e v)) ∧ (∀ a ∈ lam, a ≤ 7) ∧
    ∀ c c' i j u w : ℕ, (c, i) ≠ (c', j) → 7 ≤ u + w →
      β (e.symm (bvec lam c (i + u))) (e.symm (bvec lam c' (j + w))) = 0

/-- statement of Lemma `interp` (interpolation and fixed point) -/
def InterpolationLemma : Prop :=
  ∀ (G : Type) [Group G] [Finite G], IsPGroup 7 G →
  ∀ (V W : Type) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (ρV : Representation F G V) (ρW : Representation F G W) (β : V →ₗ[F] V →ₗ[F] W),
    (∀ x, β x x = 0) → (∀ g x y, β (ρV g x) (ρV g y) = ρW g (β x y)) →
    ∀ r : ℕ, 2 ≤ r → (∃ U : Submodule F V, finrank F U = r ∧ ∀ x ∈ U, ∀ y ∈ U, β x y = 0) →
    ∀ S : Set G, Subgroup.closure S = ⊤ → (∀ s ∈ S, CondII ρV β s) →
    ∃ U : Submodule F V, finrank F U = r ∧ (∀ g, ∀ x ∈ U, ρV g x ∈ U) ∧
      ∀ x ∈ U, ∀ y ∈ U, β x y = 0

/-- a nilpotent endomorphism of a finite-dimensional space vanishes in degree `finrank` -/
lemma nilp_pow_finrank {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (f : Module.End F V) (hf : IsNilpotent f) : f ^ finrank F V = 0 := by
  obtain ⟨N, hN⟩ := hf
  ext x
  have : x ∈ LinearMap.ker (f ^ N) := by rw [hN]; simp
  exact LinearMap.mem_ker.1 (Module.End.ker_pow_le_ker_pow_finrank f N this)

/-- unipotent `h` leaving an `r`-dimensional subspace invariant: `(h-1)^r` kills it -/
lemma pow_kill_of_inv {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (g : Module.End F V) (hg : IsNilpotent (g - 1)) (S : Submodule F V) (hS : ∀ x ∈ S, g x ∈ S) :
    ∀ x ∈ S, ((g - 1) ^ finrank F S) x = 0 := by
  have hS' : ∀ x ∈ S, (g - 1) x ∈ S := fun x hx => by
    simpa using S.sub_mem (hS x hx) hx
  have hnil : IsNilpotent ((g - 1).restrict hS') := by
    obtain ⟨N, hN⟩ := hg
    refine ⟨N, LinearMap.ext fun v => Subtype.ext ?_⟩
    rw [restrict_pow_apply, hN]; rfl
  intro x hx
  have := nilp_pow_finrank _ hnil
  have h2 := congrArg (fun T => ((T ⟨x, hx⟩ : S) : V)) this
  simp only [restrict_pow_apply, LinearMap.zero_apply, ZeroMemClass.coe_zero] at h2
  exact h2

/-- transported form -/
def transB {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {d m : ℕ} (β : V →ₗ[F] V →ₗ[F] W) (eV : V ≃ₗ[F] (Fin d → F)) (eW : W ≃ₗ[F] (Fin m → F)) :
    (Fin d → F) →ₗ[F] (Fin d → F) →ₗ[F] (Fin m → F) :=
  (β.compl₁₂ eV.symm.toLinearMap eV.symm.toLinearMap).compr₂ eW.toLinearMap

lemma transB_apply {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {d m : ℕ} (β : V →ₗ[F] V →ₗ[F] W) (eV : V ≃ₗ[F] (Fin d → F)) (eW : W ≃ₗ[F] (Fin m → F)) (x y) :
    transB β eV eW x y = eW (β (eV.symm x) (eV.symm y)) := rfl

lemma transB_equivAlt {G : Type*} [Group G] {V W : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (ρV : Representation F G V) (ρW : Representation F G W)
    (β : V →ₗ[F] V →ₗ[F] W) (halt : ∀ x, β x x = 0)
    (hβ : ∀ g x y, β (ρV g x) (ρV g y) = ρW g (β x y)) (h : G) {lam mu : List ℕ}
    (eV : V ≃ₗ[F] (Fin lam.sum → F)) (heV : ∀ v, eV (ρV h v) = jordanUnip lam (eV v))
    (eW : W ≃ₗ[F] (Fin mu.sum → F)) (heW : ∀ w, eW (ρW h w) = jordanUnip mu (eW w)) :
    EquivAlt lam mu (transB β eV eW) := by
  refine ⟨fun x => by rw [transB_apply, halt, map_zero], fun x y => ?_⟩
  have hx : jordanUnip lam x = eV (ρV h (eV.symm x)) := by rw [heV]; simp
  have hy : jordanUnip lam y = eV (ρV h (eV.symm y)) := by rw [heV]; simp
  rw [transB_apply, transB_apply, hx, hy, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply, hβ, heW]

theorem class2_core (hinterp : InterpolationLemma)
    {G : Type} [Group G] [Finite G] (hG : IsPGroup 7 G)
    {V W : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (ρV : Representation F G V) (ρW : Representation F G W) (β : V →ₗ[F] V →ₗ[F] W)
    (halt : ∀ x, β x x = 0) (hβ : ∀ g x y, β (ρV g x) (ρV g y) = ρW g (β x y))
    (z : ℕ) (hm2 : 2 ≤ finrank F W) (hmz : finrank F W ≤ z) (hz6 : z ≤ 6)
    (M : Subgroup G) (hMn : M.Normal) (hMtop : M ≠ ⊤)
    (hgen : ∀ h ∉ M, Subgroup.closure (insert h (M : Set G)) = ⊤)
    (hpow7 : ∀ h : G, h ^ 7 ∈ M)
    (V₀ : Submodule F V) (hV₀dim : finrank F V₀ = 7 - z) (hV₀iso : ∀ x ∈ V₀, ∀ y ∈ V₀, β x y = 0)
    (hV₀M : ∀ h ∈ M, ∀ x ∈ V₀, ρV h x ∈ V₀)
    (hspan : ∀ h ∉ M, (⨆ i : Fin 7, V₀.map ((ρV h) ^ (i : ℕ))) = ⊤)
    (hcap : ∀ h ∉ M, (⨅ i : Fin 7, V₀.map ((ρV h) ^ (i : ℕ))) = ⊥)
    (hkey : ¬ ∃ U : Submodule F V, finrank F U = 7 - z ∧ (∀ g, ∀ x ∈ U, ρV g x ∈ U) ∧
      ∀ x ∈ U, ∀ y ∈ U, β x y = 0) : False := by
  classical
  set m := finrank F W
  set r := 7 - z
  set d := finrank F V
  have hrd : r ≤ d := hV₀dim ▸ Submodule.finrank_le V₀
  -- (i) greedy bound (also excludes z = 6)
  have hgreedy : ¬ ((m + 1) * (r - 1) + 1 ≤ d) := by
    intro hle
    exact hkey (greedy hG ρV ρW β halt hβ r (by omega) hle)
  have hz5 : z ≤ 5 := by
    by_contra h
    have : z = 6 := by omega
    apply hgreedy; simp only [r, this]; omega
  have hd : d ≤ (m + 1) * (6 - z) := by
    have : r - 1 = 6 - z := by omega
    rw [this] at hgreedy; omega
  -- an element outside M
  obtain ⟨h, hhM⟩ : ∃ h, h ∉ M := by
    by_contra hall; push_neg at hall
    exact hMtop (eq_top_iff.2 fun x _ => hall x)
  obtain ⟨lam, hlam, hls, eV, heV⟩ := exists_jordan_unip (ρV h) (isNilpotent_rep_sub_one hG ρV h)
  obtain ⟨mu, hmu, hms, eW, heW⟩ := exists_jordan_unip (ρW h) (isNilpotent_rep_sub_one hG ρW h)
  have hEA := transB_equivAlt ρV ρW β halt hβ h eV heV eW heW
  have htypes := jordan_types m z hm2 hmz hz5 lam mu hlam hmu hms (by omega) (by omega)
  have hsub1 : jordanUnip lam - 1 = jnil (starts lam) lam.sum := by
    simp [jordanUnip, junip]
  -- conjugation invariance of `M`-stable subspaces
  have hinj : ∀ g : G, Function.Injective (ρV g) := fun g x y hxy => by
    have := congrArg (ρV g⁻¹) hxy
    simpa [← Module.End.mul_apply, ← map_mul] using this
  rcases htypes with hI | hK | hE | ⟨hmzeq, hL⟩
  · -- type (I): interpolation
    have hCondh : CondII ρV β h := by
      refine ⟨lam, eV, hlam, heV, hI.1, fun c c' i j u w hne huw => ?_⟩
      have := hI.2 _ hEA c c' i j u w hne huw
      rw [transB_apply] at this
      exact eW.map_eq_zero_iff.1 this
    have hCondM : ∀ k ∈ M, CondII ρV β k := by
      intro k hk
      have hkill : ∀ x : V, ((ρV k - 1) ^ r) x = 0 := by
        intro x
        have hx : x ∈ (⨆ i : Fin 7, V₀.map ((ρV h) ^ (i : ℕ))) := by rw [hspan h hhM]; trivial
        refine Submodule.iSup_induction _ (motive := fun x => ((ρV k - 1) ^ r) x = 0) hx
          (fun i x hx => ?_) (by simp) (fun x y hx hy => by rw [map_add, hx, hy, add_zero])
        set g' := h ^ (i : ℕ)
        have hS : V₀.map ((ρV h) ^ (i : ℕ)) = V₀.map (ρV g') := by rw [map_pow]
        rw [hS] at hx
        have hSinv : ∀ y ∈ V₀.map (ρV g'), ρV k y ∈ V₀.map (ρV g') := by
          rintro _ ⟨y, hy, rfl⟩
          have hconj : g'⁻¹ * k * g' ∈ M := by
            have := hMn.conj_mem k hk g'⁻¹; simpa [mul_assoc] using this
          refine ⟨ρV (g'⁻¹ * k * g') y, hV₀M _ hconj y hy, ?_⟩
          show ρV g' (ρV (g'⁻¹ * k * g') y) = ρV k (ρV g' y)
          rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
          congr 2; group
        have hSdim : finrank F (V₀.map (ρV g')) = r := by
          rw [← hV₀dim]; exact (Submodule.equivMapOfInjective _ (hinj g') V₀).finrank_eq.symm
        have := pow_kill_of_inv (ρV k) (isNilpotent_rep_sub_one hG ρV k) _ hSinv x hx
        rwa [hSdim] at this
      obtain ⟨lk, hlk, -, ek, hek⟩ :=
        exists_jordan_unip (ρV k) (isNilpotent_rep_sub_one hG ρV k)
      have hjr : jnil (starts lk) lk.sum ^ r = 0 := by
        refine LinearMap.ext fun v => ?_
        have := transport_pow (ρV k) ek hek r (ek.symm v)
        rw [hkill, map_zero, LinearEquiv.apply_symm_apply] at this
        simpa using this.symm
      have hparts := part_le_of_pow hlk hjr
      have hsymm : ∀ c s, ek.symm (bvec lk c s) = ((ρV k - 1) ^ s) (ek.symm (bvec lk c 0)) := by
        intro c s
        apply ek.injective
        rw [transport_pow (ρV k) ek hek, LinearEquiv.apply_symm_apply,
          LinearEquiv.apply_symm_apply, jnil_pow_bvec hlk, zero_add]
      refine ⟨lk, ek, hlk, hek, fun a ha => by have := hparts a ha; omega,
        fun c c' i j u w _ huw => ?_⟩
      have hgetle : ∀ c, lk.getD c 0 ≤ r := by
        intro c
        by_cases hc : c < lk.length
        · rw [List.getD_eq_getElem _ _ hc]; exact hparts _ (List.getElem_mem hc)
        · rw [List.getD_eq_default _ _ (by omega)]; omega
      rw [hsymm c (i + u), hsymm c' (j + w)]
      have h1 : ρV k * ρV k⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      have h2 : ρV k⁻¹ * ρV k = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
      refine vanishing β halt (ρV k) (ρV k⁻¹) (ρW k) h1 h2 (hβ k) m
        (nilp_pow_finrank _ (isNilpotent_rep_sub_one hG ρW k)) _ _ (lk.getD c 0) (lk.getD c' 0)
        ?_ ?_ _ _ ?_
      · rw [← hsymm, bvec_zero_of_ge (lt_irrefl _), map_zero]
      · rw [← hsymm, bvec_zero_of_ge (lt_irrefl _), map_zero]
      · have := hgetle c; have := min_le_left (lk.getD c 0) (lk.getD c' 0); omega
    have := hinterp G hG V W ρV ρW β halt hβ r (by omega) ⟨V₀, hV₀dim, hV₀iso⟩
      (insert h (M : Set G)) (hgen h hhM) (by
        rintro s (rfl | hs)
        · exact hCondh
        · exact hCondM s hs)
    exact hkey this
  · -- type (K): an invariant flag member of dimension r is isotropic
    obtain ⟨U, hUdim, hUinv, hUkill⟩ := exists_flag hG ρV r hrd
    apply hkey
    refine ⟨U, hUdim, hUinv, fun x hx y hy => ?_⟩
    have hmem : ∀ x ∈ U, eV x ∈ LinearMap.ker ((jordanUnip lam - 1) ^ r) := by
      intro x hx
      rw [LinearMap.mem_ker, hsub1, ← transport_pow (ρV h) eV heV, hUkill h x hx, map_zero]
    have := hK _ hEA _ (hmem x hx) _ (hmem y hy)
    rw [transB_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at this
    exact eW.map_eq_zero_iff.1 this
  · -- type (E): propagation
    obtain ⟨h8, h7⟩ := typeE_ranks hlam hE
    have hconj : ∀ k, ((ρV h - 1) ^ k) = eV.symm.toLinearMap ∘ₗ
        (jnil (starts lam) lam.sum ^ k) ∘ₗ eV.toLinearMap := by
      intro k; ext v
      apply eV.injective
      simp [transport_pow (ρV h) eV heV]
    apply propagation (ρV h) (by rw [hconj, h8]; simp) ?_ V₀ ?_ (hspan h hhM) (hcap h hhM)
    · rw [hconj, LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range eV),
        ← h7]
      exact LinearEquiv.finrank_map_eq eV.symm _
    · intro x hx
      rw [← map_pow]; exact hV₀M _ (hpow7 h) x hx
  · -- type (L): the count
    obtain ⟨U, hU, hUinv, hUiso⟩ := typeL_closes_gen hG ρV ρW β halt hβ h lam mu hL eV heV eW heW
    exact hkey ⟨U, by rw [hU, hms]; omega, hUinv, hUiso⟩

end K7
