import Base.Orbit
/-!
# Lemma X3 of the paper

`S = F^4`, `u_S = J₄`, `C = F^2`, `u_C ∈ {J₂, I₂}`; `u` acts on `Hom(S,C)` by
`φ ↦ u_C φ u_S^{-1}` (here `u_S^{-1} = u_S^6`, as `u_S^7 = 1`). For a good plane `S₀` and a
3-dimensional `T₀ ⊆ Hom(S/S₀, C)`, with `T_i = u^i T₀` and `𝒱 = Σ T_i`, every alternating
`α : 𝒱 × 𝒱 → S` with the Jacobi identity and `α(T_i,T_i) = 0` has image in a line.
Proof: reduce to the orbit representatives (`orbit_sound`) by an equivariance argument, then the
Jacobi-system checker (twisted by `g⁻¹`).
-/
open KChk Module

namespace K7

abbrev Hom42 := (Fin 4 → F) →ₗ[F] (Fin 2 → F)

instance : FiniteDimensional F Hom42 := Module.Finite.linearMap F F (Fin 4 → F) (Fin 2 → F)

/-- `J₄` -/
def uS : Module.End F (Fin 4 → F) := junip (starts [4]) 4

/-- `φ ↦ u_C^i ∘ φ ∘ u_S^{6i}` -/
def conjHom (uC : Module.End F (Fin 2 → F)) (i : ℕ) : Hom42 →ₗ[F] Hom42 where
  toFun φ := (uC ^ i) ∘ₗ φ ∘ₗ (uS ^ (6 * i))
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- `Hom(S/P, C)` -/
def annSub (P : Submodule F (Fin 4 → F)) : Submodule F Hom42 where
  carrier := {φ | ∀ x ∈ P, φ x = 0}
  add_mem' ha hb x hx := by simp [ha x hx, hb x hx]
  zero_mem' _ _ := rfl
  smul_mem' c φ hφ x hx := by simp [hφ x hx]

lemma finrank_annSub (P : Submodule F (Fin 4 → F)) (hP : finrank F P = 2) :
    finrank F (annSub P) = 4 := by
  let ρ : Hom42 →ₗ[F] (P →ₗ[F] (Fin 2 → F)) := LinearMap.lcomp F (Fin 2 → F) P.subtype
  have hker : LinearMap.ker ρ = annSub P := by
    ext φ
    simp only [LinearMap.mem_ker, ρ]
    constructor
    · intro h x hx
      have := LinearMap.congr_fun h ⟨x, hx⟩
      simpa using this
    · intro h; ext ⟨x, hx⟩ : 1; simpa using h x hx
  have hsurj : Function.Surjective ρ := by
    intro f
    obtain ⟨g, hg⟩ := LinearMap.exists_extend f
    exact ⟨g, hg⟩
  have := LinearMap.finrank_range_add_finrank_ker ρ
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, hker, Module.finrank_linearMap,
    Module.finrank_linearMap, hP] at this
  simp at this
  omega

lemma E_apply (c s : ℕ) (x : Fin (c * s) → F) (v : Fin s → F) (a : Fin c) :
    E c s x v a = ∑ b : Fin s, x ⟨a * s + b, idx_lt a b⟩ * v b := by
  simp only [E, LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.toLin'_apply, Matrix.mulVec,
    dotProduct]
  rfl

lemma E_injective (c s : ℕ) : Function.Injective (E c s) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  funext idx
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · exact absurd idx.2 (by simp [h])
    · exact h
  have ha : (idx : ℕ) / s < c := (Nat.div_lt_iff_lt_mul hs).2 idx.2
  have hb : (idx : ℕ) % s < s := Nat.mod_lt _ hs
  have := congrFun (LinearMap.congr_fun hx (Pi.single ⟨_, hb⟩ 1)) ⟨_, ha⟩
  rw [E_apply] at this
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, LinearMap.zero_apply, Pi.zero_apply] at this
  convert this using 2
  ext; simp [Nat.div_add_mod']

lemma g'_comm {g g' : Module.End F (Fin 4 → F)} (hc : g ∘ₗ uS = uS ∘ₗ g) (h1 : g' ∘ₗ g = 1)
    (h2 : g ∘ₗ g' = 1) : g' ∘ₗ uS = uS ∘ₗ g' := by
  calc g' ∘ₗ uS = g' ∘ₗ uS ∘ₗ (g ∘ₗ g') := by rw [h2]; rfl
    _ = g' ∘ₗ (g ∘ₗ uS) ∘ₗ g' := by rw [hc]; rfl
    _ = (g' ∘ₗ g) ∘ₗ uS ∘ₗ g' := rfl
    _ = uS ∘ₗ g' := by rw [h1]; rfl

/-- coordinates `c ↦ Σ c_j H_j` on the span of the rows `H` (flat `2×4` matrices) -/
def combL (H : List (List ℕ)) : (Fin 4 → F) →ₗ[F] (Fin 8 → F) where
  toFun c := ∑ j : Fin H.length, xe c j • ev 8 (H.get j)
  map_add' a b := by simp [xe_add, add_smul, Finset.sum_add_distrib]
  map_smul' r a := by simp [xe_smul, mul_smul, Finset.smul_sum]

lemma combL_apply (H : List (List ℕ)) (c : Fin 4 → F) :
    combL H c = ∑ j : Fin H.length, xe c j • ev 8 (H.get j) := rfl

noncomputable def PhiL (H : List (List ℕ)) : (Fin 4 → F) →ₗ[F] Hom42 := E 2 4 ∘ₗ combL H

lemma PhiL_apply (H : List (List ℕ)) (c : Fin 4 → F) : PhiL H c = E 2 4 (combL H c) := rfl

lemma PhiL_injective (H : List (List ℕ)) (hH4 : H.length = 4) {hps : List ℕ}
    (hPiv : Piv 8 H hps) : Function.Injective (PhiL H) := by
  intro a b hab
  have h1 := E_injective 2 4 hab
  have hli := hPiv.linearIndependent
  have h2 : ∀ j : Fin H.length, xe a j = xe b j := by
    have := (Fintype.linearIndependent_iff.1 hli) (fun j => xe a j - xe b j) (by
      simp only [sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.2 h1)
    intro j; exact sub_eq_zero.1 (this j)
  funext t
  have := h2 ⟨t, by rw [hH4]; exact t.2⟩
  simpa [xe, t.2] using this

lemma PhiL_range_le (H R : List (List ℕ))
    (hk : ∀ h ∈ H, ∀ r ∈ R, E 2 4 (ev 8 h) (ev 4 r) = 0) :
    LinearMap.range (PhiL H) ≤ annSub (spanL 4 R) := by
  rintro _ ⟨c, rfl⟩ x hx
  have : spanL 4 R ≤ LinearMap.ker (PhiL H c) := by
    rw [spanL, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, PhiL_apply, combL_apply, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, LinearMap.smul_apply, hk _ (List.get_mem _ _) _ (List.get_mem _ _), smul_zero]
  exact LinearMap.mem_ker.1 (this hx)

lemma PhiL_range (H R : List (List ℕ)) (hH4 : H.length = 4) {hps : List ℕ} (hPiv : Piv 8 H hps)
    (hk : ∀ h ∈ H, ∀ r ∈ R, E 2 4 (ev 8 h) (ev 4 r) = 0) (hR : finrank F (spanL 4 R) = 2) :
    LinearMap.range (PhiL H) = annSub (spanL 4 R) := by
  apply Submodule.eq_of_le_of_finrank_eq (PhiL_range_le H R hk)
  rw [LinearMap.finrank_range_of_inj (PhiL_injective H hH4 hPiv), finrank_annSub _ hR,
    Module.finrank_fin_fun]

/-- **Lemma X3**, given the two finite checks. -/
theorem lemma_X3_of (hx : x3Check () = true) (ho : orbitCheck () = true)
    (S₀ : Submodule F (Fin 4 → F)) (hS₀ : GoodPlane uS S₀)
    (lamC : List ℕ) (hl : lamC ∈ [[2], [1, 1]])
    (T₀ : Submodule F Hom42) (hT₀ : ∀ φ ∈ T₀, ∀ x ∈ S₀, φ x = 0) (hdim : finrank F T₀ = 3)
    (α : ↥(⨆ i : Fin 7, T₀.map (conjHom (junip (starts lamC) 2) i)) →ₗ[F]
      ↥(⨆ i : Fin 7, T₀.map (conjHom (junip (starts lamC) 2) i)) →ₗ[F] (Fin 4 → F))
    (halt : ∀ x, α x x = 0)
    (hjac : ∀ x y z : ↥(⨆ i : Fin 7, T₀.map (conjHom (junip (starts lamC) 2) i)),
      (x : Hom42) (α y z) + (y : Hom42) (α z x) + (z : Hom42) (α x y) = 0)
    (hiso : ∀ i : Fin 7, ∀ x y : ↥(⨆ i : Fin 7, T₀.map (conjHom (junip (starts lamC) 2) i)),
      (x : Hom42) ∈ T₀.map (conjHom (junip (starts lamC) 2) i) →
      (y : Hom42) ∈ T₀.map (conjHom (junip (starts lamC) 2) i) → α x y = 0) :
    ∃ w : Fin 4 → F, ∀ x y, α x y ∈ F ∙ w := by
  classical
  obtain ⟨k, hk, g, g', hcomm, hg'g, hgg', hS₀eq⟩ := (orbit_sound ho).2 S₀ hS₀
  have hRmem : (planeReps ()).getD k ([], []) ∈ planeReps () := by
    rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
  have hxR := List.all_eq_true.1 hx _ hRmem
  clear hx ho hRmem
  generalize (planeReps ()).getD k ([], []) = R at hxR hS₀eq
  simp only [Bool.and_eq_true] at hxR
  obtain ⟨hann, hlam⟩ := hxR
  generalize (annGen R.1).1 = H at hann hlam
  simp only [annOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hann
  obtain ⟨⟨hH4, hHp⟩, hHk⟩ := hann
  have hPiv := pivoted_sound hHp
  -- coordinates on `Hom(S/R, C)`
  have hPhiInj := PhiL_injective H hH4 hPiv
  have hgg'v : ∀ v, g (g' v) = v := fun v => LinearMap.congr_fun hgg' v
  have hg'gv : ∀ v, g' (g v) = v := fun v => LinearMap.congr_fun hg'g v
  have hgInj : Function.Injective g := fun a b h => by
    have := congrArg g' h; rwa [hg'gv, hg'gv] at this
  have hRP : finrank F (spanL 4 R.1) = 2 := by
    rw [← finrank_map_inj g hgInj, ← hS₀eq]; exact hS₀.1
  -- the range of `(PhiL H)` is `Hom(S/R, C)`
  have hrange : LinearMap.range (PhiL H) = annSub (spanL 4 R.1) :=
    PhiL_range H R.1 hH4 hPiv (fun h hh r hr => by
      have := (isZero_iff 2 _).1 (hHk h hh r hr)
      rwa [ev_mvL] at this) hRP
  -- move `T₀` to the representative
  have hpc : ∀ φ : Hom42, precompL g' (precompL g φ) = φ := by
    intro φ; ext v; simp [precompL, hgg'v]
  set T₀' := T₀.map (precompL (c := 2) g)
  have hpcInj : Function.Injective (precompL (c := 2) g) := fun a b h => by
    have := congrArg (precompL g') h; rwa [hpc, hpc] at this
  have hT₀'le : T₀' ≤ annSub (spanL 4 R.1) := by
    rintro _ ⟨φ, hφ, rfl⟩ x hx
    show φ (g x) = 0
    exact hT₀ φ hφ _ (hS₀eq ▸ Submodule.mem_map_of_mem hx)
  have hT₀'dim : finrank F T₀' = 3 := by
    rw [← hdim]; exact (Submodule.equivMapOfInjective _ hpcInj T₀).finrank_eq.symm
  set W := T₀'.comap (PhiL H)
  have hWmap : W.map (PhiL H) = T₀' := Submodule.map_comap_eq_of_le (hrange ▸ hT₀'le)
  have hWdim : finrank F W = 3 := by
    rw [← hT₀'dim, ← hWmap]; exact (Submodule.equivMapOfInjective _ hPhiInj W).finrank_eq
  obtain ⟨fl, hfl, hnorm, hWfl⟩ := hyper_list W (by rw [hWdim])
  have hQ := List.all_eq_true.1 (List.all_eq_true.1 hlam lamC hl) fl hfl
  rw [hnorm] at hQ
  simp only [Bool.not_true, Bool.false_or] at hQ
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hQ
  obtain ⟨hker, hjc, hW1⟩ := hQ
  have hWK : W = spanL 4 (kernelGen 4 [fl]).K := by
    ext c; rw [hWfl, ← ker_span_iff hker]; simp
  clear hker hlam
  generalize (kernelGen 4 [fl]).K = Kf at hWK hjc hW1
  generalize jacGen 4 2 (x3Gens lamC H Kf) (grpsOf 7 Kf.length) = cert at hjc hW1
  have hT₀eq : T₀ = (spanL 4 Kf).map (precompL g' ∘ₗ (PhiL H)) := by
    have : T₀ = T₀'.map (precompL g') := by
      rw [← Submodule.map_comp]
      have : precompL (c := 2) g' ∘ₗ precompL g = LinearMap.id := LinearMap.ext hpc
      rw [this, Submodule.map_id]
    rw [this, ← hWmap, hWK, ← Submodule.map_comp]
  have hcommg' : ∀ n : ℕ, g' ∘ₗ (uS ^ n) = (uS ^ n) ∘ₗ g' := by
    have hc : Commute g' uS := g'_comm hcomm hg'g hgg'
    intro n; exact (hc.pow_right n).eq
  have hV : ∀ i : Fin 7, T₀.map (conjHom (junip (starts lamC) 2) i) =
      (spanL 4 Kf).map (precompL g' ∘ₗ (conjHom (junip (starts lamC) 2) i ∘ₗ (PhiL H))) := by
    intro i
    rw [hT₀eq, ← Submodule.map_comp]
    refine congrArg (fun f => Submodule.map f (spanL 4 Kf)) ?_
    refine LinearMap.ext fun c => LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply, conjHom, precompL, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← LinearMap.comp_apply g' (uS ^ (6 * (i : ℕ))), hcommg', LinearMap.comp_apply]
  have hg : ∀ i < 7, ∀ j < Kf.length, evH 2 4 (x3Gen lamC H i (Kf.getD j [])) =
      (conjHom (junip (starts lamC) 2) i ∘ₗ (PhiL H)) (ev 4 (Kf.getD j [])) := by
    intro i _ j _
    have huC : evH 2 2 (uCm lamC) = junip (starts lamC) 2 :=
      evH_matOfFn _ _ (fun v => ev_hL _ _ v)
    have huS : evH 4 4 uSm = uS := evH_matOfFn _ _ (fun v => ev_hL _ _ v)
    rw [x3Gen, evH_matMul, evH_matMul, evH_powL, evH_powL, huC, huS]
    simp only [conjHom, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, PhiL_apply]
    congr 2
    show E 2 4 (ev 8 (lincomb (Kf.getD j []) H)) = E 2 4 (combL H _)
    congr 1
    rw [ev_lincomb]
    rw [combL_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    have ht : (t : ℕ) < 4 := hH4 ▸ t.2
    simp [xe, ht, ev]
  have hsol := jac_config_tw (s := 4) (c := 2) (d := 4) (m := 7) Kf (x3Gen lamC H)
    (fun i => conjHom (junip (starts lamC) 2) i ∘ₗ (PhiL H)) hg g' hjc
    (fun i => T₀.map (conjHom (junip (starts lamC) 2) i)) hV α halt hjac hiso
  rcases hW' : cert.W with _ | ⟨w0, _ | ⟨w1, t⟩⟩
  · refine ⟨0, fun x y => ?_⟩
    have := hsol x y
    rw [hW', spanL_nil, Submodule.mem_bot] at this
    rw [← hgg'v (α x y), this, map_zero]; exact zero_mem _
  · refine ⟨g (ev 4 w0), fun x y => ?_⟩
    have := hsol x y
    rw [hW', spanL, Submodule.mem_span_range_iff_exists_fun] at this
    obtain ⟨a, ha⟩ := this
    rw [← hgg'v (α x y), ← ha, Submodule.mem_span_singleton]
    refine ⟨a ⟨0, by simp⟩, ?_⟩
    simp [Fin.sum_univ_one]
  · rw [hW'] at hW1; simp at hW1

end K7

namespace K7

/-- `J₄^7 = 1` over `F_7`, so `u_S^6 = u_S^{-1}`: the action `φ ↦ u_C^i φ u_S^{6i}` used in
`lemma_X3` is the paper's `φ ↦ u_C φ u_S^{-1}` iterated. -/
lemma uS_pow_seven : uS ^ 7 = 1 := by
  have hN : jnil (starts [4]) 4 ^ 4 = 0 := jnil_pow_d _ 4 (by simp [starts, startsAux])
  have hk : ∀ k, 4 ≤ k → jnil (starts [4]) 4 ^ k = 0 := fun k hk => by
    rw [show k = 4 + (k - 4) by omega, pow_add, hN, zero_mul]
  have hc : ∀ n : ℕ, (n : F) = 0 → (n : Module.End F (Fin 4 → F)) = 0 := by
    intro n hn
    rw [← map_natCast (algebraMap F (Module.End F (Fin 4 → F))), hn, map_zero]
  unfold uS junip
  rw [(Commute.one_left _).add_pow]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, one_pow, one_mul, zero_add,
    hk 7 (by norm_num), hk 6 (by norm_num), hk 5 (by norm_num), hk 4 le_rfl, zero_mul,
    Nat.reduceSub, pow_zero, pow_one, Nat.choose_self]
  have e3 : ((Nat.choose 7 4 : ℕ) : Module.End F (Fin 4 → F)) = 0 := hc _ (by decide)
  have e2 : ((Nat.choose 7 5 : ℕ) : Module.End F (Fin 4 → F)) = 0 := hc _ (by decide)
  have e1 : ((Nat.choose 7 6 : ℕ) : Module.End F (Fin 4 → F)) = 0 := hc _ (by decide)
  rw [e1, e2, e3]
  simp

lemma uS_pow_six_mul : uS ^ 6 * uS = 1 := by rw [← pow_succ, uS_pow_seven]

end K7
