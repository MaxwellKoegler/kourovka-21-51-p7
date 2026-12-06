import Base.Greedy
/-!
# Layer 1c: invariant flags (F1), the vanishing lemma, the propagation lemma (abstract form)
-/
open Module

namespace K7

variable {G : Type*} [Group G]

/-! ### fixed vectors modulo an invariant subspace, invariant flags -/

/-- a vector outside an invariant proper subspace `U`, fixed modulo `U` -/
lemma exists_fixed_mod [Finite G] (hG : IsPGroup 7 G) {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (ρ : Representation F G V) (U : Submodule F V)
    (hinv : ∀ g, ∀ x ∈ U, ρ g x ∈ U) (hlt : finrank F U < finrank F V) :
    ∃ x, x ∉ U ∧ ∀ g, ρ g x - x ∈ U := by
  let ρQ := ρ.quotient U (fun g x hx => hinv g x hx)
  have hQ := Submodule.finrank_quotient_add_finrank U
  haveI : Nontrivial (V ⧸ U) := Module.nontrivial_of_finrank_pos (R := F) (by omega)
  obtain ⟨q, hq0, hqfix⟩ := exists_fixed_ne_zero hG ρQ
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective U q
  refine ⟨y, fun h => hq0 ((Submodule.Quotient.mk_eq_zero U).2 h), fun g => ?_⟩
  have h1 := hqfix g
  simp only [ρQ, Representation.quotient_apply, Submodule.mapQ_apply] at h1
  exact (Submodule.Quotient.eq U).1 h1

/-- (F1) invariant flags: for every `k ≤ dim V` an invariant `k`-subspace killed by all
`(ρ g - 1)^k`. -/
theorem exists_flag [Finite G] (hG : IsPGroup 7 G) {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (ρ : Representation F G V) :
    ∀ k ≤ finrank F V, ∃ U : Submodule F V, finrank F U = k ∧ (∀ g, ∀ x ∈ U, ρ g x ∈ U) ∧
      ∀ g, ∀ x ∈ U, ((ρ g - 1) ^ k) x = 0 := by
  intro k
  induction k with
  | zero => intro _; refine ⟨⊥, finrank_bot F V, fun g x hx => ?_, fun g x hx => ?_⟩
            · rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero]
            · rw [Submodule.mem_bot] at hx; simp [hx]
  | succ k ih =>
    intro hk
    obtain ⟨U, hU, hinv, hkill⟩ := ih (by omega)
    obtain ⟨x, hxU, hfix⟩ := exists_fixed_mod hG ρ U hinv (by omega)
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
      have : ρ g x = (ρ g x - x) + x := by abel
      rw [this, smul_add, ← add_assoc]
      exact add_mem (add_mem (Submodule.mem_sup_left (hinv g u hu)) (Submodule.mem_sup_left
        (U.smul_mem c (hfix g)))) (Submodule.mem_sup_right (Submodule.smul_mem _ c
        (Submodule.mem_span_singleton_self x)))
    · intro g z hz
      obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 hz
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
      have e1 : ((ρ g - 1) ^ (k + 1)) u = 0 := by
        rw [pow_succ', Module.End.mul_apply, hkill g u hu, map_zero]
      have e2 : ((ρ g - 1) ^ (k + 1)) x = 0 := by
        rw [pow_succ, Module.End.mul_apply]
        have : (ρ g - 1) x = ρ g x - x := by simp
        rw [this, hkill g _ (hfix g)]
      rw [map_add, map_smul, e1, e2, smul_zero, add_zero]

/-! ### the vanishing lemma -/

section vanishing

variable {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

/-- `Φ ↦ Φ(D·, ·)` -/
def opD (D : Module.End F V) : Module.End F (V →ₗ[F] V →ₗ[F] W) where
  toFun Φ := Φ ∘ₗ D
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `Φ ↦ S ∘ Φ(·, T·)` -/
def opR (T : Module.End F V) (S : Module.End F W) : Module.End F (V →ₗ[F] V →ₗ[F] W) where
  toFun Φ := (Φ.compl₂ T).compr₂ S
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

lemma opD_pow (D : Module.End F V) (i : ℕ) (Φ : V →ₗ[F] V →ₗ[F] W) (x y : V) :
    ((opD D) ^ i) Φ x y = Φ ((D ^ i) x) y := by
  induction i generalizing Φ with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply]; rfl

lemma opR_pow (T : Module.End F V) (S : Module.End F W) (k : ℕ) (Φ : V →ₗ[F] V →ₗ[F] W)
    (x y : V) : ((opR T S) ^ k) Φ x y = (S ^ k) (Φ x ((T ^ k) y)) := by
  induction k generalizing Φ with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, ih, pow_succ, pow_succ', Module.End.mul_apply,
      Module.End.mul_apply]; rfl

lemma opD_opR_comm (D T : Module.End F V) (S : Module.End F W) :
    Commute (opD (W := W) D) (opR T S) := by
  ext Φ x y; rfl

lemma opR_opR_comm {T T' : Module.End F V} {S S' : Module.End F W} (hT : Commute T T')
    (hS : Commute S S') : Commute (opR T S) (opR T' S') := by
  ext Φ x y
  simp only [Module.End.mul_apply]
  show S (S' (Φ x (T' (T y)))) = S' (S (Φ x (T (T' y))))
  rw [← Module.End.mul_apply T' T, ← hT.eq, Module.End.mul_apply, ← Module.End.mul_apply S S',
    hS.eq, Module.End.mul_apply]

/-- **Vanishing lemma.** `h` acts by `hV` on `V` (inverse `hinv`) and `hW` on `W`, `β` alternating
and equivariant, `D = hV - 1`, `E = hW - 1`, `E^m = 0`. If `D^a x₀ = 0`, `D^b y₀ = 0` and
`i + j ≥ min(a, b) + m - 1`, then `β(D^i x₀, D^j y₀) = 0`. -/
theorem vanishing (β : V →ₗ[F] V →ₗ[F] W) (halt : ∀ x, β x x = 0)
    (hV hinv : Module.End F V) (hW : Module.End F W) (h1 : hV * hinv = 1) (h2 : hinv * hV = 1)
    (hβ : ∀ x y, β (hV x) (hV y) = hW (β x y)) (m : ℕ) (hE : (hW - 1) ^ m = 0)
    (x₀ y₀ : V) (a b : ℕ) (ha : ((hV - 1) ^ a) x₀ = 0) (hb : ((hV - 1) ^ b) y₀ = 0)
    (i j : ℕ) (hij : min a b + m ≤ i + j + 1) :
    β (((hV - 1) ^ i) x₀) (((hV - 1) ^ j) y₀) = 0 := by
  set D := hV - 1
  set E := hW - 1
  -- one-sided version
  have one : ∀ (x y : V) (b i j : ℕ), (D ^ b) y = 0 → b + m ≤ i + j + 1 →
      β ((D ^ i) x) ((D ^ j) y) = 0 := by
    intro x y b i j hb hij
    set A := opR (W := W) hinv E
    set B := opR (W := W) (hinv - 1) 1
    have hAB : Commute A B := opR_opR_comm (Commute.sub_right (Commute.refl _) (Commute.one_right _))
      (Commute.one_right _)
    have hDA : Commute (opD (W := W) D) (A + B) :=
      Commute.add_right (opD_opR_comm _ _ _) (opD_opR_comm _ _ _)
    -- β(Dx, y) = E β(x, hinv y) + β(x, (hinv - 1) y)
    have step : opD D β = (A + B) β := by
      ext x y
      show β (D x) y = E (β x (hinv y)) + β x ((hinv - 1) y)
      have hy : y = hV (hinv y) := by rw [← Module.End.mul_apply, h1, Module.End.one_apply]
      have : β (hV x) y = hW (β x (hinv y)) := by conv_lhs => rw [hy]
                                                  exact hβ _ _
      simp only [D, E, LinearMap.sub_apply, Module.End.one_apply, map_sub, LinearMap.sub_apply]
      rw [this]
      conv_lhs => rw [show β x y = β x (hinv y) - (β x (hinv y) - β x y) by abel]
      abel
    have powi : ∀ i, (opD D ^ i) β = ((A + B) ^ i) β := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [pow_succ, Module.End.mul_apply, step, ← Module.End.mul_apply, (hDA.pow_left i).eq,
          Module.End.mul_apply, ih, ← Module.End.mul_apply, ← pow_succ']
    have hβi := congrArg (fun Φ => Φ x ((D ^ j) y)) (powi i)
    simp only [opD_pow] at hβi
    rw [hβi, hAB.add_pow', LinearMap.sum_apply, LinearMap.sum_apply, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, Module.End.mul_apply,
      opR_pow, opR_pow]
    by_cases he : m ≤ p.1
    · have : E ^ p.1 = 0 := by
        rw [show p.1 = m + (p.1 - m) by omega, pow_add, hE, zero_mul]
      rw [this, LinearMap.zero_apply, smul_zero]
    · -- (hinv - 1)^k D^j y = 0 as k + j ≥ b
      have hcomm : Commute hinv D := by
        show Commute hinv (hV - 1)
        refine Commute.sub_right ?_ (Commute.one_right _)
        show hinv * hV = hV * hinv; rw [h1, h2]
      have hk : hinv - 1 = -(hinv * D) := by
        simp only [D, mul_sub, h2, mul_one]; abel
      have hzero : (D ^ (p.2 + j)) y = 0 := by
        rw [show p.2 + j = (p.2 + j - b) + b by omega, pow_add, Module.End.mul_apply, hb, map_zero]
      have : ((hinv - 1) ^ p.2) ((hinv ^ p.1) ((D ^ j) y)) = 0 := by
        have hop : (hinv - 1) ^ p.2 * (hinv ^ p.1 * D ^ j) =
            (-1) ^ p.2 * (hinv ^ p.2 * (hinv ^ p.1 * D ^ (p.2 + j))) := by
          rw [hk, neg_pow, hcomm.mul_pow]
          simp only [mul_assoc]
          rw [← mul_assoc (D ^ p.2) (hinv ^ p.1), ← (hcomm.pow_pow p.1 p.2).eq, mul_assoc, ← pow_add]
        have := congrArg (fun T => T y) hop
        simp only [Module.End.mul_apply] at this
        rw [this, hzero]; simp
      rw [this, map_zero, map_zero, map_zero, smul_zero]
  rcases le_total a b with hab | hab
  · -- use `a` with the roles exchanged
    rw [alt_antisymm' β halt, one _ _ a j i ha (by omega), neg_zero]
  · exact one _ _ b i j hb (by omega)

end vanishing

/-! ### the propagation lemma (abstract form) -/

/-- **Propagation lemma**, linear-algebra core. `h` unipotent on `V` with `D = h - 1`,
`D^8 = 0` and `rank D^7 = 1`; `V₀` with `h^7 V₀ ⊆ V₀`, `V = Σ_{i<7} h^i V₀`, `⋂_{i<7} h^i V₀ = 0`.
Contradiction. -/
theorem propagation {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (h : Module.End F V) (h8 : (h - 1) ^ 8 = 0)
    (h7 : finrank F (LinearMap.range ((h - 1) ^ 7)) = 1)
    (V₀ : Submodule F V) (hV₀ : ∀ x ∈ V₀, (h ^ 7) x ∈ V₀)
    (hspan : (⨆ i : Fin 7, V₀.map (h ^ (i : ℕ))) = ⊤)
    (hcap : (⨅ i : Fin 7, V₀.map (h ^ (i : ℕ))) = ⊥) : False := by
  set D := h - 1
  -- h^7 = 1 + D^7 in characteristic 7
  have hpow : h ^ 7 = 1 + D ^ 7 := by
    have hp : ((Polynomial.X + 1 : Polynomial F) ^ 7) = Polynomial.X ^ 7 + 1 := by
      rw [add_pow_expChar, one_pow]
    have := congrArg (Polynomial.aeval D) hp
    simp only [map_pow, map_add, Polynomial.aeval_X, map_one] at this
    have hD : D + 1 = h := by simp [D]
    rw [hD] at this; rw [this, add_comm]
  have hDV₀ : ∀ x ∈ V₀, (D ^ 7) x ∈ V₀ := by
    intro x hx
    have := V₀.sub_mem (hV₀ x hx) hx
    rwa [hpow, LinearMap.add_apply, Module.End.one_apply, add_sub_cancel_left] at this
  have hcommD : Commute h D := Commute.sub_right (Commute.refl _) (Commute.one_right _)
  by_cases hz : ∀ x ∈ V₀, (D ^ 7) x = 0
  · -- then D^7 = 0 on all h^i V₀, hence everywhere
    have : LinearMap.range (D ^ 7) = ⊥ := by
      rw [eq_bot_iff, LinearMap.range_le_iff_comap, ← top_le_iff, ← hspan, iSup_le_iff]
      intro i
      rintro _ ⟨x, hx, rfl⟩
      simp only [Submodule.mem_comap, Submodule.mem_bot]
      rw [← Module.End.mul_apply, ← ((hcommD.pow_pow (i : ℕ) 7).eq), Module.End.mul_apply, hz x hx,
        map_zero]
    rw [this, finrank_bot] at h7; exact absurd h7 (by norm_num)
  · push_neg at hz
    obtain ⟨x, hx, hne⟩ := hz
    set y := (D ^ 7) x
    have hyV₀ : y ∈ V₀ := hDV₀ x hx
    -- y is h-fixed: D y = D^8 x = 0
    have hDy : D y = 0 := by
      rw [← Module.End.mul_apply, ← pow_succ', h8, LinearMap.zero_apply]
    have hhy : h y = y := by
      have : h = D + 1 := by simp [D]
      rw [this, LinearMap.add_apply, hDy, zero_add, Module.End.one_apply]
    have hhiy : ∀ i : ℕ, (h ^ i) y = y := by
      intro i; induction i with
      | zero => simp
      | succ i ih => rw [pow_succ, Module.End.mul_apply, hhy, ih]
    -- y lies in every h^i V₀: y = h^i (h^(7·?)...) — use h^i (y) = y with y ∈ V₀
    have hmem : y ∈ ⨅ i : Fin 7, V₀.map (h ^ (i : ℕ)) := by
      rw [Submodule.mem_iInf]; intro i
      exact ⟨y, hyV₀, hhiy i⟩
    rw [hcap, Submodule.mem_bot] at hmem
    exact hne hmem

end K7
