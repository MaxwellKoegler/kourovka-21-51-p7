import Mathlib
/-!
# (F3′): exponent 7 for products of normal elementary abelian subgroups of small class

The paper uses (F3) (regular `p`-groups) only for `Q = B₀ ⋯ B₆`, the product of the `B_i`, which
are elementary abelian and normal in `Q`, with `Q` of class `≤ 5`; the consequence used is that
`Q` has exponent 7. We prove this directly (class `≤ 6` suffices):

*Key step.* If `A` is abelian of exponent 7, normalised by `Q`, `a ∈ A`, and `r ∈ Q` has `r^7 = 1`,
then `(a r)^7 = ∏_{i<7} σ^i(a)` with `σ = (r · r⁻¹)` acting on `A`; in `A` (written additively)
`Σ_{i<7} σ^i = (σ − 1)^6 + 7·(σ − 2σ² + 3σ³ − 2σ⁴ + σ⁵)`, and `(σ − 1)^6 a` is the iterated
commutator `⁅r, ⁅r, …, a⁆⁆ ∈ γ₇(Q) = 1`.
-/
open Subgroup
open scoped commutatorElement

namespace K7.Grp

variable {G : Type*} [Group G]

theorem pow_seven_mul {Q A : Subgroup G} (hAQ : A ≤ Q) (hn : ∀ q ∈ Q, ∀ a ∈ A, q * a * q⁻¹ ∈ A)
    (hab : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x) (h7 : ∀ x ∈ A, x ^ 7 = 1)
    (hcl : Q.lowerCentralSeries 6 = ⊥) {a r : G} (ha : a ∈ A) (hr : r ∈ Q) (hr7 : r ^ 7 = 1) :
    (a * r) ^ 7 = 1 := by
  letI : CommGroup A :=
    { (inferInstance : Group A) with mul_comm := fun x y => Subtype.ext (hab x x.2 y y.2) }
  let σ : A →* A :=
    { toFun := fun x => ⟨r * x * r⁻¹, hn r hr x x.2⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by ext; simp only [Subgroup.coe_mul]; group }
  have hσ : ∀ (n : ℕ) (x : A), ((σ^[n] x : A) : G) = r ^ n * x * r⁻¹ ^ n := by
    intro n; induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply']
      show r * ((σ^[n] x : A) : G) * r⁻¹ = _
      rw [ih]; group
  -- `(a r)^n = (∏_{i<n} σ^i a) · r^n`
  have hprod : ∀ n : ℕ, (a * r) ^ n = ((∏ i ∈ Finset.range n, σ^[i] ⟨a, ha⟩ : A) : G) * r ^ n := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, Finset.prod_range_succ, Subgroup.coe_mul, hσ]
      simp only
      group
  -- additive picture
  let τ : Module.End ℤ (Additive A) := (MonoidHom.toAdditive σ).toIntLinearMap
  have hτ : ∀ x : A, τ (Additive.ofMul x) = Additive.ofMul (σ x) := fun x => rfl
  have hτpow : ∀ (n : ℕ) (x : A), (τ ^ n) (Additive.ofMul x) = Additive.ofMul (σ^[n] x) := by
    intro n x
    rw [Module.End.pow_apply]
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hτ, Function.iterate_succ_apply']
  have hpoly : (∑ i ∈ Finset.range 7, (Polynomial.X : Polynomial ℤ) ^ i) =
      (Polynomial.X - 1) ^ 6 + 7 * (Polynomial.X - 2 * Polynomial.X ^ 2 + 3 * Polynomial.X ^ 3
        - 2 * Polynomial.X ^ 4 + Polynomial.X ^ 5) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring
  have hE := congrArg (Polynomial.aeval τ) hpoly
  simp only [map_sum, map_pow, map_add, map_sub, map_mul, map_one, Polynomial.aeval_X,
    map_ofNat] at hE
  have hv := LinearMap.congr_fun hE (Additive.ofMul ⟨a, ha⟩)
  -- the multiple of 7 vanishes
  have h7v : ∀ y : Additive A, (7 : Module.End ℤ (Additive A)) y = 0 := by
    intro y
    rw [show (7 : Module.End ℤ (Additive A)) = ((7 : ℕ) : Module.End ℤ (Additive A)) from
      (Nat.cast_ofNat).symm, Module.End.natCast_apply]
    have : Additive.toMul y ^ 7 = 1 := Subtype.ext (by simpa using h7 _ (Additive.toMul y).2)
    rw [show y = Additive.ofMul (Additive.toMul y) from rfl, ← ofMul_pow, this, ofMul_one]
  -- `(τ - 1)^k a` is an iterated commutator in `γ_{k+1}(Q)`
  have hcomm : ∀ k : ℕ, ∃ c : A, ((τ - 1) ^ k) (Additive.ofMul ⟨a, ha⟩) = Additive.ofMul c ∧
      (c : G) ∈ Q.lowerCentralSeries k := by
    intro k; induction k with
    | zero => exact ⟨⟨a, ha⟩, rfl, hAQ ha⟩
    | succ k ih =>
      obtain ⟨c, hc, hcQ⟩ := ih
      refine ⟨σ c * c⁻¹, ?_, ?_⟩
      · rw [pow_succ', Module.End.mul_apply, hc, LinearMap.sub_apply, hτ, Module.End.one_apply,
          ofMul_mul, ofMul_inv, sub_eq_add_neg]
      · have : ((σ c * c⁻¹ : A) : G) = ⁅r, (c : G)⁆ := by
          rw [commutatorElement_def]
          show r * (c : G) * r⁻¹ * (c : G)⁻¹ = _
          rfl
        rw [this, lowerCentralSeries_succ, commutator_comm]
        exact commutator_mem_commutator hr hcQ
  obtain ⟨c, hc, hcQ⟩ := hcomm 6
  rw [hcl, mem_bot] at hcQ
  have hc1 : c = 1 := Subtype.ext hcQ
  rw [LinearMap.add_apply, hc, hc1, ofMul_one, zero_add, Module.End.mul_apply, h7v] at hv
  rw [LinearMap.sum_apply] at hv
  simp only [hτpow] at hv
  have hP : (∏ i ∈ Finset.range 7, σ^[i] ⟨a, ha⟩ : A) = 1 := by
    apply Additive.ofMul.injective
    rw [ofMul_prod, hv, ofMul_one]
  rw [hprod, hP, Subgroup.coe_one, one_mul, hr7]

lemma mem_sup_decomp {Q A R : Subgroup G} (hRQ : R ≤ Q)
    (hn : ∀ q ∈ Q, ∀ a ∈ A, q * a * q⁻¹ ∈ A) {x : G} (hx : x ∈ A ⊔ R) :
    ∃ a ∈ A, ∃ r ∈ R, x = a * r := by
  rw [← closure_eq A, ← closure_eq R, ← Subgroup.closure_union] at hx
  induction hx using closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact ⟨x, hx, 1, one_mem _, by simp⟩
    · exact ⟨1, one_mem _, x, hx, by simp⟩
  | one => exact ⟨1, one_mem _, 1, one_mem _, by simp⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨a, ha, r, hr, rfl⟩ := ihx
    obtain ⟨a', ha', r', hr', rfl⟩ := ihy
    exact ⟨a * (r * a' * r⁻¹), mul_mem ha (hn r (hRQ hr) a' ha'), r * r', mul_mem hr hr',
      by group⟩
  | inv x _ ih =>
    obtain ⟨a, ha, r, hr, rfl⟩ := ih
    refine ⟨r⁻¹ * a⁻¹ * r⁻¹⁻¹, hn _ (hRQ (inv_mem hr)) _ (inv_mem ha), r⁻¹, inv_mem hr, by group⟩

/-- **(F3′)**: a product of subgroups `B_i` (`i ∈ s`), each abelian of exponent 7 and normalised
by `Q ⊇ B_i`, has exponent 7 when `Q` has class `≤ 6` (`γ₇(Q) = 1`). -/
theorem exponent_seven {ι : Type*} {Q : Subgroup G} (B : ι → Subgroup G) (hBQ : ∀ i, B i ≤ Q)
    (hn : ∀ i, ∀ q ∈ Q, ∀ b ∈ B i, q * b * q⁻¹ ∈ B i)
    (hab : ∀ i, ∀ x ∈ B i, ∀ y ∈ B i, x * y = y * x) (h7 : ∀ i, ∀ x ∈ B i, x ^ 7 = 1)
    (hcl : Q.lowerCentralSeries 6 = ⊥) (s : Finset ι) :
    ∀ x ∈ ⨆ i ∈ s, B i, x ^ 7 = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro x hx
    simp only [Finset.notMem_empty, iSup_false, iSup_bot, mem_bot] at hx
    rw [hx, one_pow]
  | insert j s _ ih =>
    intro x hx
    rw [Finset.iSup_insert] at hx
    have hRQ : (⨆ i ∈ s, B i) ≤ Q := iSup₂_le fun i _ => hBQ i
    obtain ⟨a, ha, r, hr, rfl⟩ := mem_sup_decomp hRQ (hn j) hx
    exact pow_seven_mul (hBQ j) (hn j) (hab j) (h7 j) hcl ha (hRQ hr) (ih r hr)

end K7.Grp
