import Base.Group.Class5
/-!
# Proposition n7class4 (§8.2): `Q` does not have class 4

Linear core (`conic_mem`): if `u` is a linear map of an `F_7`-space with `(u - 1)^3 = 0`, `W` a
subspace and `u^a x, u^b x, u^c x ∈ W` for three distinct `a, b, c < 7`, then `x ∈ W`
(`u^m x = x + m·Nx + C(m,2)·N²x`, and the vectors `(1, m, C(m,2))` for three distinct `m` span
`F³` — the conic lemma's determinant). Applied to the Frattini quotient `E = A/ZA^7`
(`|E| ≤ 7^3`, so `(u - 1)^3 = 0` for the unipotent `u` induced by `g⁻¹`), this replaces the
paper's case analysis of §6.2–6.3 (orbit of `S̄_0`, `dim S̄_i ≤ 1`, the two cases of the conic
lemma) by one uniform statement: every element of a triple intersection `S̄_a ∩ S̄_b ∩ S̄_c`
lies in `S̄_0`, so `S̄ = S̄_0`, against properness.
-/
open Subgroup Kourovka Module
open scoped commutatorElement

namespace K7.Grp

/-- the solvability fact behind the conic lemma: for distinct `a, b, c < 7` the system
`α + β + γ = 1`, `αa + βb + γc = 0`, `αC(a,2) + βC(b,2) + γC(c,2) = 0` is solvable in `F_7` -/
theorem conic_solve : ∀ a b c : Fin 7, a ≠ b → b ≠ c → a ≠ c →
    ∃ α β γ : ZMod 7, α + β + γ = 1 ∧
      α * ((a : ℕ) : ZMod 7) + β * ((b : ℕ) : ZMod 7) + γ * ((c : ℕ) : ZMod 7) = 0 ∧
      α * (((a : ℕ).choose 2 : ℕ) : ZMod 7) + β * (((b : ℕ).choose 2 : ℕ) : ZMod 7) +
        γ * (((c : ℕ).choose 2 : ℕ) : ZMod 7) = 0 := by
  decide +kernel

section Lin

variable {V : Type*} [AddCommGroup V] [Module (ZMod 7) V]

lemma upow_apply (u : V →ₗ[ZMod 7] V) (hN : (u - 1) ^ 3 = 0) (x : V) (m : ℕ) :
    (u ^ m) x = x + (m : ZMod 7) • (u - 1) x + ((m.choose 2 : ℕ) : ZMod 7) • ((u - 1) ^ 2 : Module.End (ZMod 7) V) x := by
  have hu : ∀ y, u y = y + (u - 1) y := fun y => by simp
  have h3 : ((u - 1) ^ 3 : Module.End (ZMod 7) V) x = 0 := by rw [hN]; rfl
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, ih, hu, map_add, map_add, map_smul, map_smul]
    have e2 : (u - 1) ((u - 1) x) = ((u - 1) ^ 2 : Module.End (ZMod 7) V) x := by rw [pow_two]; rfl
    have e3 : (u - 1) (((u - 1) ^ 2 : Module.End (ZMod 7) V) x) = 0 := by rw [← h3, pow_succ']; rfl
    rw [e2, e3, Nat.choose_succ_succ', Nat.choose_one_right]
    push_cast
    module

/-- **conic lemma, membership form** -/
theorem conic_mem (u : V →ₗ[ZMod 7] V) (hN : (u - 1) ^ 3 = 0) (W : Submodule (ZMod 7) V) (x : V)
    (a b c : Fin 7) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (ha : (u ^ (a : ℕ)) x ∈ W)
    (hb : (u ^ (b : ℕ)) x ∈ W) (hc : (u ^ (c : ℕ)) x ∈ W) : x ∈ W := by
  obtain ⟨α, β, γ, h1, h2, h3⟩ := conic_solve a b c hab hbc hac
  have : x = α • (u ^ (a : ℕ)) x + β • (u ^ (b : ℕ)) x + γ • (u ^ (c : ℕ)) x := by
    rw [upow_apply u hN, upow_apply u hN, upow_apply u hN]
    set y := (u - 1) x
    set z := ((u - 1) ^ 2 : Module.End (ZMod 7) V) x
    have : α • (x + ((a : ℕ) : ZMod 7) • y + (((a : ℕ).choose 2 : ℕ) : ZMod 7) • z) +
        β • (x + ((b : ℕ) : ZMod 7) • y + (((b : ℕ).choose 2 : ℕ) : ZMod 7) • z) +
        γ • (x + ((c : ℕ) : ZMod 7) • y + (((c : ℕ).choose 2 : ℕ) : ZMod 7) • z) =
        (α + β + γ) • x + (α * ((a : ℕ) : ZMod 7) + β * ((b : ℕ) : ZMod 7) +
          γ * ((c : ℕ) : ZMod 7)) • y + (α * (((a : ℕ).choose 2 : ℕ) : ZMod 7) +
          β * (((b : ℕ).choose 2 : ℕ) : ZMod 7) + γ * (((c : ℕ).choose 2 : ℕ) : ZMod 7)) • z := by
      module
    rw [this, h1, h2, h3]; simp
  rw [this]
  exact add_mem (add_mem (W.smul_mem _ ha) (W.smul_mem _ hb)) (W.smul_mem _ hc)

end Lin

lemma nil3 {V : Type*} [AddCommGroup V] [Module (ZMod 7) V] [FiniteDimensional (ZMod 7) V]
    (hd : finrank (ZMod 7) V ≤ 3) (u : Module.End (ZMod 7) V) (n : ℕ) (hu : u ^ (7 ^ n) = 1) :
    (u - 1) ^ 3 = 0 := by
  rcases subsingleton_or_nontrivial V with hs | hs
  · ext x; exact Subsingleton.elim _ _
  · haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    haveI : CharP (Module.End (ZMod 7) V) 7 :=
      charP_of_injective_algebraMap (algebraMap (ZMod 7) _).injective 7
    have hnil : IsNilpotent (u - 1) := ⟨7 ^ n, by
      rw [sub_pow_char_pow_of_commute (p := 7) (n := n) (Commute.one_right u), hu, one_pow, sub_self]⟩
    have hcp := hnil.charpoly_eq_X_pow_finrank
    have := LinearMap.aeval_self_charpoly (u - 1)
    rw [hcp, map_pow, Polynomial.aeval_X] at this
    exact pow_eq_zero_of_le hd this

variable {P : Type*} [Group P] [Finite P]

/-- **Frattini quotient + conic lemma** (§6.2–6.3 in the form used for n7class4): let `A` be
abelian, normalised by `g`, `Z ≤ A`, `Z ≤ B₀`, `|A : Z| ≤ 7^3`, and `A` generated modulo `Z` by
elements `t` with `g^{-a} t g^a ∈ B₀` for three distinct `a < 7`. Then `A ≤ B₀`. -/
theorem le_of_triple (hP : IsPGroup 7 P) {A Z B₀ : Subgroup P} (g : P)
    (hAab : IsAbelianSubgroup A) (hAg : ∀ x ∈ A, g⁻¹ * x * g ∈ A) (hZA : Z ≤ A)
    (hZg : ∀ x ∈ Z, g⁻¹ * x * g ∈ Z) (hZB : Z ≤ B₀)
    (hcard : Nat.card A ≤ 7 ^ 3 * Nat.card Z)
    (T : Set P) (hTA : T ⊆ A) (hgen : A ≤ closure T ⊔ Z)
    (htri : ∀ t ∈ T, ∃ a b c : Fin 7, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      (g ^ (a : ℕ))⁻¹ * t * g ^ (a : ℕ) ∈ B₀ ∧ (g ^ (b : ℕ))⁻¹ * t * g ^ (b : ℕ) ∈ B₀ ∧
        (g ^ (c : ℕ))⁻¹ * t * g ^ (c : ℕ) ∈ B₀) :
    A ≤ B₀ := by
  classical
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  letI : CommGroup A :=
    { (inferInstance : Group A) with mul_comm := fun a b => Subtype.ext (hAab a a.2 b b.2) }
  have hPA : IsPGroup 7 A := hP.to_subgroup A
  set Φ : Subgroup A := Z.subgroupOf A ⊔ (powMonoidHom (α := A) 7).range with hΦ
  -- the conjugation `a ↦ g⁻¹ a g` on `A`
  let ψ : A →* A :=
    { toFun := fun a => ⟨g⁻¹ * a * g, hAg a a.2⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp only [Subgroup.coe_mul]; group }
  have hψ : ∀ a : A, ((ψ a : A) : P) = g⁻¹ * a * g := fun a => rfl
  have hΦψ : Φ ≤ Φ.comap ψ := by
    refine sup_le (fun a ha => ?_) ?_
    · exact mem_comap.2 (mem_sup_left (mem_subgroupOf.2 (hZg _ (mem_subgroupOf.1 ha))))
    · rintro _ ⟨b, rfl⟩
      exact mem_comap.2 (mem_sup_right ⟨ψ b, by simp [map_pow]⟩)
  set E := A ⧸ Φ
  set mk : A →* E := QuotientGroup.mk' Φ
  have hmk : Function.Surjective mk := QuotientGroup.mk'_surjective Φ
  set uE : E →* E := QuotientGroup.map Φ Φ ψ hΦψ
  have huE : ∀ a, uE (mk a) = mk (ψ a) := fun a => rfl
  -- `V = E` additively, an `F_7`-space
  have h7 : ∀ v : Additive E, 7 • v = 0 := by
    intro v
    obtain ⟨a, ha⟩ := hmk (Additive.toMul v)
    have h1 : mk (a ^ 7) = 1 := by
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact mem_sup_right (MonoidHom.mem_range.2 ⟨a, rfl⟩)
    change Additive.ofMul ((Additive.toMul v) ^ 7) = 0
    rw [← ha, ← map_pow, h1]; rfl
  letI : Module (ZMod 7) (Additive E) := AddCommGroup.zmodModule h7
  haveI : Finite (Additive E) := by unfold E; infer_instance
  haveI : FiniteDimensional (ZMod 7) (Additive E) := Module.Finite.of_finite
  let u : Module.End (ZMod 7) (Additive E) :=
    AddMonoidHom.toZModLinearMap 7 (MonoidHom.toAdditive uE)
  have hu : ∀ a, u (Additive.ofMul (mk a)) = Additive.ofMul (mk (ψ a)) := fun a => rfl
  have hun : ∀ (n : ℕ) (a : A) (h : (g ^ n)⁻¹ * a * g ^ n ∈ A),
      (u ^ n) (Additive.ofMul (mk a)) = Additive.ofMul (mk ⟨_, h⟩) := by
    intro n
    induction n with
    | zero => intro a h; simp
    | succ n ih =>
      intro a h
      rw [pow_succ, Module.End.mul_apply, hu]
      have h' : (g ^ n)⁻¹ * (ψ a : P) * g ^ n ∈ A := by
        rw [hψ, show (g ^ n)⁻¹ * (g⁻¹ * a * g) * g ^ n = (g ^ (n + 1))⁻¹ * a * g ^ (n + 1) by
          rw [pow_succ']; group]
        exact h
      rw [ih _ h']
      congr 3
      simp only [hψ]
      rw [pow_succ']; group
  -- `u` is unipotent, and `(u - 1)^3 = 0` as `|E| ≤ 7^3`
  have hcardE : Nat.card (Additive E) ≤ 7 ^ 3 := by
    have e1 : Nat.card A = Nat.card E * Nat.card Φ := card_eq_card_quotient_mul_card_subgroup Φ
    have e2 : Nat.card Z ≤ Nat.card Φ := by
      have : Nat.card (Z.subgroupOf A) = Nat.card Z :=
        Nat.card_congr (subgroupOfEquivOfLe hZA).toEquiv
      rw [← this]; exact card_le_of_le le_sup_left
    have hZp : 0 < Nat.card Z := Nat.card_pos
    have : Nat.card E * Nat.card Z ≤ 7 ^ 3 * Nat.card Z := by
      calc Nat.card E * Nat.card Z ≤ Nat.card E * Nat.card Φ := Nat.mul_le_mul_left _ e2
        _ = Nat.card A := e1.symm
        _ ≤ _ := hcard
    exact Nat.le_of_mul_le_mul_right this hZp
  have hd : finrank (ZMod 7) (Additive E) ≤ 3 := by
    have := Module.natCard_eq_pow_finrank (K := ZMod 7) (V := Additive E)
    rw [Nat.card_zmod] at this
    rw [this] at hcardE
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 hcardE
  obtain ⟨k, hk⟩ := hP.exists_card_eq
  have hupow : u ^ (7 ^ k) = 1 := by
    ext v
    obtain ⟨a, ha⟩ := hmk (Additive.toMul v)
    have hv : v = Additive.ofMul (mk a) := by rw [ha]; rfl
    have hgk : g ^ (7 ^ k) = 1 := by rw [← hk]; exact pow_card_eq_one'
    have h1 : (g ^ (7 ^ k))⁻¹ * a * g ^ (7 ^ k) ∈ A := by rw [hgk]; simp
    rw [hv, hun _ a h1]
    simp only [Module.End.one_apply]
    rw [show (⟨(g ^ 7 ^ k)⁻¹ * ↑a * g ^ 7 ^ k, h1⟩ : A) = a from Subtype.ext (by simp [hgk])]
  have hN := nil3 hd u k hupow
  -- the subspace `W` = image of `A ∩ B₀`
  let WA : AddSubgroup (Additive E) :=
    { carrier := {v | ∃ a : A, (a : P) ∈ B₀ ∧ Additive.ofMul (mk a) = v}
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a * b, mul_mem ha hb, by rw [map_mul]; rfl⟩
      zero_mem' := ⟨1, one_mem _, by rw [map_one]; rfl⟩
      neg_mem' := by
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨a⁻¹, inv_mem ha, by rw [map_inv]; rfl⟩ }
  let W : Submodule (ZMod 7) (Additive E) := AddSubgroup.toZModSubmodule 7 WA
  have hconj : ∀ (n : ℕ), ∀ x ∈ A, (g ^ n)⁻¹ * x * g ^ n ∈ A := by
    intro n
    induction n with
    | zero => intro x hx; simpa using hx
    | succ n ih =>
      intro x hx
      have := hAg _ (ih x hx)
      rwa [show g⁻¹ * ((g ^ n)⁻¹ * x * g ^ n) * g = (g ^ (n + 1))⁻¹ * x * g ^ (n + 1) by
        rw [pow_succ]; group] at this
  -- every generator `t` lies in `(A ∩ B₀)Φ`
  have hT : ∀ t (ht : t ∈ T), Additive.ofMul (mk ⟨t, hTA ht⟩) ∈ W := by
    intro t ht
    obtain ⟨a, b, c, hab, hbc, hac, ha, hb, hc⟩ := htri t ht
    have mem : ∀ n : ℕ, (g ^ n)⁻¹ * t * g ^ n ∈ B₀ →
        (u ^ n) (Additive.ofMul (mk ⟨t, hTA ht⟩)) ∈ W := by
      intro n hn
      have h1 : (g ^ n)⁻¹ * t * g ^ n ∈ A := hconj n t (hTA ht)
      rw [hun n _ h1]
      exact ⟨⟨_, h1⟩, hn, rfl⟩
    exact conic_mem u hN W _ a b c hab hbc hac (mem a ha) (mem b hb) (mem c hc)
  -- hence `(A ∩ B₀) Φ = A`, and by Frattini `A ∩ B₀ = A`
  set H : Subgroup A := B₀.subgroupOf A
  have hHΦ : H ⊔ (powMonoidHom (α := A) 7).range = ⊤ := by
    have hΦH : H ⊔ Φ = H ⊔ (powMonoidHom (α := A) 7).range := by
      apply le_antisymm
      · refine sup_le le_sup_left (sup_le ?_ le_sup_right)
        intro z hz
        exact mem_sup_left (mem_subgroupOf.2 (hZB (mem_subgroupOf.1 hz)))
      · exact sup_le_sup_left le_sup_right _
    rw [← hΦH, eq_top_iff]
    -- `A ≤ (H ⊔ Φ).map A.subtype` via the generators
    have hmemT : ∀ x (hx : x ∈ A), (∃ a : A, (a : P) ∈ B₀ ∧ mk a = mk ⟨x, hx⟩) →
        (⟨x, hx⟩ : A) ∈ H ⊔ Φ := by
      rintro x hx ⟨a, ha, hax⟩
      rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at hax
      have : (⟨x, hx⟩ : A) = a * (a⁻¹ * ⟨x, hx⟩) := by group
      rw [this]
      exact mul_mem (mem_sup_left (mem_subgroupOf.2 ha)) (mem_sup_right hax)
    have hle : closure T ⊔ Z ≤ (H ⊔ Φ).map A.subtype := by
      refine sup_le ((closure_le _).2 fun t ht => ?_) (fun z hz => ?_)
      · obtain ⟨a, ha, hav⟩ := (AddSubgroup.mem_toZModSubmodule 7).1 (hT t ht)
        exact ⟨⟨t, hTA ht⟩, hmemT t (hTA ht) ⟨a, ha, by
          have := congrArg Additive.toMul hav; simpa using this⟩, rfl⟩
      · exact ⟨⟨z, hZA hz⟩, mem_sup_right (mem_sup_left (mem_subgroupOf.2 hz)), rfl⟩
    intro a _
    obtain ⟨a', ha', h⟩ := hle (hgen a.2)
    rwa [show a' = a from Subtype.ext h] at ha'
  have hH := frattini_ab hPA hHΦ
  intro x hx
  have : (⟨x, hx⟩ : A) ∈ H := hH ▸ mem_top _
  exact mem_subgroupOf.1 this

/-- elements of `γ_{k+1}(Q)` with `γ_{k+2}(Q) = 1` are central -/
lemma central_of_lcs {Q : Subgroup P} {k : ℕ} (h : Q.lowerCentralSeries (k + 1) = ⊥) {x : P}
    (hx : x ∈ Q.lowerCentralSeries k) : ∀ q ∈ Q, x * q = q * x := by
  intro q hq
  have := commutator_mem_commutator hx hq
  rw [← lowerCentralSeries_succ, h, mem_bot, commutatorElement_eq_one_iff_mul_comm] at this
  exact this

/-- **Proposition n7class4**: for a minimal configuration (n = 7) with `Z(Q) ≤ B` and class
`≤ 4`, the class is `≤ 3`. -/
theorem class4_7 (hP : IsPGroup 7 P) {e : Bool} (c : Config P e 7) (hm : c.IsMinimal)
    (hno : ∀ K : Subgroup P, K.Normal → Adm e K → Nat.card K ≠ 7 ^ 7) (hZB : c.ZQ ≤ c.B)
    (h4 : c.Q.lowerCentralSeries 4 = ⊥) : c.Q.lowerCentralSeries 3 = ⊥ := by
  classical
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  haveI := c.Q_normal
  obtain ⟨-, hZL⟩ := Config.ZQ_eq_L7 hP c hno hZB
  have hZ : ∀ z ∈ c.ZQ, ∀ q ∈ c.Q, z * q = q * z := fun z hz => (c.mem_ZQ.1 hz).2
  have hZQ : c.ZQ ≤ c.Q := inf_le_right
  have hZab : IsAbelianSubgroup c.ZQ := fun x hx y hy => hZ x hx y (hZQ hy)
  have hZQc : ⁅c.ZQ, c.Q⁆ = ⊥ := by
    rw [eq_bot_iff, commutator_le]
    intro z hz q hq
    rw [mem_bot, commutatorElement_eq_one_iff_mul_comm]; exact hZ z hz q hq
  by_contra hne
  have h3Z : c.Q.lowerCentralSeries 3 ≤ c.ZQ := fun x hx =>
    c.mem_ZQ.2 ⟨lcs_le_Q _ 3 hx, central_of_lcs h4 hx⟩
  have h5 : c.Q.lowerCentralSeries 5 = ⊥ :=
    eq_bot_iff.2 (h4 ▸ lowerCentralSeries_antitone _ (by norm_num))
  have h3ab : IsAbelianSubgroup (c.Q.lowerCentralSeries 2) := by
    intro x hx y hy
    have h := commutator_lcs_le c.Q 2 2 (commutator_mem_commutator hx hy)
    rw [show 2 + 2 + 1 = 5 by rfl, h5, mem_bot, commutatorElement_eq_one_iff_mul_comm] at h
    exact h
  set A := c.Q.lowerCentralSeries 2 ⊔ c.ZQ with hA
  have hAab : IsAbelianSubgroup A :=
    sup_abelian h3ab hZab (fun x hx z hz => (hZ z hz x (lcs_le_Q _ 2 hx)).symm)
  have hAQ : A ≤ c.Q := sup_le (lcs_le_Q _ 2) hZQ
  have hAadm : Adm e A := Config.adm_le_Q hP c hno hAQ hAab
  have hcommA : ⁅A, c.Q⁆ = c.Q.lowerCentralSeries 3 := by
    rw [hA, commutator_sup_right, hZQc, sup_bot_eq, ← lowerCentralSeries_succ]
  have hA6 : Nat.card A ≤ 7 ^ 6 := card_le_of_no hP (k := 6) hno hAadm
  -- if `A` is central in `Q`, then `γ₄ = 1`
  have hAcen : (∀ a ∈ A, ∀ q ∈ c.Q, a * q = q * a) → False := by
    intro hcen
    apply hne
    rw [lowerCentralSeries_succ, eq_bot_iff, commutator_le]
    intro a ha q hq
    rw [mem_bot, commutatorElement_eq_one_iff_mul_comm]
    exact hcen a (mem_sup_left ha) q hq
  -- Lemma 61: `|A| ≠ 7^6`
  have hA5 : Nat.card A ≤ 7 ^ 5 := by
    obtain ⟨a, ha⟩ := (hP.to_subgroup A).exists_card_eq
    rw [ha] at hA6 ⊢
    have ha6 := (Nat.pow_le_pow_iff_right (by norm_num)).1 hA6
    refine Nat.pow_le_pow_right (by norm_num) ?_
    by_contra hlt
    have hAc : Nat.card A = 7 ^ 6 := by rw [ha, show a = 6 by omega]
    have hT1 := Config.T1_7 hP c hno hAadm hAc hAQ
    have h1A : c.Q.lowerCentralSeries 1 ≤ A := by
      intro x hx
      rw [← hT1]
      refine mem_inf.2 ⟨mem_centralizer_iff.2 fun y hy => ?_, lcs_le_Q _ 1 hx⟩
      have hyA : A ≤ centralizer {x} := by
        refine sup_le (fun y hy => ?_) (fun z hz => ?_)
        · rw [mem_centralizer_singleton_iff]
          have h := commutator_lcs_le c.Q 1 2 (commutator_mem_commutator hx hy)
          rw [show 1 + 2 + 1 = 4 by rfl, h4, mem_bot, commutatorElement_eq_one_iff_mul_comm] at h
          exact h.symm
        · rw [mem_centralizer_singleton_iff]; exact hZ z hz x (lcs_le_Q _ 1 hx)
      exact mem_centralizer_singleton_iff.1 (hyA hy)
    have h23 : c.Q.lowerCentralSeries 2 ≤ c.Q.lowerCentralSeries 3 := by
      calc c.Q.lowerCentralSeries 2 = ⁅c.Q.lowerCentralSeries 1, c.Q⁆ := rfl
        _ ≤ ⁅A, c.Q⁆ := commutator_mono h1A le_rfl
        _ = _ := hcommA
    apply hne
    rw [eq_bot_iff, ← h4, lowerCentralSeries_succ]
    exact commutator_mono h23 le_rfl
  -- `Z` is not cyclic (Corollary `cyclic`), so `|Z| ≥ 49`
  have hZ49 : 49 ≤ Nat.card c.ZQ := by
    obtain ⟨z, hz⟩ := (hP.to_subgroup c.ZQ).exists_card_eq
    rw [hz]
    by_contra hlt
    have hcyc : IsCyclic c.ZQ := by
      have hz1 : z ≤ 1 := by
        by_contra h
        exact hlt (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 2 ≤ z)))
      rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl
      · rw [pow_zero] at hz
        haveI : Subsingleton c.ZQ := (Nat.card_eq_one_iff_unique.1 hz).1
        exact isCyclic_of_subsingleton
      · exact isCyclic_of_prime_card (by rw [hz, pow_one])
    have hle : ⁅A, c.Q⁆ ≤ c.ZQ := hcommA ▸ h3Z
    haveI : IsCyclic ↥(⁅A, c.Q⁆ : Subgroup P) :=
      isCyclic_of_injective (inclusion hle) (inclusion_injective hle)
    exact hAcen (Config.cyclic7 hP c hm hno hAab hAQ (fun x hx q hq => hZ x (hle hx) q hq))
  -- the Frattini-quotient/conic argument: `A ≤ B`
  set X : Set P := ⋃ i, (c.Bi i : Set P)
  have hQX : c.Q = closure X := iSup_eq_closure _
  have hF2 : c.Q.lowerCentralSeries 2 ≤ closure (leftComm X 2) ⊔ c.Q.lowerCentralSeries 3 := by
    haveI : (closure X).Normal := hQX ▸ c.Q_normal
    have := lcs_le_closure_leftComm X 2
    rwa [← hQX] at this
  set T : Set P := {y | y ∈ leftComm X 2 ∧ y ≠ 1}
  have hTA : T ⊆ A := by
    rintro y ⟨hy, -⟩
    have := leftComm_le X 2 hy
    rw [← hQX] at this
    exact mem_sup_left this
  have hgen : A ≤ closure T ⊔ c.ZQ := by
    refine sup_le (hF2.trans (sup_le ?_ (h3Z.trans le_sup_right))) le_sup_right
    refine (closure_le _).2 fun y hy => ?_
    by_cases h1 : y = 1
    · rw [h1]; exact one_mem _
    · exact mem_sup_left (subset_closure ⟨hy, h1⟩)
  have hAB : A ≤ c.B := by
    refine le_of_triple hP c.g hAab (fun x hx => ?_) le_sup_right (fun x hx => ?_) hZB
      (by nlinarith) T hTA hgen ?_
    · have := (inferInstance : A.Normal).conj_mem x hx c.g⁻¹
      rwa [inv_inv] at this
    · have := c.ZQ_normal.conj_mem x hx c.g⁻¹
      rwa [inv_inv] at this
    · rintro t ⟨ht, ht1⟩
      rcases leftComm_mem c.Bi_le_Q c.normBy c.Bi_abelian 2 t ht with h | ⟨J, hJ, htJ⟩
      · exact absurd h ht1
      obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 hJ
      have hv : ∀ i j : ZMod 7, i ≠ j → (⟨i.val, ZMod.val_lt i⟩ : Fin 7) ≠ ⟨j.val, ZMod.val_lt j⟩ :=
        fun i j hij h => hij (ZMod.val_injective _ (Fin.mk.inj h))
      refine ⟨⟨x.val, ZMod.val_lt x⟩, ⟨y.val, ZMod.val_lt y⟩, ⟨z.val, ZMod.val_lt z⟩,
        hv _ _ hxy, hv _ _ hyz, hv _ _ hxz, ?_, ?_, ?_⟩
      · exact (c.mem_Bi x t).1 (htJ x (by simp))
      · exact (c.mem_Bi y t).1 (htJ y (by simp))
      · exact (c.mem_Bi z t).1 (htJ z (by simp))
  -- then `A ≤ B_i` for all `i`, so `A ≤ L₇ = Z`
  apply hAcen
  intro a ha q hq
  have haZ : a ∈ c.ZQ := by
    rw [hZL]
    refine mem_Lr_seven.2 fun i => ?_
    rw [c.mem_Bi]
    apply hAB
    have := (inferInstance : A.Normal).conj_mem a ha (c.g ^ i.val)⁻¹
    rwa [inv_inv] at this
  exact hZ a haZ q hq

/-- what remains of `Class2Step7` (Prop n7class3): class `≤ 3` ⇒ class `≤ 2` -/
def Class3Step7 : Prop :=
  ∀ (P : Type) [Group P] [Finite P], IsPGroup 7 P → ∀ e : Bool,
    (∀ K : Subgroup P, K.Normal → Adm e K → Nat.card K ≠ 7 ^ 7) →
    ∀ c : Config P e 7, c.IsMinimal → c.ZQ ≤ c.B → c.Q.lowerCentralSeries 3 = ⊥ →
      c.Q.lowerCentralSeries 2 = ⊥

theorem class2Step7_of_class3 (h3 : Class3Step7) : Class2Step7 := by
  intro P _ _ hP e hno c hm hZB
  have h4 := class4_7 hP c hm hno hZB (class5_7 hP c hm hno hZB)
  have h2 := h3 P hP e hno c hm hZB h4
  intro x hx
  exact c.mem_ZQ.2 ⟨lcs_le_Q _ 1 hx, central_of_lcs h2 hx⟩

/-- **n = 7**, conditional only on Prop n7class3 (`Class3Step7`). -/
theorem n7_of_class3 (h3 : Class3Step7) : AssertionA 7 7 ∧ AssertionB 7 7 :=
  n7_of_class2 (class2Step7_of_class3 h3)

end K7.Grp
