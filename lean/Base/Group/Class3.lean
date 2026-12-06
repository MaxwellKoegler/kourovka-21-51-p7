import Base.Group.Class4
import Base.Class3Lin
/-!
# Proposition n7class3 (§8.4): a minimal configuration of class `≤ 3` has class `≤ 2`

Sections `A/N` of abelian normal subgroups (`Sec`) as `F_7`-spaces with the conjugation action;
the commutator maps `θ : Q → Hom(D/Z, γ₃)`, `β : Q × Q → D/Z` (`D = γ₂Z`); Hall–Witt in class 3;
the middle layer, elementarity, the counting; then `K7.C3.case_X12` / `K7.C3.case_X3`.
-/
open Subgroup Kourovka Module
open scoped commutatorElement

set_option linter.deprecated false
set_option linter.style.longLine false

namespace K7.Grp

/-- a section `A/N` (`A` abelian, `N ≤ A`, both normal, `A^7 ≤ N`) -/
structure Sec (P : Type*) [Group P] where
  A : Subgroup P
  N : Subgroup P
  An : A.Normal
  Nn : N.Normal
  NA : N ≤ A
  ab : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x
  h7 : ∀ x ∈ A, x ^ 7 ∈ N

namespace Sec

variable {P : Type*} [Group P] (X : Sec P)

instance Nt_normal : (X.N.subgroupOf X.A).Normal := by haveI := X.Nn; infer_instance

/-- `A/N`, multiplicative -/
def Tm : Type _ := ↥X.A ⧸ X.N.subgroupOf X.A

instance : Group X.Tm := QuotientGroup.Quotient.group _

/-- the quotient map -/
def qm : ↥X.A →* X.Tm := QuotientGroup.mk' _

lemma qm_surj : Function.Surjective X.qm := QuotientGroup.mk'_surjective _

lemma qm_eq_one {a : ↥X.A} : X.qm a = 1 ↔ (a : P) ∈ X.N := by
  change ((a : ↥X.A ⧸ X.N.subgroupOf X.A)) = 1 ↔ _
  rw [QuotientGroup.eq_one_iff, mem_subgroupOf]

lemma qm_eq_mk {a b : ↥X.A} : X.qm a = X.qm b ↔ (a : P)⁻¹ * b ∈ X.N := by
  change ((a : ↥X.A ⧸ X.N.subgroupOf X.A)) = (b : ↥X.A ⧸ X.N.subgroupOf X.A) ↔ _
  rw [QuotientGroup.eq, mem_subgroupOf]
  simp

instance : CommGroup X.Tm :=
  { (inferInstance : Group X.Tm) with
    mul_comm := by
      intro a b
      obtain ⟨x, rfl⟩ := X.qm_surj a
      obtain ⟨y, rfl⟩ := X.qm_surj b
      rw [← map_mul, ← map_mul]
      congr 1
      exact Subtype.ext (X.ab _ x.2 _ y.2) }

instance [Finite P] : Finite X.Tm := by unfold Tm; infer_instance

/-- `A/N`, additively -/
abbrev T : Type _ := Additive X.Tm

lemma nsmul7 (x : X.T) : 7 • x = 0 := by
  obtain ⟨q, hq⟩ := X.qm_surj (Additive.toMul x)
  change Additive.toMul (7 • x) = Additive.toMul 0
  rw [toMul_nsmul, ← hq, toMul_zero, ← map_pow, X.qm_eq_one]
  exact X.h7 _ q.2

instance : Module F X.T := AddCommGroup.zmodModule X.nsmul7

instance [Finite P] : FiniteDimensional F X.T := Module.Finite.of_finite

/-- the class of `a ∈ A` -/
def v (a : ↥X.A) : X.T := Additive.ofMul (X.qm a)

lemma v_surj (x : X.T) : ∃ a, X.v a = x := X.qm_surj (Additive.toMul x)

lemma v_mul (a b : ↥X.A) : X.v (a * b) = X.v a + X.v b := by simp [v, map_mul]

lemma v_inv (a : ↥X.A) : X.v a⁻¹ = - X.v a := by simp [v, map_inv]

lemma v_eq_zero {a : ↥X.A} : X.v a = 0 ↔ (a : P) ∈ X.N := by
  rw [← X.qm_eq_one]; exact ofMul_eq_zero

lemma v_eq_v {a b : ↥X.A} : X.v a = X.v b ↔ (a : P)⁻¹ * b ∈ X.N := by
  rw [← X.qm_eq_mk]; exact Additive.ofMul.injective.eq_iff

/-! ### the action of `P` -/

/-- conjugation by `p` on `A/N` -/
def actm (p : P) : X.Tm →* X.Tm := by
  haveI := X.An
  exact QuotientGroup.map _ _ (MulAut.conjNormal p : MulAut ↥X.A).toMonoidHom (by
    intro x hx
    rw [mem_comap, mem_subgroupOf] at *
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conjNormal_apply]
    exact X.Nn.conj_mem _ hx p)

lemma conj_memA (p : P) (a : ↥X.A) : p * (a : P) * p⁻¹ ∈ X.A := X.An.conj_mem _ a.2 p

/-- conjugation by `p` on `A/N`, as a linear map -/
def act (p : P) : X.T →ₗ[F] X.T :=
  AddMonoidHom.toZModLinearMap 7 (MonoidHom.toAdditive (X.actm p))

lemma act_v (p : P) (a : ↥X.A) : X.act p (X.v a) = X.v ⟨p * a * p⁻¹, X.conj_memA p a⟩ := rfl

lemma act_mul (p q : P) : X.act (p * q) = X.act p * X.act q := by
  ext x
  obtain ⟨a, rfl⟩ := X.v_surj x
  rw [Module.End.mul_apply, act_v, act_v, act_v]
  congr 2; simp only [mul_inv_rev]; group

lemma act_one : X.act 1 = 1 := by
  ext x
  obtain ⟨a, rfl⟩ := X.v_surj x
  rw [act_v, Module.End.one_apply]; congr 2; simp

lemma act_pow (p : P) (n : ℕ) : X.act (p ^ n) = X.act p ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, act_one]
  | succ n ih => rw [pow_succ, pow_succ, act_mul, ih]

lemma act_inv_mul (p : P) : X.act p⁻¹ * X.act p = 1 := by rw [← act_mul, inv_mul_cancel, act_one]

lemma act_mul_inv (p : P) : X.act p * X.act p⁻¹ = 1 := by rw [← act_mul, mul_inv_cancel, act_one]

/-! ### subgroups and subspaces -/

/-- the image of `H ∩ A` in `A/N` -/
def sub (H : Subgroup P) : Submodule F X.T :=
  AddSubgroup.toZModSubmodule 7 (Subgroup.toAddSubgroup ((H.subgroupOf X.A).map X.qm))

lemma mem_sub_iff {H : Subgroup P} {x : X.T} : x ∈ X.sub H ↔ ∃ a : ↥X.A, (a : P) ∈ H ∧ X.v a = x := by
  change Additive.toMul x ∈ (H.subgroupOf X.A).map X.qm ↔ _
  constructor
  · rintro ⟨a, ha, he⟩; exact ⟨a, ha, by
      change Additive.ofMul (X.qm a) = x; rw [he]; rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩

lemma v_eq_add {a b c : ↥X.A} (h : (a : P) = b * c) : X.v a = X.v b + X.v c := by
  rw [← X.v_mul]; congr 1; exact Subtype.ext h

lemma v_eq_of {a b : ↥X.A} (h : (a : P) = b) : X.v a = X.v b := by
  congr 1; exact Subtype.ext h

lemma v_mem_sub {H : Subgroup P} {a : ↥X.A} (ha : (a : P) ∈ H) : X.v a ∈ X.sub H :=
  X.mem_sub_iff.2 ⟨a, ha, rfl⟩

lemma mem_sub {H : Subgroup P} (hNH : X.N ≤ H) (a : ↥X.A) : X.v a ∈ X.sub H ↔ (a : P) ∈ H := by
  refine ⟨fun h => ?_, X.v_mem_sub⟩
  obtain ⟨b, hb, he⟩ := X.mem_sub_iff.1 h
  rw [X.v_eq_v] at he
  have : (a : P) = b * ((b : P)⁻¹ * a) := by group
  rw [this]; exact mul_mem hb (hNH he)

lemma map_act_sub (p : P) (H : Subgroup P) :
    (X.sub H).map (X.act p) = X.sub (H.map (MulAut.conj p).toMonoidHom) := by
  ext x
  constructor
  · rintro ⟨_, hy, rfl⟩
    obtain ⟨a, ha, rfl⟩ := X.mem_sub_iff.1 hy
    rw [act_v]
    exact X.v_mem_sub ⟨a, ha, rfl⟩
  · intro hx
    obtain ⟨a, ⟨b, hb, hba⟩, rfl⟩ := X.mem_sub_iff.1 hx
    have hbA : b ∈ X.A := by
      have := X.An.conj_mem _ a.2 p⁻¹
      rw [← hba] at this
      simpa [mul_assoc] using this
    refine ⟨X.v ⟨b, hbA⟩, X.v_mem_sub hb, ?_⟩
    rw [act_v]; congr 1; apply Subtype.ext; rw [← hba]; rfl

lemma card_Nt [Finite P] : Nat.card (X.N.subgroupOf X.A) = Nat.card X.N :=
  Nat.card_congr (subgroupOfEquivOfLe X.NA).toEquiv

lemma card_T [Finite P] : Nat.card X.T * Nat.card X.N = Nat.card X.A := by
  rw [← X.card_Nt]
  exact (card_eq_card_quotient_mul_card_subgroup _).symm

/-- `|H/N| · |N| = |H|` -/
lemma card_sub [Finite P] {H : Subgroup P} (hNH : X.N ≤ H) (hHA : H ≤ X.A) :
    Nat.card (X.sub H) * Nat.card X.N = Nat.card H := by
  set H' := H.subgroupOf X.A
  set S := H'.map X.qm
  have hS : Nat.card (X.sub H) = Nat.card S := rfl
  have hidx : S.index = H'.index := index_map_eq _ X.qm_surj (by
    intro x hx
    rw [MonoidHom.mem_ker, X.qm_eq_one] at hx
    exact mem_subgroupOf.2 (hNH hx))
  have h1 := S.card_mul_index
  have h2 := H'.card_mul_index
  have h3 := X.card_T
  have hH' : Nat.card H' = Nat.card H := Nat.card_congr (subgroupOfEquivOfLe hHA).toEquiv
  have hV : Nat.card X.T = Nat.card X.Tm := rfl
  rw [hidx] at h1
  rw [hH'] at h2
  have hpos : 0 < H'.index := Nat.pos_of_ne_zero (index_ne_zero_of_finite)
  rw [hS]
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [mul_right_comm, h1, h2, ← h3, hV]

lemma card_eq [Finite P] (W : Submodule F X.T) : Nat.card W = 7 ^ finrank F W := by
  rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_zmod]

lemma card_T_eq [Finite P] : Nat.card X.T = 7 ^ finrank F X.T := by
  have := Module.natCard_eq_pow_finrank (K := F) (V := X.T)
  rw [Nat.card_zmod] at this; exact this

/-- the subgroup of `A` over a subspace -/
def pull (W : Submodule F X.T) : Subgroup P :=
  ((Subgroup.toAddSubgroup.symm W.toAddSubgroup).comap X.qm).map X.A.subtype

lemma mem_pull {W : Submodule F X.T} (a : ↥X.A) : (a : P) ∈ X.pull W ↔ X.v a ∈ W := by
  constructor
  · rintro ⟨a', ha', he⟩
    have : a' = a := Subtype.ext he
    subst this; exact ha'
  · intro h; exact ⟨a, h, rfl⟩

lemma pull_le (W : Submodule F X.T) : X.pull W ≤ X.A := by
  rintro _ ⟨a, _, rfl⟩; exact a.2

/-- a subspace containing the images of a subgroup `K ≤ A` -/
lemma le_pull {W : Submodule F X.T} {K : Subgroup P} (hKA : K ≤ X.A)
    (hK : ∀ a : ↥X.A, (a : P) ∈ K → X.v a ∈ W) : K ≤ X.pull W :=
  fun x hx => (X.mem_pull ⟨x, hKA hx⟩).2 (hK _ hx)

end Sec

/-- **Hall–Witt** (Mathlib's convention `⁅a, b⁆ = a b a⁻¹ b⁻¹`) -/
lemma hall_witt {G : Type*} [Group G] (a b c : G) :
    (b⁻¹ * ⁅⁅a⁻¹, b⁆⁻¹, c⁻¹⁆ * b) * (c⁻¹ * ⁅⁅b⁻¹, c⁆⁻¹, a⁻¹⁆ * c) *
      (a⁻¹ * ⁅⁅c⁻¹, a⁆⁻¹, b⁻¹⁆ * a) = 1 := by
  simp only [commutatorElement_def]; group

/-- the class-three data: `Q`, `Z = Z(Q)`, `D ⊇ γ₂Z` abelian, `C ⊇ [D, Q]` central, with
`D^7 ≤ Z`, `C^7 = 1` (after the elementarity step) -/
structure C3Data (P : Type*) [Group P] where
  Q : Subgroup P
  Z : Subgroup P
  D : Subgroup P
  C : Subgroup P
  Qn : Q.Normal
  Zn : Z.Normal
  Dn : D.Normal
  Cn : C.Normal
  hZ : ∀ z ∈ Z, z ∈ Q ∧ ∀ q ∈ Q, z * q = q * z
  ZD : Z ≤ D
  DQ : D ≤ Q
  CZ : C ≤ Z
  Dab : ∀ x ∈ D, ∀ y ∈ D, x * y = y * x
  hDgen : D ≤ ⁅Q, Q⁆ ⊔ Z
  hγ : ∀ x ∈ Q, ∀ y ∈ Q, ⁅x, y⁆ ∈ D
  hDC : ∀ d ∈ D, ∀ q ∈ Q, ⁅d, q⁆ ∈ C
  hD7 : ∀ d ∈ D, d ^ 7 ∈ Z
  hC7 : ∀ c ∈ C, c ^ 7 = 1

namespace C3Data

variable {P : Type*} [Group P] (X : C3Data P)

lemma central {z q : P} (hz : z ∈ X.Z) (hq : q ∈ X.Q) : z * q = q * z := (X.hZ z hz).2 q hq

/-- `S = D/Z` -/
def SS : Sec P := ⟨X.D, X.Z, X.Dn, X.Zn, X.ZD, X.Dab, X.hD7⟩

/-- `C` -/
def CS : Sec P where
  A := X.C
  N := ⊥
  An := X.Cn
  Nn := inferInstance
  NA := bot_le
  ab := fun x hx y hy => X.central (X.CZ hx) (X.hZ y (X.CZ hy)).1
  h7 := fun x hx => by rw [X.hC7 x hx]; exact one_mem _

lemma DinQ {d : P} (hd : d ∈ X.D) : d ∈ X.Q := X.DQ hd

lemma comm_mul_left' {d d' q : P} (hd : d ∈ X.D) (hd' : d' ∈ X.D) (hq : q ∈ X.Q) :
    ⁅d * d', q⁆ = ⁅d', q⁆ * ⁅d, q⁆ := by
  have h1 : ⁅d * d', q⁆ = d * ⁅d', q⁆ * d⁻¹ * ⁅d, q⁆ := by
    simp only [commutatorElement_def]; group
  rw [h1, ← X.central (X.CZ (X.hDC _ hd' _ hq)) (X.DinQ hd), mul_inv_cancel_right]

lemma comm_mul_right' {d q q' : P} (hd : d ∈ X.D) (hq : q ∈ X.Q) (hq' : q' ∈ X.Q) :
    ⁅d, q * q'⁆ = ⁅d, q⁆ * ⁅d, q'⁆ := by
  have h1 : ⁅d, q * q'⁆ = ⁅d, q⁆ * (q * ⁅d, q'⁆ * q⁻¹) := by
    simp only [commutatorElement_def]; group
  rw [h1, ← X.central (X.CZ (X.hDC _ hd _ hq')) hq, mul_inv_cancel_right]

/-- `d ↦ [d, q]`, `D → C` -/
def cDC (q : ↥X.Q) : ↥X.SS.A →* ↥X.CS.A where
  toFun d := ⟨⁅(d : P), (q : P)⁆, X.hDC _ d.2 _ q.2⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' d d' := by
    apply Subtype.ext
    change ⁅(d : P) * d', (q : P)⁆ = ⁅(d : P), (q : P)⁆ * ⁅(d' : P), (q : P)⁆
    rw [X.comm_mul_left' d.2 d'.2 q.2]
    exact X.central (X.CZ (X.hDC _ d'.2 _ q.2)) (X.CZ (X.hDC _ d.2 _ q.2) |> fun h => (X.hZ _ h).1)

/-- `d ↦ [d, q]` on `D/Z` -/
def θm (q : ↥X.Q) : X.SS.Tm →* X.CS.Tm := by
  haveI := X.SS.Nt_normal
  exact QuotientGroup.lift _ (X.CS.qm.comp (X.cDC q)) (by
      intro z hz
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, X.CS.qm_eq_one]
      change ⁅(z : P), (q : P)⁆ ∈ (⊥ : Subgroup P)
      rw [mem_bot, commutatorElement_eq_one_iff_mul_comm]
      exact X.central (mem_subgroupOf.1 hz) q.2)

/-- `θ(q) : D/Z → C`, `θ(q)(dZ) = [d, q]` -/
def θ (q : ↥X.Q) : X.SS.T →ₗ[F] X.CS.T :=
  AddMonoidHom.toZModLinearMap 7 (MonoidHom.toAdditive (X.θm q))

lemma θ_v (q : ↥X.Q) (d : ↥X.SS.A) :
    X.θ q (X.SS.v d) = X.CS.v ⟨⁅(d : P), (q : P)⁆, X.hDC _ d.2 _ q.2⟩ := rfl

lemma CS_v_eq_zero {c : ↥X.CS.A} : X.CS.v c = 0 ↔ (c : P) = 1 := by
  rw [X.CS.v_eq_zero]; exact mem_bot

lemma CS_v_mul (c c' : ↥X.CS.A) : X.CS.v (c * c') = X.CS.v c + X.CS.v c' := X.CS.v_mul c c'

lemma θ_mul (q q' : ↥X.Q) : X.θ (q * q') = X.θ q + X.θ q' := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨d, rfl⟩ := X.SS.v_surj x
  rw [LinearMap.add_apply, θ_v, θ_v, θ_v, ← X.CS_v_mul]
  congr 1; apply Subtype.ext
  exact X.comm_mul_right' d.2 q.2 q'.2

lemma θ_eq_zero (q : ↥X.Q) : X.θ q = 0 ↔ ∀ d ∈ X.D, d * q = q * d := by
  constructor
  · intro h d hd
    have := LinearMap.congr_fun h (X.SS.v (⟨d, hd⟩ : ↥X.SS.A))
    rw [θ_v, LinearMap.zero_apply, X.CS_v_eq_zero] at this
    exact commutatorElement_eq_one_iff_mul_comm.1 this
  · intro h
    refine LinearMap.ext fun x => ?_
    obtain ⟨d, rfl⟩ := X.SS.v_surj x
    rw [θ_v, LinearMap.zero_apply, X.CS_v_eq_zero]
    exact commutatorElement_eq_one_iff_mul_comm.2 (h d d.2)

/-- `β(x, y) = [x, y] Z` -/
def β (x y : ↥X.Q) : X.SS.T := X.SS.v ⟨⁅(x : P), (y : P)⁆, X.hγ _ x.2 _ y.2⟩

/-- conjugation by `x ∈ Q` is trivial on `D/Z` -/
lemma v_conj (x : P) (hx : x ∈ X.Q) (w : P) (hw : w ∈ X.D) (h : x * w * x⁻¹ ∈ X.D) :
    X.SS.v ⟨x * w * x⁻¹, h⟩ = X.SS.v ⟨w, hw⟩ := by
  rw [X.SS.v_eq_v]
  change (x * w * x⁻¹)⁻¹ * w ∈ X.Z
  have : (x * w * x⁻¹)⁻¹ * w = ⁅x, w⁻¹⁆ := by simp only [commutatorElement_def]; group
  rw [this, ← commutatorElement_inv]
  exact inv_mem (X.CZ (X.hDC _ (inv_mem hw) _ hx))

lemma β_mul_left (x x' y : ↥X.Q) : X.β (x * x') y = X.β x y + X.β x' y := by
  have hm : (x : P) * ⁅(x' : P), (y : P)⁆ * (x : P)⁻¹ ∈ X.D := X.Dn.conj_mem _ (X.hγ _ x'.2 _ y.2) x
  unfold β
  rw [X.SS.v_eq_add (b := ⟨_, hm⟩) (c := ⟨_, X.hγ _ x.2 _ y.2⟩) (by
      simp only [Subgroup.coe_mul, commutatorElement_def]; group),
    X.v_conj _ x.2 _ (X.hγ _ x'.2 _ y.2), add_comm]

lemma β_mul_right (x y y' : ↥X.Q) : X.β x (y * y') = X.β x y + X.β x y' := by
  have hm : (y : P) * ⁅(x : P), (y' : P)⁆ * (y : P)⁻¹ ∈ X.D := X.Dn.conj_mem _ (X.hγ _ x.2 _ y'.2) y
  unfold β
  rw [X.SS.v_eq_add (b := ⟨_, X.hγ _ x.2 _ y.2⟩) (c := ⟨_, hm⟩) (by
      simp only [Subgroup.coe_mul, commutatorElement_def]; group),
    X.v_conj _ y.2 _ (X.hγ _ x.2 _ y'.2)]

lemma β_self (x : ↥X.Q) : X.β x x = 0 := by
  unfold β
  rw [X.SS.v_eq_zero]
  simp only [commutatorElement_self]; exact one_mem _

lemma θ_inv (q : ↥X.Q) : X.θ q⁻¹ = - X.θ q := C3.add_inv X.θ X.θ_mul q

lemma β_inv_left (x y : ↥X.Q) : X.β x⁻¹ y = - X.β x y := by
  have h := X.β_mul_left x⁻¹ x y
  rw [inv_mul_cancel] at h
  have h1 : X.β 1 y = 0 := by
    have := X.β_mul_left 1 1 y; rw [mul_one] at this; exact add_eq_left.1 this.symm
  rw [h1] at h
  exact eq_neg_of_add_eq_zero_left h.symm

lemma hw_term (x y z : ↥X.Q) (h : ⁅⁅(x : P)⁻¹, (y : P)⁆⁻¹, (z : P)⁻¹⁆ ∈ X.CS.A) :
    X.CS.v ⟨⁅⁅(x : P)⁻¹, (y : P)⁆⁻¹, (z : P)⁻¹⁆, h⟩ = - X.θ z (X.β x y) := by
  have hu : ⁅(x : P)⁻¹, (y : P)⁆⁻¹ ∈ X.SS.A := inv_mem (X.hγ _ (inv_mem x.2) _ y.2)
  have h1 := X.θ_v z⁻¹ ⟨_, hu⟩
  rw [X.θ_inv] at h1
  have h2 : X.SS.v ⟨_, hu⟩ = - X.β x⁻¹ y := by
    have : X.SS.v ⟨_, hu⟩ = X.SS.v (⟨⁅(x : P)⁻¹, (y : P)⁆, X.hγ _ (inv_mem x.2) _ y.2⟩ : ↥X.SS.A)⁻¹ :=
      X.SS.v_eq_of rfl
    rw [this, X.SS.v_inv]; rfl
  rw [h2, X.β_inv_left, neg_neg, LinearMap.neg_apply] at h1
  rw [h1]; exact X.CS.v_eq_of rfl

/-- **Jacobi** (Hall–Witt in class 3) -/
lemma jacobi (x y z : ↥X.Q) : X.θ x (X.β y z) + X.θ y (X.β z x) + X.θ z (X.β x y) = 0 := by
  have hm : ∀ a b c : ↥X.Q, ⁅⁅(a : P)⁻¹, (b : P)⁆⁻¹, (c : P)⁻¹⁆ ∈ X.CS.A := fun a b c =>
    X.hDC _ (inv_mem (X.hγ _ (inv_mem a.2) _ b.2)) _ (inv_mem c.2)
  have hc : ∀ (a b c : ↥X.Q) (w : ↥X.Q), (w : P)⁻¹ * ⁅⁅(a : P)⁻¹, (b : P)⁆⁻¹, (c : P)⁻¹⁆ * w =
      ⁅⁅(a : P)⁻¹, (b : P)⁆⁻¹, (c : P)⁻¹⁆ := by
    intro a b c w
    rw [mul_assoc, X.central (X.CZ (hm a b c)) w.2, inv_mul_cancel_left]
  have hw := hall_witt (x : P) (y : P) (z : P)
  rw [hc x y z y, hc y z x z, hc z x y x] at hw
  have h0 : X.CS.v ⟨_, mul_mem (mul_mem (hm x y z) (hm y z x)) (hm z x y)⟩ = 0 := by
    rw [X.CS_v_eq_zero]; exact hw
  rw [X.CS.v_eq_add (b := ⟨_, mul_mem (hm x y z) (hm y z x)⟩) (c := ⟨_, hm z x y⟩) rfl,
    X.CS.v_eq_add (b := ⟨_, hm x y z⟩) (c := ⟨_, hm y z x⟩) rfl,
    X.hw_term, X.hw_term, X.hw_term] at h0
  rw [← neg_eq_zero, ← h0]; abel

/-! ### the action of `g` -/

/-- conjugation by `g` on `Q` -/
def τ (g : P) : MulAut ↥X.Q := by haveI := X.Qn; exact MulAut.conjNormal g

lemma τ_apply (g : P) (x : ↥X.Q) : ((X.τ g x : ↥X.Q) : P) = g * x * g⁻¹ := rfl

lemma τ_pow_apply (g : P) (n : ℕ) (x : ↥X.Q) : (((X.τ g ^ n) x : ↥X.Q) : P) = g ^ n * x * (g ^ n)⁻¹ := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [pow_succ', MulAut.mul_apply, τ_apply, ih, pow_succ']; group

lemma θ_τ (g : P) (x : ↥X.Q) : X.θ (X.τ g x) = X.CS.act g ∘ₗ X.θ x ∘ₗ X.SS.act g⁻¹ := by
  refine LinearMap.ext fun w => ?_
  obtain ⟨d, rfl⟩ := X.SS.v_surj w
  simp only [LinearMap.comp_apply]
  rw [X.SS.act_v, θ_v, θ_v, X.CS.act_v]
  apply X.CS.v_eq_of
  simp only [τ_apply, commutatorElement_def, inv_inv]; group

lemma β_τ (g : P) (x y : ↥X.Q) : X.β (X.τ g x) (X.τ g y) = X.SS.act g (X.β x y) := by
  unfold β
  rw [X.SS.act_v]
  apply X.SS.v_eq_of
  simp only [τ_apply, commutatorElement_def]; group

/-- the values of `β` span `D/Z` -/
lemma β_span (f : X.SS.T →ₗ[F] F) (hf : ∀ x y, f (X.β x y) = 0) : f = 0 := by
  have hK : X.D ≤ X.SS.pull (LinearMap.ker f) := by
    refine X.hDgen.trans (sup_le ?_ ?_)
    · rw [commutator_le]
      intro x hx y hy
      exact (X.SS.mem_pull (W := LinearMap.ker f) ⟨_, X.hγ _ hx _ hy⟩).2 (hf ⟨x, hx⟩ ⟨y, hy⟩)
    · intro z hz
      refine (X.SS.mem_pull (W := LinearMap.ker f) ⟨z, X.ZD hz⟩).2 ?_
      rw [LinearMap.mem_ker, (X.SS.v_eq_zero (a := ⟨z, X.ZD hz⟩)).2 hz, map_zero]
  refine LinearMap.ext fun w => ?_
  obtain ⟨d, rfl⟩ := X.SS.v_surj w
  exact (X.SS.mem_pull (W := LinearMap.ker f) d).1 (hK d.2)

end C3Data

/-! ### `D^7` and the Frattini argument -/

section Pow7

variable {P : Type*} [Group P]

/-- `D^7` for an abelian subgroup `D` -/
def pow7 (D : Subgroup P) (hD : ∀ x ∈ D, ∀ y ∈ D, x * y = y * x) : Subgroup P where
  carrier := {x | ∃ d ∈ D, d ^ 7 = x}
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, mul_mem ha hb, (Commute.mul_pow (hD a ha b hb) 7)⟩
  one_mem' := ⟨1, one_mem _, one_pow _⟩
  inv_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a⁻¹, inv_mem ha, inv_pow a 7⟩

lemma pow7_normal (D : Subgroup P) [D.Normal] (hD : ∀ x ∈ D, ∀ y ∈ D, x * y = y * x) :
    (pow7 D hD).Normal := by
  constructor
  rintro _ ⟨d, hd, rfl⟩ p
  exact ⟨p * d * p⁻¹, (inferInstance : D.Normal).conj_mem d hd p, by rw [conj_pow]⟩

lemma pow7_le (D : Subgroup P) (hD : ∀ x ∈ D, ∀ y ∈ D, x * y = y * x) : pow7 D hD ≤ D := by
  rintro _ ⟨d, hd, rfl⟩; exact pow_mem hd 7

/-- **Frattini** (abelian case, inside `P`): `D ≤ H ⊔ Z ⊔ D^7` implies `D ≤ H ⊔ Z`. -/
lemma frattini_P [Finite P] (hP : IsPGroup 7 P) {D H Z : Subgroup P}
    (hD : ∀ x ∈ D, ∀ y ∈ D, x * y = y * x) (hHZ : H ⊔ Z ≤ D)
    (h : D ≤ H ⊔ Z ⊔ pow7 D hD) : D ≤ H ⊔ Z := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  letI : CommGroup D :=
    { (inferInstance : Group D) with mul_comm := fun a b => Subtype.ext (hD a a.2 b b.2) }
  have hK := frattini_ab (p := 7) (hP.to_subgroup D) (H := (H ⊔ Z).subgroupOf D) (by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ (H ⊔ Z ⊔ pow7 D hD).subgroupOf D := mem_subgroupOf.2 (h x.2)
    rw [subgroupOf_sup hHZ (pow7_le D hD)] at hx
    have hle : (pow7 D hD).subgroupOf D ≤ (powMonoidHom 7 : D →* D).range := by
      intro y hy
      obtain ⟨d, hd, hdy⟩ := mem_subgroupOf.1 hy
      exact ⟨⟨d, hd⟩, Subtype.ext (by simp [hdy])⟩
    exact sup_le_sup_left hle _ hx)
  intro x hx
  have : (⟨x, hx⟩ : D) ∈ (H ⊔ Z).subgroupOf D := by rw [hK]; trivial
  exact mem_subgroupOf.1 this

end Pow7

/-! ### the middle layer for configurations -/

namespace Config

variable {P : Type*} [Group P] [Finite P] {e : Bool} {n : ℕ} (c : Config P e n)

lemma Bi_eq_map (a : ℕ) : c.Bi a = c.B.map (MulAut.conj (c.g ^ a)).toMonoidHom := by
  ext x
  rw [c.mem_Bi_nat]
  constructor
  · intro h; exact ⟨_, h, by simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group⟩
  · rintro ⟨b, hb, rfl⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    have : (c.g ^ a)⁻¹ * (c.g ^ a * b * (c.g ^ a)⁻¹) * c.g ^ a = b := by group
    rw [this]; exact hb

lemma sub_Bi (X : Sec P) (a : ℕ) : (X.sub c.B).map (X.act c.g ^ a) = X.sub (c.Bi a) := by
  rw [← X.act_pow, X.map_act_sub, c.Bi_eq_map]

lemma sub_per (X : Sec P) : (X.sub c.B).map (X.act c.g ^ 7) = X.sub c.B := by
  rw [c.sub_Bi, show ((7 : ℕ) : ZMod 7) = 0 from rfl, c.Bi_zero]

/-- the pairwise intersections of the `S_i` span `A/N`, when `A = γ₂ Z(Q)`, `γ₃ ≤ Z(Q) ≤ N` -/
lemma sub_pairs (X : Sec P) (hA : X.A = c.Q.lowerCentralSeries 1 ⊔ c.ZQ) (hZN : c.ZQ ≤ X.N)
    (h3 : c.Q.lowerCentralSeries 2 ≤ c.ZQ) :
    (⨆ (i : Fin 7) (j : Fin 7) (_ : i ≠ j),
      (X.sub c.B).map (X.act c.g ^ (i : ℕ)) ⊓ (X.sub c.B).map (X.act c.g ^ (j : ℕ))) = ⊤ := by
  classical
  set W := ⨆ (i : Fin 7) (j : Fin 7) (_ : i ≠ j),
      (X.sub c.B).map (X.act c.g ^ (i : ℕ)) ⊓ (X.sub c.B).map (X.act c.g ^ (j : ℕ))
  set Xs : Set P := ⋃ i, (c.Bi i : Set P)
  have hQX : c.Q = closure Xs := iSup_eq_closure _
  have hF2 : c.Q.lowerCentralSeries 1 ≤ closure (leftComm Xs 1) ⊔ c.Q.lowerCentralSeries 2 := by
    haveI : (closure Xs).Normal := hQX ▸ c.Q_normal
    have := lcs_le_closure_leftComm Xs 1
    rwa [← hQX] at this
  have hNW : X.N ≤ X.pull W := X.le_pull X.NA fun a ha => by
    rw [(X.v_eq_zero).2 ha]; exact zero_mem _
  have hK : X.A ≤ X.pull W := by
    rw [hA]
    refine sup_le (hF2.trans (sup_le ?_ (h3.trans (hZN.trans hNW)))) (hZN.trans hNW)
    rw [closure_le]
    intro t ht
    have htA : t ∈ X.A := by
      have := leftComm_le Xs 1 ht
      rw [← hQX] at this
      rw [hA]; exact mem_sup_left this
    rcases leftComm_mem c.Bi_le_Q c.normBy c.Bi_abelian 1 t ht with rfl | ⟨J, hJ, htJ⟩
    · exact one_mem _
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 hJ
    refine (X.mem_pull ⟨t, htA⟩).2 ?_
    have hx : ((x.val : ℕ) : ZMod 7) = x := ZMod.natCast_zmod_val x
    have hy : ((y.val : ℕ) : ZMod 7) = y := ZMod.natCast_zmod_val y
    refine Submodule.mem_iSup_of_mem (⟨x.val, ZMod.val_lt x⟩ : Fin 7) ?_
    refine Submodule.mem_iSup_of_mem (⟨y.val, ZMod.val_lt y⟩ : Fin 7) ?_
    refine Submodule.mem_iSup_of_mem (fun h => hxy (ZMod.val_injective _ (Fin.mk.inj h))) ?_
    refine ⟨?_, ?_⟩
    · show X.v ⟨t, htA⟩ ∈ (X.sub c.B).map (X.act c.g ^ x.val)
      rw [c.sub_Bi, hx]; exact X.v_mem_sub (htJ x (by simp))
    · show X.v ⟨t, htA⟩ ∈ (X.sub c.B).map (X.act c.g ^ y.val)
      rw [c.sub_Bi, hy]; exact X.v_mem_sub (htJ y (by simp))
  rw [eq_top_iff]
  intro w _
  obtain ⟨a, rfl⟩ := X.v_surj w
  exact (X.mem_pull a).1 (hK a.2)

end Config

/-! ### auxiliary facts -/

section Aux

variable {P : Type*} [Group P] [Finite P]

/-- `|θ(H)| · |H ∩ ker θ| = |H|` -/
lemma card_imSub {G M : Type*} [Group G] [Finite G] [AddCommGroup M] [Module F M] (θ : G → M)
    (hθ : ∀ x y, θ (x * y) = θ x + θ y) (H K : Subgroup G) (hK : ∀ x, x ∈ K ↔ x ∈ H ∧ θ x = 0) :
    Nat.card (C3.imSub θ hθ H) * Nat.card K = Nat.card H := by
  let φ : ↥H →* Multiplicative M :=
    { toFun := fun x => Multiplicative.ofAdd (θ x)
      map_one' := by simp [C3.add_one_zero θ hθ]
      map_mul' := fun x y => by simp [hθ] }
  have hker : Nat.card φ.ker = Nat.card K := by
    have : φ.ker = K.subgroupOf H := by
      ext x
      simp only [MonoidHom.mem_ker, mem_subgroupOf, hK, φ, MonoidHom.coe_mk, OneHom.coe_mk]
      constructor
      · intro h; exact ⟨x.2, h⟩
      · intro h; exact h.2
    rw [this]
    exact Nat.card_congr (subgroupOfEquivOfLe (fun x hx => ((hK x).1 hx).1)).toEquiv
  have hrange : Nat.card φ.range = Nat.card (C3.imSub θ hθ H) := by
    refine Nat.card_congr (Equiv.subtypeEquiv Multiplicative.toAdd fun y => ?_)
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨x, x.2, rfl⟩
    · rintro ⟨x, hx, hxy⟩; exact ⟨⟨x, hx⟩, by simp [φ, hxy]⟩
  have := φ.ker.card_mul_index
  rw [index_ker] at this
  rw [← hker, ← hrange, mul_comm]; exact this

/-- a linear map with `u^(7^k) = 1` is unipotent -/
lemma nil_of_pow {V : Type*} [AddCommGroup V] [Module F V] (u : Module.End F V) (k : ℕ)
    (hu : u ^ (7 ^ k) = 1) : IsNilpotent (u - 1) := by
  rcases subsingleton_or_nontrivial V with hs | hs
  · exact ⟨1, by ext x; exact Subsingleton.elim _ _⟩
  · haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    haveI : CharP (Module.End F V) 7 :=
      charP_of_injective_algebraMap (algebraMap F _).injective 7
    exact ⟨7 ^ k, by
      rw [sub_pow_char_pow_of_commute (p := 7) (n := k) (Commute.one_right u), hu, one_pow,
        sub_self]⟩

lemma sub_inf (X : Sec P) (H : Subgroup P) : X.sub (H ⊓ X.A) = X.sub H := by
  ext x
  rw [X.mem_sub_iff, X.mem_sub_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha.1, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, ⟨ha, a.2⟩, rfl⟩

lemma card_pow7_mul (hP : IsPGroup 7 P) (C : Subgroup P) (hC : ∀ x ∈ C, ∀ y ∈ C, x * y = y * x)
    (hnc : ¬ IsCyclic C) : Nat.card (pow7 C hC) * 49 ≤ Nat.card C := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  letI : CommGroup C :=
    { (inferInstance : Group C) with mul_comm := fun a b => Subtype.ext (hC a a.2 b b.2) }
  have h1 := le_card_ker_of_not_cyclic (p := 7) (hP.to_subgroup C) hnc
  have h2 := card_ker_mul_card_range (powMonoidHom (α := C) 7)
  have h3 : Nat.card (powMonoidHom (α := C) 7).range = Nat.card (pow7 C hC) := by
    have : (powMonoidHom (α := C) 7).range = (pow7 C hC).subgroupOf C := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩; exact mem_subgroupOf.2 ⟨x, x.2, rfl⟩
      · intro hy
        obtain ⟨d, hd, hdy⟩ := mem_subgroupOf.1 hy
        exact ⟨⟨d, hd⟩, Subtype.ext (by simp [hdy])⟩
    rw [this]
    exact Nat.card_congr (subgroupOfEquivOfLe (pow7_le C hC)).toEquiv
  rw [← h2, ← h3]
  nlinarith

end Aux

/-! ### Proposition n7class3 -/

section Main

variable {P : Type*} [Group P] [Finite P]

lemma comm_pow_left_of {D Q : Subgroup P} {d q : P} (hd : d ∈ D)
    (hc : ∀ n : ℕ, ⁅d, q⁆ * d ^ n = d ^ n * ⁅d, q⁆) : ∀ n : ℕ, ⁅d ^ n, q⁆ = ⁅d, q⁆ ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ⁅d ^ (n + 1), q⁆ = d ^ n * ⁅d, q⁆ * (d ^ n)⁻¹ * ⁅d ^ n, q⁆ := by
      simp only [commutatorElement_def, pow_succ]; group
    rw [h1, ← hc n, mul_inv_cancel_right, ih, ← pow_succ']

/-- **Proposition n7class3**: a minimal configuration (n = 7) with `Z(Q) ≤ B` and class `≤ 3`
has class `≤ 2`. -/
theorem class3_7 (hP : IsPGroup 7 P) {e : Bool} (c : Config P e 7) (hm : c.IsMinimal)
    (hno : ∀ K : Subgroup P, K.Normal → Adm e K → Nat.card K ≠ 7 ^ 7) (hZB : c.ZQ ≤ c.B)
    (h4 : c.Q.lowerCentralSeries 3 = ⊥) : c.Q.lowerCentralSeries 2 = ⊥ := by
  classical
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  haveI := c.Q_normal
  obtain ⟨hZi, hZL⟩ := Config.ZQ_eq_L7 hP c hno hZB
  have hZ : ∀ z ∈ c.ZQ, ∀ q ∈ c.Q, z * q = q * z := fun z hz => (c.mem_ZQ.1 hz).2
  have hZQ : c.ZQ ≤ c.Q := inf_le_right
  have hZab : IsAbelianSubgroup c.ZQ := fun x hx y hy => hZ x hx y (hZQ hy)
  have hZQc : ⁅c.ZQ, c.Q⁆ = ⊥ := by
    rw [eq_bot_iff, commutator_le]
    intro z hz q hq
    rw [mem_bot, commutatorElement_eq_one_iff_mul_comm]; exact hZ z hz q hq
  by_contra hne
  have h3Z : c.Q.lowerCentralSeries 2 ≤ c.ZQ := fun x hx =>
    c.mem_ZQ.2 ⟨lcs_le_Q _ 2 hx, central_of_lcs h4 hx⟩
  have h2ab : IsAbelianSubgroup (c.Q.lowerCentralSeries 1) := by
    intro x hx y hy
    have h := commutator_lcs_le c.Q 1 1 (commutator_mem_commutator hx hy)
    rw [show 1 + 1 + 1 = 3 by rfl, h4, mem_bot, commutatorElement_eq_one_iff_mul_comm] at h
    exact h
  set D := c.Q.lowerCentralSeries 1 ⊔ c.ZQ with hDdef
  set C := c.Q.lowerCentralSeries 2 with hCdef
  have hDab : IsAbelianSubgroup D :=
    sup_abelian h2ab hZab (fun x hx z hz => (hZ z hz x (lcs_le_Q _ 1 hx)).symm)
  have hDQ : D ≤ c.Q := sup_le (lcs_le_Q _ 1) hZQ
  have hZD : c.ZQ ≤ D := le_sup_right
  have hDadm : Adm e D := Config.adm_le_Q hP c hno hDQ hDab
  have hcommD : ⁅D, c.Q⁆ = C := by
    rw [hDdef, commutator_sup_right, hZQc, sup_bot_eq, ← lowerCentralSeries_succ]
  have hD6 : Nat.card D ≤ 7 ^ 6 := card_le_of_no hP (k := 6) hno hDadm
  have hDcen : (∀ a ∈ D, ∀ q ∈ c.Q, a * q = q * a) → False := by
    intro hcen
    apply hne
    rw [hCdef, lowerCentralSeries_succ, eq_bot_iff, commutator_le]
    intro a ha q hq
    rw [mem_bot, commutatorElement_eq_one_iff_mul_comm]
    exact hcen a (mem_sup_left ha) q hq
  have hDB : ¬ D ≤ c.B := by
    intro hDB
    apply hDcen
    intro a ha q hq
    have haZ : a ∈ c.ZQ := by
      rw [hZL]
      refine mem_Lr_seven.2 fun i => ?_
      rw [c.mem_Bi]
      apply hDB
      have := (inferInstance : D.Normal).conj_mem a ha (c.g ^ i.val)⁻¹
      rwa [inv_inv] at this
    exact hZ a haZ q hq
  have hCZ : C ≤ c.ZQ := h3Z
  have hCab : ∀ x ∈ C, ∀ y ∈ C, x * y = y * x := fun x hx y hy => hZ x (hCZ hx) y (hZQ (hCZ hy))
  have hDC : ∀ d ∈ D, ∀ q ∈ c.Q, ⁅d, q⁆ ∈ C := fun d hd q hq =>
    hcommD ▸ commutator_mem_commutator hd hq
  -- `C` is not cyclic (Corollary `cyclic`)
  have hCnc : ¬ IsCyclic C := by
    intro hcyc
    haveI : IsCyclic ↥(⁅D, c.Q⁆ : Subgroup P) := by rw [hcommD]; exact hcyc
    exact hDcen (Config.cyclic7 hP c hm hno hDab hDQ (fun x hx q hq => hZ x (hCZ (hcommD ▸ hx)) q hq))
  -- the middle layer on the Frattini quotient `D / Z D^7`
  set D7 := pow7 D hDab
  haveI : D7.Normal := pow7_normal D hDab
  set Xb : Sec P := ⟨D, c.ZQ ⊔ D7, inferInstance, inferInstance, sup_le hZD (pow7_le D hDab), hDab,
    fun x hx => mem_sup_right ⟨x, hx, rfl⟩⟩
  have hXbtop : Xb.sub c.B ≠ ⊤ := by
    intro htop
    apply hDB
    have h1 : D ≤ (c.B ⊓ D) ⊔ c.ZQ := frattini_P hP hDab (sup_le inf_le_right hZD) (by
      intro x hx
      have hv : Xb.v ⟨x, hx⟩ ∈ Xb.sub c.B := by rw [htop]; trivial
      obtain ⟨b, hb, he⟩ := Xb.mem_sub_iff.1 hv
      rw [Xb.v_eq_v] at he
      have : x = b * ((b : P)⁻¹ * x) := by group
      rw [this, sup_assoc]
      exact mul_mem (mem_sup_left ⟨hb, b.2⟩) (mem_sup_right he))
    exact h1.trans (sup_le inf_le_left hZB)
  have hmidb := C3.middle (Xb.act c.g) (Xb.act c.g⁻¹) (Xb.act_inv_mul c.g) (Xb.sub c.B) hXbtop
    (c.sub_per Xb) (c.sub_pairs Xb rfl le_sup_left h3Z)
  have hsb3 : 3 ≤ finrank F Xb.T := by
    have := Submodule.finrank_lt hXbtop
    omega
  have hZ3 : Nat.card c.ZQ ≤ 7 ^ 3 := by
    have h1 := Xb.card_T
    rw [Xb.card_T_eq] at h1
    have h2 : Nat.card c.ZQ ≤ Nat.card Xb.N := card_le_of_le le_sup_left
    have h3 : 7 ^ 3 ≤ 7 ^ finrank F Xb.T := Nat.pow_le_pow_right (by norm_num) hsb3
    have h4 : Nat.card Xb.A = Nat.card D := rfl
    nlinarith
  -- elementarity: `C^7` is cyclic, so `D^7 ≤ Z` (Corollary `cyclic`), so `C^7 = 1`
  have hC7c : IsCyclic (pow7 C hCab) := by
    have h1 := card_pow7_mul hP C hCab hCnc
    have h2 : Nat.card C ≤ 7 ^ 3 := (card_le_of_le hCZ).trans hZ3
    obtain ⟨k, hk⟩ := (hP.to_subgroup (pow7 C hCab)).exists_card_eq
    rw [hk] at h1
    have hk1 : k ≤ 1 := by
      by_contra h
      have : 7 ^ 2 ≤ 7 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · rw [pow_zero] at hk
      haveI : Subsingleton (pow7 C hCab) := (Nat.card_eq_one_iff_unique.1 hk).1
      exact isCyclic_of_subsingleton
    · exact isCyclic_of_prime_card (by rw [hk, pow_one])
  have hNab : IsAbelianSubgroup Xb.N := fun x hx y hy => hDab x (Xb.NA hx) y (Xb.NA hy)
  have hNQ : Xb.N ≤ c.Q := Xb.NA.trans hDQ
  haveI : Xb.N.Normal := Xb.Nn
  have hpowc : ∀ d ∈ D, ∀ q ∈ c.Q, ⁅d ^ 7, q⁆ = ⁅d, q⁆ ^ 7 := fun d hd q hq =>
    comm_pow_left_of (D := D) (Q := c.Q) hd (fun n => hZ _ (hCZ (hDC d hd q hq)) _ (pow_mem (hDQ hd) n)) 7
  have hNcomm : ⁅Xb.N, c.Q⁆ ≤ pow7 C hCab := by
    change ⁅c.ZQ ⊔ D7, c.Q⁆ ≤ _
    rw [commutator_sup_right, hZQc, bot_sup_eq, commutator_le]
    rintro _ ⟨d, hd, rfl⟩ q hq
    exact ⟨_, hDC d hd q hq, (hpowc d hd q hq).symm⟩
  have hNcen : ∀ a ∈ Xb.N, ∀ q ∈ c.Q, a * q = q * a := by
    haveI : IsCyclic ↥(⁅Xb.N, c.Q⁆ : Subgroup P) :=
      isCyclic_of_injective (inclusion hNcomm) (inclusion_injective hNcomm)
    exact Config.cyclic7 hP c hm hno hNab hNQ (fun x hx q hq =>
      hZ x (hCZ (pow7_le C hCab (hNcomm hx))) q hq)
  have hD7 : ∀ d ∈ D, d ^ 7 ∈ c.ZQ := fun d hd =>
    c.mem_ZQ.2 ⟨hNQ (mem_sup_right ⟨d, hd, rfl⟩), hNcen _ (mem_sup_right ⟨d, hd, rfl⟩)⟩
  have hC7 : ∀ x ∈ C, x ^ 7 = 1 := by
    let K : Subgroup P :=
      { carrier := {x | x ∈ C ∧ x ^ 7 = 1}
        mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by
          rw [(Commute.mul_pow (hCab a ha.1 b hb.1) 7), ha.2, hb.2, one_mul]⟩
        one_mem' := ⟨one_mem _, one_pow _⟩
        inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
    have : C ≤ K := by
      rw [← hcommD, commutator_le]
      intro d hd q hq
      refine ⟨hDC d hd q hq, ?_⟩
      rw [← hpowc d hd q hq, commutatorElement_eq_one_iff_mul_comm]
      exact hZ _ (hD7 d hd) q hq
    exact fun x hx => (this hx).2
  -- the data `(Q, Z, D, C)`
  let X : C3Data P :=
    { Q := c.Q, Z := c.ZQ, D := D, C := C, Qn := inferInstance, Zn := inferInstance,
      Dn := inferInstance, Cn := inferInstance, hZ := fun z hz => c.mem_ZQ.1 hz, ZD := hZD,
      DQ := hDQ, CZ := hCZ, Dab := hDab,
      hDgen := by
        rw [hDdef, lowerCentralSeries_succ, lowerCentralSeries_zero],
      hγ := fun x hx y hy => by
        refine mem_sup_left ?_
        rw [lowerCentralSeries_succ, lowerCentralSeries_zero]
        exact commutator_mem_commutator hx hy,
      hDC := hDC, hD7 := hD7, hC7 := hC7 }
  have hXD : X.SS.A = D := rfl
  have hXZ : X.SS.N = c.ZQ := rfl
  have hXC : X.CS.A = C := rfl
  set S₀ := X.SS.sub c.B with hS₀def
  set g := c.g
  -- numerical invariants
  obtain ⟨z, hz⟩ := (hP.to_subgroup c.ZQ).exists_card_eq
  set s := finrank F X.SS.T with hsdef
  set cc := finrank F X.CS.T with hccdef
  set sB := finrank F S₀ with hsBdef
  have hDcard : Nat.card D = 7 ^ (s + z) := by
    have := X.SS.card_T; rw [X.SS.card_T_eq] at this
    rw [← hXD, ← this, pow_add, ← hz]; rfl
  have hCcard : Nat.card C = 7 ^ cc := by
    have := X.CS.card_T; rw [X.CS.card_T_eq] at this
    rw [← hXC, ← this]
    have : Nat.card (X.CS.N) = 1 := Subgroup.card_bot
    rw [this, mul_one]
  have hDBcard : Nat.card (D ⊓ c.B : Subgroup P) = 7 ^ (sB + z) := by
    have h1 := X.SS.card_sub (H := c.B ⊓ D) (le_inf hZB hZD) inf_le_right
    have h2 : X.SS.sub (c.B ⊓ D) = S₀ := sub_inf X.SS c.B
    rw [h2, X.SS.card_eq] at h1
    rw [inf_comm, ← h1, pow_add, ← hz]; rfl
  have hsz6 : s + z ≤ 6 := by
    rw [hDcard] at hD6; exact (Nat.pow_le_pow_iff_right (by norm_num)).1 hD6
  have hcz : cc ≤ z := by
    have := card_le_of_le hCZ; rw [hCcard, hz] at this
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this
  have hc2 : 2 ≤ cc := by
    have := card_pow7_mul hP C hCab hCnc
    rw [hCcard] at this
    have h1 : 7 ^ 2 ≤ 7 ^ cc := by
      have := Nat.card_pos (α := pow7 C hCab); nlinarith
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h1
  -- the middle layer on `D/Z`
  have hS₀top : S₀ ≠ ⊤ := by
    intro htop
    apply hDB
    intro d hd
    have hv : X.SS.v ⟨d, hd⟩ ∈ S₀ := by rw [htop]; trivial
    exact (X.SS.mem_sub (H := c.B) hZB ⟨d, hd⟩).1 hv
  have hpairs := c.sub_pairs X.SS rfl le_rfl h3Z
  obtain ⟨hdist, hsB2⟩ := C3.middle (X.SS.act g) (X.SS.act g⁻¹) (X.SS.act_inv_mul g) S₀ hS₀top
    (c.sub_per X.SS) hpairs
  have hsBs : sB < s := Submodule.finrank_lt hS₀top
  -- the image `T = θ(B)` and the minimality count
  set H₀ : Subgroup ↥c.Q := c.B.subgroupOf c.Q
  set T := C3.imSub X.θ X.θ_mul H₀
  set t := finrank F T
  set E : Subgroup P := c.B ⊓ (centralizer (D : Set P) ⊓ c.Q)
  have hEQ : E ≤ c.Q := inf_le_right.trans inf_le_right
  have hTcount : 7 ^ t * Nat.card E = 7 ^ 7 := by
    have h1 := card_imSub X.θ X.θ_mul H₀ (E.subgroupOf c.Q) (fun x => by
      rw [mem_subgroupOf, X.θ_eq_zero, mem_subgroupOf]
      simp only [E, mem_inf, mem_centralizer_iff, SetLike.coe_mem, and_true]
      rfl)
    have h2 : Nat.card T = 7 ^ t := by
      rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_zmod]
    have h3 : Nat.card (E.subgroupOf c.Q) = Nat.card E :=
      Nat.card_congr (subgroupOfEquivOfLe hEQ).toEquiv
    have h4 : Nat.card H₀ = 7 ^ 7 := by
      rw [← c.Bcard]; exact Nat.card_congr (subgroupOfEquivOfLe c.B_le_Q).toEquiv
    rw [← h2, ← h3, ← h4]; exact h1
  have hmin := Config.minimality7 hP c hm hno hDab hDQ (fun h => hDcen h)
  rw [hDcard, hDBcard, c.Bcard] at hmin
  have htlow : s < t + sB := by
    have h1 : Nat.card E * 7 ^ (s + z) * 7 ^ t < 7 ^ 7 * 7 ^ (sB + z) * 7 ^ t :=
      Nat.mul_lt_mul_of_pos_right hmin (by positivity)
    have h2 : 7 ^ (s + z) * 7 ^ 7 < 7 ^ (sB + z) * 7 ^ t * 7 ^ 7 := by
      calc 7 ^ (s + z) * 7 ^ 7 = Nat.card E * 7 ^ (s + z) * 7 ^ t := by rw [← hTcount]; ring
        _ < _ := h1
        _ = _ := by ring
    have h3 := lt_of_mul_lt_mul_right h2 (Nat.zero_le _)
    rw [← pow_add] at h3
    have := (Nat.pow_lt_pow_iff_right (by norm_num)).1 h3
    omega
  -- when `|D| = 7^6`: `C_Q(D) = D` (Lemma T1), giving the exact count and the radical property
  have hT1 : s + z = 6 → centralizer (D : Set P) ⊓ c.Q = D := fun h6 =>
    Config.T1_7 hP c hno hDadm (by rw [hDcard, h6]) hDQ
  have htexact : s + z = 6 → t + sB + z = 7 := by
    intro h6
    have hE : E = D ⊓ c.B := by simp only [E]; rw [hT1 h6, inf_comm]
    rw [hE, hDBcard, ← pow_add] at hTcount
    have := Nat.pow_right_injective (by norm_num : 2 ≤ 7) hTcount
    omega
  have hrad : s + z = 6 → ∀ x, X.θ x = 0 → ∀ y, X.β x y = 0 := by
    intro h6 x hx y
    have hxD : (x : P) ∈ D := by
      rw [← hT1 h6]
      refine ⟨mem_centralizer_iff.2 fun d hd => ?_, x.2⟩
      exact (X.θ_eq_zero x).1 hx d hd
    exact (X.SS.v_eq_zero).2 (hCZ (hDC _ hxD _ y.2))
  -- `Q = ⨆ τ^i(B)`
  have hgen : ∀ x, x ∈ ⨆ i : Fin 7, H₀.map ((X.τ g) ^ (i : ℕ)).toMonoidHom := by
    set K := ⨆ i : Fin 7, H₀.map ((X.τ g) ^ (i : ℕ)).toMonoidHom
    have hle : c.Q ≤ K.map c.Q.subtype := by
      refine iSup_le fun i => ?_
      intro b hb
      rw [c.mem_Bi] at hb
      have hb' : (g ^ i.val)⁻¹ * b * g ^ i.val ∈ c.Q := c.B_le_Q hb
      refine ⟨((X.τ g) ^ i.val) ⟨_, hb'⟩, ?_, ?_⟩
      · exact mem_iSup_of_mem (⟨i.val, ZMod.val_lt i⟩ : Fin 7) ⟨⟨_, hb'⟩, hb, rfl⟩
      · show (((X.τ g ^ i.val) ⟨_, hb'⟩ : ↥X.Q) : P) = b
        rw [X.τ_pow_apply]; group
    intro x
    obtain ⟨y, hy, hyx⟩ := hle x.2
    rw [show x = y from Subtype.ext hyx.symm]; exact hy
  have hiso : ∀ x ∈ H₀, ∀ y ∈ H₀, X.β x y = 0 := by
    intro x hx y hy
    refine (X.SS.v_eq_zero).2 ?_
    change ⁅(x : P), (y : P)⁆ ∈ c.ZQ
    have : ⁅(x : P), (y : P)⁆ = 1 :=
      commutatorElement_eq_one_iff_mul_comm.2 (c.Badm.1 _ (mem_subgroupOf.1 hx) _ (mem_subgroupOf.1 hy))
    rw [this]; exact one_mem _
  have hkill : ∀ x ∈ H₀, ∀ w ∈ S₀, X.θ x w = 0 := by
    intro x hx w hw
    obtain ⟨a, ha, rfl⟩ := X.SS.mem_sub_iff.1 hw
    rw [X.θ_v, X.CS_v_eq_zero]
    exact commutatorElement_eq_one_iff_mul_comm.2 (c.Badm.1 _ ha _ (mem_subgroupOf.1 hx))
  -- unipotence
  obtain ⟨k, hk⟩ := hP.exists_card_eq
  have hgk : ∀ h : P, h ^ (7 ^ k) = 1 := fun h => by rw [← hk]; exact pow_card_eq_one'
  have hnil : ∀ (Y : Sec P) (h : P), IsNilpotent (Y.act h - 1) := fun Y h =>
    nil_of_pow _ k (by rw [← Y.act_pow, hgk, Y.act_one])
  -- dispatch to Lemmas X1/X2 (codimension one) and X3
  by_cases hcod : sB + 1 = s
  · exact C3.case_X12 X.θ X.θ_mul X.β X.β_mul_left X.β_mul_right X.β_self X.jacobi (X.τ g) H₀ hgen
      hiso (X.SS.act g) (X.SS.act g⁻¹) (X.SS.act_inv_mul g) (X.SS.act_mul_inv g) (X.CS.act g)
      (X.CS.act g⁻¹) (X.CS.act_mul_inv g) (X.θ_τ g) (X.β_τ g) X.β_span
      (show s = 3 ∨ s = 4 by omega) (show cc = 2 ∨ cc = 3 by omega)
      (show s = 4 → cc = 2 by omega) (hnil X.SS g⁻¹) (hnil X.CS g) S₀ hcod hkill hpairs
      (show 2 ≤ t by omega)
      (show cc = 3 → t ≤ 2 from fun h3 => by have := htexact (by omega); omega)
      (show 6 ≤ cc + s → _ from fun h6 => hrad (by omega))
  · have h6 : s + z = 6 := by omega
    have := htexact h6
    exact C3.case_X3 X.θ X.θ_mul X.β X.β_mul_left X.β_mul_right X.β_self X.jacobi (hrad h6)
      (X.τ g) H₀ hgen hiso (X.SS.act g) (X.SS.act g⁻¹) (X.SS.act_inv_mul g) (X.SS.act_mul_inv g)
      (X.CS.act g) (X.θ_τ g) (X.β_τ g) X.β_span (show s = 4 by omega) (show cc = 2 by omega)
      (hnil X.SS g) (hnil X.CS g) S₀ ⟨show sB = 2 by omega, hdist, hpairs⟩ hkill
      (show t = 3 by omega)

end Main

/-- **Prop n7class3**, in the form used by the reduction chain -/
theorem class3Step7 : Class3Step7 := fun _ _ _ hP _ hno c hm hZB h4 => class3_7 hP c hm hno hZB h4

/-- **Theorem (n = 7)**: Assertions A and B of Kourovka 21.51 for `p = 7`, `n = 7`,
with no remaining hypotheses. -/
theorem n7 : AssertionA 7 7 ∧ AssertionB 7 7 := n7_of_class3 class3Step7

end K7.Grp
