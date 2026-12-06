import Base.Group.Config
import Base.Interp.Assembly
/-!
# The class-two setting (§9.1): from the group to `K7.class2_linear`

Data `C2Data P`: `Q ⊴ P`, `Z ⊴ P` with `Z = Z(Q)` (`hZ`), `[Q, Q] ≤ Z` (class `≤ 2`) and
`x^7 ∈ Z` for `x ∈ Q` (`Q/Z` elementary abelian). Then
* `V := Q/Z` (written additively) is an `F_7`-space, `W := [Q, Q]` (additively) is an `F_7`-space,
* `β(xZ, yZ) = [x, y]` is an alternating `F_7`-bilinear map `V × V → W`,
* `P` acts linearly on `V` and `W` by conjugation, and `β` is equivariant.
Subgroups `Z ≤ H ≤ Q` correspond to subspaces `sub H` with `|sub H| · |Z| = |H|`, and subspaces `S`
pull back to subgroups `pull S`.

`class2_bridge` derives `False` from group-theoretic hypotheses by applying `K7.class2_linear`:
the hypotheses are the paper's (no normal abelian `K` with `Z ≤ K ≤ Q`, `|K| = 7^7` = Lemma `key`;
`|[Q,Q]| ≥ 49` = Lemma `m2`; `B/Z` as `V₀`; the conjugates of `B` under `h ∉ M` span `Q` and
meet in `Z`).
-/
open Subgroup Kourovka Module
open scoped commutatorElement

namespace K7.Grp

/-- the class-two data -/
structure C2Data (P : Type) [Group P] where
  Q : Subgroup P
  Qn : Q.Normal
  Z : Subgroup P
  Zn : Z.Normal
  hZ : ∀ x, x ∈ Z ↔ x ∈ Q ∧ ∀ q ∈ Q, x * q = q * x
  hcl : ⁅Q, Q⁆ ≤ Z
  h7 : ∀ x ∈ Q, x ^ 7 ∈ Z

namespace C2Data

variable {P : Type} [Group P] (d : C2Data P)

lemma Z_le_Q : d.Z ≤ d.Q := fun x hx => ((d.hZ x).1 hx).1

lemma central {x q : P} (hx : x ∈ d.Z) (hq : q ∈ d.Q) : x * q = q * x := ((d.hZ x).1 hx).2 q hq

lemma comm_mem_Z {x y : P} (hx : x ∈ d.Q) (hy : y ∈ d.Q) : ⁅x, y⁆ ∈ d.Z :=
  d.hcl (commutator_mem_commutator hx hy)

/-- `⁅x, y⁆` is central in `Q` -/
lemma comm_central {x y q : P} (hx : x ∈ d.Q) (hy : y ∈ d.Q) (hq : q ∈ d.Q) :
    ⁅x, y⁆ * q = q * ⁅x, y⁆ := d.central (d.comm_mem_Z hx hy) hq

lemma comm_mul_left {x y w : P} (hx : x ∈ d.Q) (hy : y ∈ d.Q) (hw : w ∈ d.Q) :
    ⁅x * y, w⁆ = ⁅x, w⁆ * ⁅y, w⁆ := by
  have h1 : ⁅x * y, w⁆ = x * ⁅y, w⁆ * x⁻¹ * ⁅x, w⁆ := by
    simp only [commutatorElement_def]; group
  rw [h1, ← d.comm_central hy hw hx, mul_inv_cancel_right,
    d.comm_central hy hw (d.Z_le_Q (d.comm_mem_Z hx hw))]

lemma comm_mul_right {x y w : P} (hx : x ∈ d.Q) (hy : y ∈ d.Q) (hw : w ∈ d.Q) :
    ⁅x, y * w⁆ = ⁅x, y⁆ * ⁅x, w⁆ := by
  have h1 : ⁅x, y * w⁆ = ⁅x, y⁆ * (y * ⁅x, w⁆ * y⁻¹) := by
    simp only [commutatorElement_def]; group
  rw [h1, ← d.comm_central hx hw hy, mul_inv_cancel_right]

lemma comm_pow_left {x y : P} (hx : x ∈ d.Q) (hy : y ∈ d.Q) (k : ℕ) : ⁅x ^ k, y⁆ = ⁅x, y⁆ ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, d.comm_mul_left (pow_mem hx k) hx hy, ih, pow_succ]

/-! ### `V = Q/Z` -/

instance Zt_normal : (d.Z.subgroupOf d.Q).Normal := by haveI := d.Zn; infer_instance

/-- `Q/Z` (multiplicative) -/
def Vm : Type := ↥d.Q ⧸ d.Z.subgroupOf d.Q

instance : Group d.Vm := QuotientGroup.Quotient.group _

/-- the quotient map `Q → Q/Z` -/
def mkV : ↥d.Q →* d.Vm := QuotientGroup.mk' _

lemma mk_surj : Function.Surjective d.mkV := QuotientGroup.mk'_surjective _

lemma mk_eq_one {q : ↥d.Q} : d.mkV q = 1 ↔ (q : P) ∈ d.Z := by
  change ((q : ↥d.Q ⧸ d.Z.subgroupOf d.Q)) = 1 ↔ _
  rw [QuotientGroup.eq_one_iff, mem_subgroupOf]

lemma mk_eq_mk {q q' : ↥d.Q} : d.mkV q = d.mkV q' ↔ (q : P)⁻¹ * q' ∈ d.Z := by
  change ((q : ↥d.Q ⧸ d.Z.subgroupOf d.Q)) = (q' : ↥d.Q ⧸ d.Z.subgroupOf d.Q) ↔ _
  rw [QuotientGroup.eq, mem_subgroupOf]
  simp

instance : CommGroup d.Vm :=
  { (inferInstance : Group d.Vm) with
    mul_comm := by
      intro a b
      obtain ⟨x, rfl⟩ := d.mk_surj a
      obtain ⟨y, rfl⟩ := d.mk_surj b
      rw [← map_mul, ← map_mul, d.mk_eq_mk]
      have := d.comm_mem_Z (inv_mem y.2) (inv_mem x.2)
      convert this using 1
      simp only [Subgroup.coe_mul, commutatorElement_def, mul_inv_rev, inv_inv]
      group }

instance [Finite P] : Finite d.Vm := by unfold Vm; infer_instance

/-- `V = Q/Z`, additively -/
abbrev V : Type := Additive d.Vm

lemma nsmul7_V (x : d.V) : 7 • x = 0 := by
  obtain ⟨q, hq⟩ := d.mk_surj (Additive.toMul x)
  change Additive.toMul (7 • x) = Additive.toMul 0
  rw [toMul_nsmul, ← hq, toMul_zero, ← map_pow, d.mk_eq_one]
  exact d.h7 _ q.2

instance : Module F d.V := AddCommGroup.zmodModule d.nsmul7_V


instance [Finite P] : FiniteDimensional F d.V := Module.Finite.of_finite

/-- the class of `q ∈ Q` in `V` -/
def v (q : ↥d.Q) : d.V := Additive.ofMul (d.mkV q)

lemma v_surj (x : d.V) : ∃ q, d.v q = x := d.mk_surj (Additive.toMul x)

lemma v_mul (q q' : ↥d.Q) : d.v (q * q') = d.v q + d.v q' := by
  simp [v, map_mul]

lemma v_eq_zero {q : ↥d.Q} : d.v q = 0 ↔ (q : P) ∈ d.Z := by
  rw [← d.mk_eq_one]; exact ofMul_eq_zero

/-! ### `W = [Q, Q]` -/

/-- `[Q,Q]` (multiplicative) -/
def Wm : Type := ↥⁅d.Q, d.Q⁆

instance : Group d.Wm := inferInstanceAs (Group ↥⁅d.Q, d.Q⁆)

instance : CommGroup d.Wm :=
  { (inferInstance : Group d.Wm) with
    mul_comm := by
      intro a b
      apply Subtype.ext
      exact d.central (d.hcl a.2) (d.Z_le_Q (d.hcl b.2)) }

lemma pow7_W (w : d.Wm) : w ^ 7 = 1 := by
  obtain ⟨w, hw⟩ := w
  apply Subtype.ext
  change w ^ 7 = 1
  rw [Subgroup.commutator_def] at hw
  induction hw using closure_induction with
  | mem x hx =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    rw [← d.comm_pow_left ha hb]
    rw [commutatorElement_eq_one_iff_mul_comm]
    exact d.central (d.h7 a ha) hb
  | one => simp
  | mul x y hx hy ihx ihy =>
    have hc : Commute x y := d.central (d.hcl (by rw [Subgroup.commutator_def]; exact hx))
      (d.Z_le_Q (d.hcl (by rw [Subgroup.commutator_def]; exact hy)))
    rw [hc.mul_pow, ihx, ihy, one_mul]
  | inv x _ ih => rw [inv_pow, ih, inv_one]

instance [Finite P] : Finite d.Wm := by unfold Wm; infer_instance

/-- `W = [Q, Q]`, additively -/
abbrev W : Type := Additive d.Wm

lemma nsmul7_W (x : d.W) : 7 • x = 0 := by
  change Additive.toMul (7 • x) = Additive.toMul 0
  rw [toMul_nsmul, toMul_zero]; exact d.pow7_W _

instance : Module F d.W := AddCommGroup.zmodModule d.nsmul7_W


instance [Finite P] : FiniteDimensional F d.W := Module.Finite.of_finite

/-! ### the commutator form -/

/-- `[x, y]` as an element of `[Q,Q]` -/
def cm (x y : ↥d.Q) : d.Wm := ⟨⁅(x : P), (y : P)⁆, commutator_mem_commutator x.2 y.2⟩

/-- `y ↦ [x, y]` -/
def cmR (x : ↥d.Q) : ↥d.Q →* d.Wm where
  toFun := d.cm x
  map_one' := by apply Subtype.ext; simp [cm]; rfl
  map_mul' y w := by apply Subtype.ext; exact d.comm_mul_right x.2 y.2 w.2

/-- `y ↦ [x, y]` on `Q/Z` -/
def cmRV (x : ↥d.Q) : d.Vm →* d.Wm :=
  QuotientGroup.lift _ (d.cmR x) (by
    intro y hy
    apply Subtype.ext
    change ⁅(x : P), (y : P)⁆ = 1
    rw [commutatorElement_eq_one_iff_mul_comm]
    exact (d.central (mem_subgroupOf.1 hy) x.2).symm)

lemma cmRV_mk (x y : ↥d.Q) : d.cmRV x (d.mkV y) = d.cm x y := rfl

/-- `x ↦ (y ↦ [x, y])` -/
def cmL : ↥d.Q →* (d.Vm →* d.Wm) where
  toFun := d.cmRV
  map_one' := by
    ext y; obtain ⟨y, rfl⟩ := d.mk_surj y
    apply Subtype.ext; simp [cmRV_mk, cm]; rfl
  map_mul' x x' := by
    ext y; obtain ⟨y, rfl⟩ := d.mk_surj y
    apply Subtype.ext
    exact d.comm_mul_left x.2 x'.2 y.2

/-- `β` on `Q/Z × Q/Z` (multiplicative) -/
def βm : d.Vm →* (d.Vm →* d.Wm) :=
  QuotientGroup.lift _ d.cmL (by
    intro x hx
    ext y; obtain ⟨y, rfl⟩ := d.mk_surj y
    apply Subtype.ext
    change ⁅(x : P), (y : P)⁆ = 1
    rw [commutatorElement_eq_one_iff_mul_comm]
    exact d.central (mem_subgroupOf.1 hx) y.2)

lemma βm_mk (x y : ↥d.Q) : d.βm (d.mkV x) (d.mkV y) = d.cm x y := rfl

/-- `β : V →ₗ V →ₗ W`, `β(xZ, yZ) = [x, y]` -/
def β : d.V →ₗ[F] d.V →ₗ[F] d.W :=
  AddMonoidHom.toZModLinearMap 7
    { toFun := fun x => AddMonoidHom.toZModLinearMap 7
        (MonoidHom.toAdditive (d.βm (Additive.toMul x)))
      map_zero' := by
        ext y
        change Additive.ofMul (d.βm (Additive.toMul 0) (Additive.toMul y)) = 0
        rw [toMul_zero, map_one, MonoidHom.one_apply]; rfl
      map_add' := by
        intro x x'; ext y
        change Additive.ofMul (d.βm (Additive.toMul (x + x')) (Additive.toMul y)) =
          Additive.ofMul (d.βm (Additive.toMul x) (Additive.toMul y)) +
          Additive.ofMul (d.βm (Additive.toMul x') (Additive.toMul y))
        rw [toMul_add, map_mul, MonoidHom.mul_apply]; rfl }

lemma β_v (x y : ↥d.Q) : d.β (d.v x) (d.v y) = Additive.ofMul (d.cm x y) := by
  change Additive.ofMul (d.βm (Additive.toMul (d.v x)) (Additive.toMul (d.v y))) = _
  rfl

lemma β_eq_zero {x y : ↥d.Q} : d.β (d.v x) (d.v y) = 0 ↔ (x : P) * y = y * x := by
  rw [β_v, ofMul_eq_zero, ← commutatorElement_eq_one_iff_mul_comm]
  constructor
  · intro h; exact congrArg Subtype.val h
  · intro h; exact Subtype.ext h

lemma β_alt (x : d.V) : d.β x x = 0 := by
  obtain ⟨q, rfl⟩ := d.v_surj x
  rw [β_eq_zero]

/-! ### the action of `P` -/

/-- conjugation by `p` on `Q/Z` -/
def actV (p : P) : d.Vm →* d.Vm := by
  haveI := d.Qn
  exact QuotientGroup.map _ _ (MulAut.conjNormal p : MulAut ↥d.Q).toMonoidHom (by
    intro x hx
    rw [mem_comap, mem_subgroupOf] at *
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conjNormal_apply]
    exact d.Zn.conj_mem _ hx p)

lemma actV_mk (p : P) (x : ↥d.Q) :
    d.actV p (d.mkV x) = d.mkV ⟨p * x * p⁻¹, by haveI := d.Qn; exact this.conj_mem _ x.2 p⟩ := rfl

/-- the representation of `P` on `V` -/
def ρV : Representation F P d.V where
  toFun p := AddMonoidHom.toZModLinearMap 7 (MonoidHom.toAdditive (d.actV p))
  map_one' := by
    ext x; obtain ⟨q, rfl⟩ := d.v_surj x
    change Additive.ofMul (d.actV 1 (d.mkV q)) = Additive.ofMul (d.mkV q)
    rw [actV_mk]; congr 2; apply Subtype.ext; simp
  map_mul' p p' := by
    ext x; obtain ⟨q, rfl⟩ := d.v_surj x
    change Additive.ofMul (d.actV (p * p') (d.mkV q)) =
      Additive.ofMul (d.actV p (d.actV p' (d.mkV q)))
    rw [actV_mk, actV_mk, actV_mk]; congr 2; apply Subtype.ext; simp; group

lemma ρV_v (p : P) (x : ↥d.Q) :
    d.ρV p (d.v x) = d.v ⟨p * x * p⁻¹, by haveI := d.Qn; exact this.conj_mem _ x.2 p⟩ := rfl

instance comm_normal : (⁅d.Q, d.Q⁆).Normal := by haveI := d.Qn; infer_instance

/-- the representation of `P` on `W` -/
def ρW : Representation F P d.W where
  toFun p := AddMonoidHom.toZModLinearMap 7
    (MonoidHom.toAdditive (MulAut.conjNormal (H := ⁅d.Q, d.Q⁆) p).toMonoidHom)
  map_one' := by
    ext x
    apply Subtype.ext
    change (1 : P) * _ * (1 : P)⁻¹ = _
    simp
  map_mul' p p' := by
    ext x
    apply Subtype.ext
    change (p * p') * _ * (p * p')⁻¹ = p * (p' * _ * p'⁻¹) * p⁻¹
    group

lemma β_equiv (p : P) (x y : d.V) : d.β (d.ρV p x) (d.ρV p y) = d.ρW p (d.β x y) := by
  obtain ⟨q, rfl⟩ := d.v_surj x
  obtain ⟨q', rfl⟩ := d.v_surj y
  rw [ρV_v, ρV_v, β_v, β_v]
  apply congrArg Additive.ofMul
  apply Subtype.ext
  change ⁅p * q * p⁻¹, p * q' * p⁻¹⁆ = p * ⁅(q : P), (q' : P)⁆ * p⁻¹
  simp only [commutatorElement_def]; group

/-! ### subgroups and subspaces -/

/-- the subspace `H/Z` of `V` for a subgroup `H` -/
def sub (H : Subgroup P) : Submodule F d.V :=
  AddSubgroup.toZModSubmodule 7 (Subgroup.toAddSubgroup ((H.subgroupOf d.Q).map d.mkV))

lemma mem_sub {H : Subgroup P} (hZH : d.Z ≤ H) (q : ↥d.Q) : d.v q ∈ d.sub H ↔ (q : P) ∈ H := by
  change d.mkV q ∈ (H.subgroupOf d.Q).map d.mkV ↔ _
  constructor
  · rintro ⟨q', hq', he⟩
    rw [d.mk_eq_mk] at he
    have : (q : P) = q' * ((q' : P)⁻¹ * q) := by group
    rw [this]; exact mul_mem (mem_subgroupOf.1 hq') (hZH he)
  · intro h; exact ⟨q, mem_subgroupOf.2 h, rfl⟩

/-- the subgroup of `P` lying over a subspace `S` -/
def pull (S : Submodule F d.V) : Subgroup P :=
  ((Subgroup.toAddSubgroup.symm S.toAddSubgroup).comap d.mkV).map d.Q.subtype

lemma mem_pull {S : Submodule F d.V} (q : ↥d.Q) : (q : P) ∈ d.pull S ↔ d.v q ∈ S := by
  constructor
  · rintro ⟨q', hq', he⟩
    have : q' = q := Subtype.ext he
    subst this; exact hq'
  · intro h; exact ⟨q, h, rfl⟩

lemma pull_le_Q (S : Submodule F d.V) : d.pull S ≤ d.Q := by
  rintro _ ⟨q, _, rfl⟩; exact q.2

lemma Z_le_pull (S : Submodule F d.V) : d.Z ≤ d.pull S := by
  intro x hx
  have := (d.mem_pull (S := S) ⟨x, d.Z_le_Q hx⟩).2
  apply this
  rw [(d.v_eq_zero).2 hx]; exact S.zero_mem

lemma sub_pull (S : Submodule F d.V) : d.sub (d.pull S) = S := by
  ext x
  obtain ⟨q, rfl⟩ := d.v_surj x
  rw [d.mem_sub (d.Z_le_pull S), d.mem_pull]

lemma card_Zt [Finite P] : Nat.card (d.Z.subgroupOf d.Q) = Nat.card d.Z :=
  Nat.card_congr (subgroupOfEquivOfLe d.Z_le_Q).toEquiv

lemma card_V [Finite P] : Nat.card d.V * Nat.card d.Z = Nat.card d.Q := by
  rw [← d.card_Zt]
  exact (card_eq_card_quotient_mul_card_subgroup _).symm

/-- `|H/Z| · |Z| = |H|` -/
lemma card_sub [Finite P] {H : Subgroup P} (hZH : d.Z ≤ H) (hHQ : H ≤ d.Q) :
    Nat.card (d.sub H) * Nat.card d.Z = Nat.card H := by
  set H' := H.subgroupOf d.Q
  set S := H'.map d.mkV
  have hS : Nat.card (d.sub H) = Nat.card S := rfl
  have hidx : S.index = H'.index := index_map_eq _ d.mk_surj (by
    intro x hx
    rw [MonoidHom.mem_ker, d.mk_eq_one] at hx
    exact mem_subgroupOf.2 (hZH hx))
  have h1 := S.card_mul_index
  have h2 := H'.card_mul_index
  have h3 := d.card_V
  have hH' : Nat.card H' = Nat.card H := Nat.card_congr (subgroupOfEquivOfLe hHQ).toEquiv
  have hV : Nat.card d.V = Nat.card d.Vm := rfl
  rw [hidx] at h1
  rw [hH'] at h2
  have hpos : 0 < H'.index := Nat.pos_of_ne_zero (index_ne_zero_of_finite)
  rw [hS]
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [mul_right_comm, h1, h2, ← h3, hV]

lemma finrank_eq [Finite P] (S : Submodule F d.V) : Nat.card S = 7 ^ finrank F S := by
  rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_zmod]

lemma finrank_W [Finite P] : Nat.card (⁅d.Q, d.Q⁆ : Subgroup P) = 7 ^ finrank F d.W := by
  have := Module.natCard_eq_pow_finrank (K := F) (V := d.W)
  rw [Nat.card_zmod] at this; exact this

end C2Data

/-- `p ∈ h^k M` for some `k`, when `M ⊴ P` has index 7 and `h ∉ M` -/
lemma exists_coset_of {P : Type*} [Group P] {M : Subgroup P} [M.Normal] (hM : M.index = 7)
    {h : P} (hh : h ∉ M) (p : P) : ∃ k : ℕ, (h ^ k)⁻¹ * p ∈ M := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hg1 : (h : P ⧸ M) ≠ 1 := by rw [Ne, QuotientGroup.eq_one_iff]; exact hh
  have hp := mem_zpowers_of_prime_card (hM : Nat.card (P ⧸ M) = 7) hg1 (g' := (p : P ⧸ M))
  have : Finite (P ⧸ M) := Nat.finite_of_card_ne_zero (by rw [show Nat.card (P ⧸ M) = 7 from hM]; norm_num)
  rw [← mem_powers_iff_mem_zpowers] at hp
  obtain ⟨k, hk⟩ := hp
  refine ⟨k, ?_⟩
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
    QuotientGroup.mk_pow, ← (hk : (h : P ⧸ M) ^ k = p), inv_mul_cancel]

lemma pow7_mem_of {P : Type*} [Group P] {M : Subgroup P} [M.Normal] (hM : M.index = 7) (h : P) :
    h ^ 7 ∈ M := by
  have : Finite (P ⧸ M) := Nat.finite_of_card_ne_zero (by rw [show Nat.card (P ⧸ M) = 7 from hM]; norm_num)
  have h1 := pow_card_eq_one' (G := P ⧸ M) (x := (h : P ⧸ M))
  rw [show Nat.card (P ⧸ M) = 7 from hM, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h1
  exact h1

/-- **The class-two bridge** (§9.1 + Lemma `key`, linear form): the group-theoretic class-two
situation contradicts `K7.class2_linear`. Stated for `|B| = 7^n` with `n ≤ 7`, `z < n`
(used with n = 7 and n = 6): `class2_linear` is applied with `z' = z + 7 - n`. -/
theorem class2_bridge {P : Type} [Group P] [Finite P] (hP : IsPGroup 7 P) (d : C2Data P)
    (n : ℕ) (hn : n ≤ 7) (z : ℕ) (hZc : Nat.card d.Z = 7 ^ z) (hz6 : z < n) (hW2 : 49 ≤ Nat.card (⁅d.Q, d.Q⁆ : Subgroup P))
    (M : Subgroup P) [hMn : M.Normal] (hMi : M.index = 7)
    (B : Subgroup P) (hBQ : B ≤ d.Q) (hZB : d.Z ≤ B) (hBab : IsAbelianSubgroup B)
    (hBc : Nat.card B = 7 ^ n) (hBn : NormalIn M B)
    (hspan : ∀ h ∉ M, d.Q ≤ ⨆ i : Fin 7, B.map (MulAut.conj (h ^ (i : ℕ))).toMonoidHom)
    (hcap : ∀ h ∉ M, (⨅ i : Fin 7, B.map (MulAut.conj (h ^ (i : ℕ))).toMonoidHom) ≤ d.Z)
    (hkey : ∀ K : Subgroup P, K.Normal → d.Z ≤ K → K ≤ d.Q → IsAbelianSubgroup K →
      Nat.card K ≠ 7 ^ n) : False := by
  haveI := d.Qn
  haveI := d.Zn
  have hZQ := d.Z_le_Q
  -- dimensions
  have hW2' : 2 ≤ finrank F d.W := by
    rw [d.finrank_W] at hW2
    by_contra h
    push_neg at h
    have : 7 ^ finrank F d.W ≤ 7 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hWz : finrank F d.W ≤ z := by
    have h1 := card_le_of_le (d.hcl)
    rw [d.finrank_W, hZc] at h1
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h1
  -- the conjugates of `B` contain `Z`
  have hZconj : ∀ g : P, d.Z ≤ B.map (MulAut.conj g).toMonoidHom := by
    intro g x hx
    refine ⟨g⁻¹ * x * g, hZB ?_, ?_⟩
    · simpa using d.Zn.conj_mem x hx g⁻¹
    · simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group
  have hconjQ : ∀ g : P, B.map (MulAut.conj g).toMonoidHom ≤ d.Q := by
    rintro g _ ⟨b, hb, rfl⟩
    exact d.Qn.conj_mem b (hBQ hb) g
  -- `V₀ = B/Z`
  have hV₀ : finrank F (d.sub B) = 7 - (z + (7 - n)) := by
    have h1 := d.card_sub hZB hBQ
    rw [d.finrank_eq, hZc, hBc, ← pow_add] at h1
    have := Nat.pow_right_injective (by norm_num : 2 ≤ 7) h1
    omega
  have hV₀iso : ∀ x ∈ d.sub B, ∀ y ∈ d.sub B, d.β x y = 0 := by
    intro x hx y hy
    obtain ⟨q, rfl⟩ := d.v_surj x
    obtain ⟨q', rfl⟩ := d.v_surj y
    rw [d.mem_sub hZB] at hx hy
    rw [d.β_eq_zero]; exact hBab _ hx _ hy
  have hV₀M : ∀ h ∈ M, ∀ x ∈ d.sub B, d.ρV h x ∈ d.sub B := by
    intro h hh x hx
    obtain ⟨q, rfl⟩ := d.v_surj x
    rw [d.mem_sub hZB] at hx
    rw [d.ρV_v, d.mem_sub hZB]
    exact hBn h hh _ hx
  -- maps of `V₀` under powers of `h`
  have hmap : ∀ (h : P) (i : ℕ), (d.sub B).map (d.ρV h ^ i) = d.sub (B.map (MulAut.conj (h ^ i)).toMonoidHom) := by
    intro h i
    ext x
    obtain ⟨q, rfl⟩ := d.v_surj x
    rw [d.mem_sub (hZconj _), ← map_pow]
    constructor
    · rintro ⟨y, hy, hyx⟩
      obtain ⟨q', rfl⟩ := d.v_surj y
      have hy : (q' : P) ∈ B := (d.mem_sub hZB q').1 hy
      rw [d.ρV_v] at hyx
      have hyx' := (congrArg Additive.toMul hyx)
      change d.mkV _ = d.mkV q at hyx'
      rw [d.mk_eq_mk] at hyx'
      have : (q : P) = (h ^ i * q' * (h ^ i)⁻¹) * ((h ^ i * q' * (h ^ i)⁻¹)⁻¹ * q) := by group
      rw [this]
      refine mul_mem ⟨q', hy, rfl⟩ (hZconj _ hyx')
    · rintro ⟨b, hb, hbq⟩
      have hbQ : b ∈ d.Q := hBQ hb
      refine ⟨d.v ⟨b, hbQ⟩, (d.mem_sub hZB _).2 hb, ?_⟩
      rw [d.ρV_v]
      exact congrArg (fun q => d.v q) (Subtype.ext (by rw [← hbq]; rfl))
  have hspan' : ∀ h ∉ M, (⨆ i : Fin 7, (d.sub B).map ((d.ρV h) ^ (i : ℕ))) = ⊤ := by
    intro h hh
    rw [eq_top_iff]
    intro x _
    obtain ⟨q, rfl⟩ := d.v_surj x
    have hle : (⨆ i : Fin 7, B.map (MulAut.conj (h ^ (i : ℕ))).toMonoidHom) ≤
        d.pull (⨆ i : Fin 7, (d.sub B).map ((d.ρV h) ^ (i : ℕ))) := by
      refine iSup_le fun i => ?_
      intro y hy
      have hyQ := hconjQ _ hy
      rw [show y = ((⟨y, hyQ⟩ : ↥d.Q) : P) from rfl, d.mem_pull]
      apply (le_iSup (fun i : Fin 7 => (d.sub B).map ((d.ρV h) ^ (i : ℕ))) i)
      rw [hmap, d.mem_sub (hZconj _)]; exact hy
    exact (d.mem_pull q).1 (hle (hspan h hh q.2))
  have hcap' : ∀ h ∉ M, (⨅ i : Fin 7, (d.sub B).map ((d.ρV h) ^ (i : ℕ))) = ⊥ := by
    intro h hh
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨q, rfl⟩ := d.v_surj x
    rw [Submodule.mem_bot, d.v_eq_zero]
    apply hcap h hh
    rw [mem_iInf]
    intro i
    have := (Submodule.mem_iInf _).1 hx i
    rw [hmap, d.mem_sub (hZconj _)] at this
    exact this
  -- Lemma `key`
  have hkey' : ¬ ∃ U : Submodule F d.V, finrank F U = 7 - (z + (7 - n)) ∧ (∀ g, ∀ x ∈ U, d.ρV g x ∈ U) ∧
      ∀ x ∈ U, ∀ y ∈ U, d.β x y = 0 := by
    rintro ⟨U, hUd, hUinv, hUiso⟩
    apply hkey (d.pull U) ?_ (d.Z_le_pull U) (d.pull_le_Q U) ?_ ?_
    · constructor
      intro x hx p
      have hxQ := d.pull_le_Q U hx
      have := (d.mem_pull (S := U) ⟨x, hxQ⟩).1 hx
      have h2 := hUinv p _ this
      rw [d.ρV_v] at h2
      exact (d.mem_pull (S := U) _).2 h2
    · intro x hx y hy
      have h1 := (d.mem_pull (S := U) ⟨x, d.pull_le_Q U hx⟩).1 hx
      have h2 := (d.mem_pull (S := U) ⟨y, d.pull_le_Q U hy⟩).1 hy
      exact (d.β_eq_zero).1 (hUiso _ h1 _ h2)
    · have h1 := d.card_sub (d.Z_le_pull U) (d.pull_le_Q U)
      rw [d.sub_pull, d.finrank_eq, hUd, hZc, ← pow_add] at h1
      rw [← h1]; congr 1; omega
  have hMtop : M ≠ ⊤ := by
    intro h; rw [h, index_top] at hMi; omega
  have hgen : ∀ h ∉ M, closure (insert h (M : Set P)) = ⊤ := by
    intro h hh
    rw [eq_top_iff]
    intro p _
    obtain ⟨k, hk⟩ := exists_coset_of hMi hh p
    have : p = h ^ k * ((h ^ k)⁻¹ * p) := by group
    rw [this]
    exact mul_mem (pow_mem (subset_closure (Set.mem_insert _ _)) k)
      (subset_closure (Set.mem_insert_of_mem _ hk))
  exact class2_linear hP d.ρV d.ρW d.β d.β_alt d.β_equiv (z + (7 - n)) hW2' (by omega) (by omega)
    M hMn hMtop hgen
    (pow7_mem_of hMi) (d.sub B) hV₀ hV₀iso hV₀M hspan' hcap' hkey'

end K7.Grp
