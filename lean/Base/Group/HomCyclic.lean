import Mathlib
/-!
# `|Hom(A, C)| ≤ |A|` for a finite abelian `A` and a finite cyclic `C`

Via characters: `C` embeds into `ℂˣ` (roots of unity), and a finite abelian group has at most
`|A|` complex characters (`AddChar.card_addChar_le`, linear independence of characters).
-/
namespace K7.Grp

theorem card_hom_cyclic_le (A C : Type*) [CommGroup A] [Finite A] [Group C] [Finite C]
    [IsCyclic C] : Nat.card (A →* C) ≤ Nat.card A := by
  classical
  have hm : Nat.card C ≠ 0 := Nat.card_pos.ne'
  haveI : NeZero (Nat.card C) := ⟨hm⟩
  have hcard : Nat.card C = Nat.card (rootsOfUnity (Nat.card C) ℂ) := by
    rw [Complex.card_rootsOfUnity]
  let e : C ≃* rootsOfUnity (Nat.card C) ℂ := mulEquivOfCyclicCardEq hcard
  let Φ : (A →* C) → AddChar (Additive A) ℂ := fun f =>
    { toFun := fun x => (((e (f (Additive.toMul x)) : ℂˣ)) : ℂ)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun x y => by simp }
  have hΦ : Function.Injective Φ := by
    intro f g h
    ext x
    have := DFunLike.congr_fun h (Additive.ofMul x)
    simp only [Φ, AddChar.coe_mk] at this
    exact e.injective (Subtype.ext (Units.ext this))
  haveI : Fintype (Additive A) := Fintype.ofFinite _
  calc Nat.card (A →* C) ≤ Nat.card (AddChar (Additive A) ℂ) :=
        Nat.card_le_card_of_injective Φ hΦ
    _ = Fintype.card (AddChar (Additive A) ℂ) := Nat.card_eq_fintype_card
    _ ≤ Fintype.card (Additive A) := AddChar.card_addChar_le _ _
    _ = Nat.card A := by rw [← Nat.card_eq_fintype_card]; rfl

end K7.Grp

namespace K7.Grp
open Subgroup
open scoped commutatorElement

/-- **Corollary `cyclic`, counting core**: if `A, B ≤ Q` are abelian, `⁅A, Q⁆` is central in `Q`
and cyclic, then `|B : B ∩ C(A)| ≤ |A : A ∩ B|`, i.e. `|B| · |A ∩ B| ≤ |A| · |B ∩ C(A)|`. -/
theorem cyclic_count {P : Type*} [Group P] [Finite P] {Q A B : Subgroup P} (hAQ : A ≤ Q)
    (hBQ : B ≤ Q) (hAab : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x)
    (hBab : ∀ x ∈ B, ∀ y ∈ B, x * y = y * x)
    (hcen : ∀ c ∈ ⁅A, Q⁆, ∀ q ∈ Q, c * q = q * c) [IsCyclic ↥(⁅A, Q⁆ : Subgroup P)] :
    Nat.card B * Nat.card (A ⊓ B : Subgroup P) ≤
      Nat.card A * Nat.card (B ⊓ centralizer (A : Set P) : Subgroup P) := by
  classical
  set C := ⁅A, Q⁆
  have hCQ : C ≤ Q := commutator_le.2 fun a ha q hq => by
    rw [commutatorElement_def]
    exact mul_mem (mul_mem (mul_mem (hAQ ha) hq) (inv_mem (hAQ ha))) (inv_mem hq)
  letI : CommGroup A :=
    { (inferInstance : Group A) with mul_comm := fun x y => Subtype.ext (hAab x x.2 y y.2) }
  letI : CommGroup C :=
    { (inferInstance : Group C) with mul_comm := fun x y => Subtype.ext (hcen x x.2 y (hCQ y.2)) }
  -- `φ_b(a) = ⁅a, (b : P)⁆`
  let φ : B → (A →* C) := fun b =>
    { toFun := fun a => ⟨⁅(a : P), (b : P)⁆, commutator_mem_commutator a.2 (hBQ b.2)⟩
      map_one' := by ext; simp
      map_mul' := fun a a' => by
        ext
        simp only [Subgroup.coe_mul]
        have h1 : ⁅(a : P) * a', (b : P)⁆ = ((a : P) * ⁅(a' : P), (b : P)⁆ * (a : P)⁻¹) * ⁅(a : P), (b : P)⁆ := by
          simp only [commutatorElement_def]; group
        have h2 : (a : P) * ⁅(a' : P), (b : P)⁆ * (a : P)⁻¹ = ⁅(a' : P), (b : P)⁆ := by
          rw [← hcen _ (commutator_mem_commutator a'.2 (hBQ b.2)) _ (hAQ a.2)]; group
        rw [h1, h2]
        exact hcen _ (commutator_mem_commutator a'.2 (hBQ b.2)) _
          (hCQ (commutator_mem_commutator a.2 (hBQ b.2))) }
  let Ψ : B →* (A →* C) :=
    { toFun := φ
      map_one' := by ext a; simp [φ]
      map_mul' := fun b b' => by
        ext a
        simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.mul_apply, Subgroup.coe_mul]
        have h1 : ⁅(a : P), (b : P) * b'⁆ = ⁅(a : P), (b : P)⁆ * ((b : P) * ⁅(a : P), (b' : P)⁆ * (b : P)⁻¹) := by
          simp only [commutatorElement_def]; group
        rw [h1, ← hcen _ (commutator_mem_commutator a.2 (hBQ b'.2)) _ (hBQ b.2)]
        group }
  set N : Subgroup A := (A ⊓ B).subgroupOf A
  have hN : ∀ f ∈ Ψ.range, ∀ x ∈ N, f x = 1 := by
    rintro _ ⟨b, rfl⟩ x hx
    rw [mem_subgroupOf] at hx
    ext
    show ⁅(x : P), (b : P)⁆ = 1
    rw [commutatorElement_eq_one_iff_mul_comm]
    exact hBab _ (mem_inf.1 hx).2 _ b.2
  -- the range injects into `Hom(A/N, C)`
  let ι : Ψ.range → (A ⧸ N →* C) := fun f => QuotientGroup.lift N f.1 (fun x hx => MonoidHom.mem_ker.2 (hN f.1 f.2 x hx))
  have hι : Function.Injective ι := by
    intro f f' h
    apply Subtype.ext
    ext a
    have := DFunLike.congr_fun h (QuotientGroup.mk a)
    simp only [ι] at this
    rw [QuotientGroup.lift_mk, QuotientGroup.lift_mk] at this
    exact congrArg Subtype.val this
  haveI : Finite (A ⧸ N →* C) := Finite.of_injective _ (DFunLike.coe_injective (F := A ⧸ N →* C))
  have hrange : Nat.card Ψ.range ≤ Nat.card (A ⧸ N) :=
    (Nat.card_le_card_of_injective ι hι).trans (card_hom_cyclic_le _ _)
  have hB := card_eq_card_quotient_mul_card_subgroup Ψ.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange Ψ).toEquiv] at hB
  have hA := card_eq_card_quotient_mul_card_subgroup N
  have hNc : Nat.card N = Nat.card (A ⊓ B : Subgroup P) :=
    Nat.card_congr (subgroupOfEquivOfLe inf_le_left).toEquiv
  have hker : Nat.card Ψ.ker = Nat.card (B ⊓ centralizer (A : Set P) : Subgroup P) := by
    have : Ψ.ker = (B ⊓ centralizer (A : Set P)).subgroupOf B := by
      ext b
      rw [MonoidHom.mem_ker, mem_subgroupOf, mem_inf]
      constructor
      · intro h
        refine ⟨b.2, mem_centralizer_iff.2 fun a ha => ?_⟩
        have := DFunLike.congr_fun h ⟨a, ha⟩
        have h' : ⁅a, (b : P)⁆ = 1 := congrArg Subtype.val this
        exact (commutatorElement_eq_one_iff_mul_comm).1 h'
      · rintro ⟨-, hb⟩
        ext a
        show ⁅(a : P), (b : P)⁆ = 1
        rw [commutatorElement_eq_one_iff_mul_comm]
        exact mem_centralizer_iff.1 hb a a.2
    rw [this]
    exact Nat.card_congr (subgroupOfEquivOfLe inf_le_left).toEquiv
  rw [hker] at hB
  rw [hNc] at hA
  rw [hB, hA]
  calc Nat.card Ψ.range * Nat.card (B ⊓ centralizer (A : Set P) : Subgroup P) *
        Nat.card (A ⊓ B : Subgroup P)
      ≤ Nat.card (A ⧸ N) * Nat.card (B ⊓ centralizer (A : Set P) : Subgroup P) *
        Nat.card (A ⊓ B : Subgroup P) := by gcongr
    _ = _ := by ring

end K7.Grp
