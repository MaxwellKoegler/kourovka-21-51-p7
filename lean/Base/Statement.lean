import Mathlib
/-!
# Kourovka Problem 21.51 at p = 7, n ∈ {6, 7}: the formal statement

Paper: Koegler–Sharma–Maddox, "Normal abelian subgroups of order 7^6 and 7^7 in finite 7-groups",
doi:10.5281/zenodo.24819256.

This file *states* the Main Theorem (`MainTheorem`); it is proved as `Kourovka.mainTheorem` in
`Base/Group/N6/Main6.lean` (see STATUS.md). As a sanity check of the definitions we prove the
trivial case `n = 1`.
-/

namespace Kourovka

variable {G : Type*} [Group G]

/-- `A` is abelian. -/
def IsAbelianSubgroup (A : Subgroup G) : Prop := ∀ x ∈ A, ∀ y ∈ A, x * y = y * x

/-- `A` is elementary abelian of exponent dividing `p`. -/
def IsElemAbelianSubgroup (p : ℕ) (A : Subgroup G) : Prop :=
  IsAbelianSubgroup A ∧ ∀ x ∈ A, x ^ p = 1

lemma isAbelianSubgroup_iff (A : Subgroup G) : IsAbelianSubgroup A ↔ IsMulCommutative A := by
  constructor
  · intro h; exact ⟨⟨fun a b => Subtype.ext (h a a.2 b b.2)⟩⟩
  · intro h x hx y hy
    have := h.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩
    simpa using congrArg Subtype.val this

/-- Problem 21.51(a) for `(p, n)`: every finite `p`-group with an abelian subgroup of order `p^n`
has a normal abelian subgroup of order `p^n`. -/
def AssertionA (p n : ℕ) : Prop :=
  ∀ (P : Type) [Group P] [Finite P], IsPGroup p P →
    (∃ A : Subgroup P, IsAbelianSubgroup A ∧ Nat.card A = p ^ n) →
    ∃ A : Subgroup P, A.Normal ∧ IsAbelianSubgroup A ∧ Nat.card A = p ^ n

/-- Problem 21.51(b) for `(p, n)`, elementary abelian version. -/
def AssertionB (p n : ℕ) : Prop :=
  ∀ (P : Type) [Group P] [Finite P], IsPGroup p P →
    (∃ A : Subgroup P, IsElemAbelianSubgroup p A ∧ Nat.card A = p ^ n) →
    ∃ A : Subgroup P, A.Normal ∧ IsElemAbelianSubgroup p A ∧ Nat.card A = p ^ n

/-- **Main Theorem** of the paper (statement; proved as `Kourovka.mainTheorem` in
`Base/Group/N6/Main6.lean`). -/
def MainTheorem : Prop :=
  AssertionA 7 6 ∧ AssertionB 7 6 ∧ AssertionA 7 7 ∧ AssertionB 7 7

/-! ### Sanity check: `n = 1` (any prime `p`) -/

lemma exists_central_of_order (p : ℕ) [hp : Fact p.Prime] (P : Type) [Group P] [Finite P]
    (hP : IsPGroup p P) (hnt : Nontrivial P) :
    ∃ A : Subgroup P, A.Normal ∧ IsElemAbelianSubgroup p A ∧ Nat.card A = p := by
  have hZ : Nontrivial (Subgroup.center P) := hP.center_nontrivial
  have hZp : IsPGroup p (Subgroup.center P) := hP.to_subgroup _
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center P) p
    (by
      obtain ⟨k, hk⟩ := hZp.exists_card_eq
      have h1 : 1 < Nat.card (Subgroup.center P) := Finite.one_lt_card_iff_nontrivial.2 hZ
      have : k ≠ 0 := by rintro rfl; rw [hk, pow_zero] at h1; exact lt_irrefl _ h1
      rw [hk]; exact dvd_pow_self p this)
  refine ⟨Subgroup.zpowers (g : P), ?_, ⟨?_, ?_⟩, ?_⟩
  · constructor
    intro x hx y
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
    have hc : ∀ z : P, z * (g : P) = (g : P) * z := fun z => (Subgroup.mem_center_iff.1 g.2 z)
    rw [show y * (g : P) ^ k * y⁻¹ = (g : P) ^ k by
      rw [(Commute.zpow_right (hc y) k).eq]; group]
    exact Subgroup.zpow_mem_zpowers _ k
  · intro x hx y hy
    obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
    obtain ⟨b, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
    rw [← zpow_add, ← zpow_add, add_comm]
  · intro x hx
    obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    have : (g : P) ^ p = 1 := by
      have := pow_orderOf_eq_one g; rw [hg] at this; simpa using congrArg Subtype.val this
    rw [this, one_zpow]
  · rw [Nat.card_zpowers, Subgroup.orderOf_coe, hg]

theorem assertionB_one (p : ℕ) [Fact p.Prime] : AssertionB p 1 := by
  intro P _ _ hP ⟨A, _, hA⟩
  have hnt : Nontrivial P := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have : Nat.card A ≤ 1 := by
      exact Finite.card_le_one_iff_subsingleton.2 inferInstance
    rw [hA, pow_one] at this
    exact absurd this (by have := (Fact.out : p.Prime).two_le; omega)
  obtain ⟨B, hB, hBe, hBc⟩ := exists_central_of_order p P hP hnt
  exact ⟨B, hB, hBe, by rw [hBc, pow_one]⟩

theorem assertionA_one (p : ℕ) [Fact p.Prime] : AssertionA p 1 := by
  intro P _ _ hP ⟨A, _, hA⟩
  have hnt : Nontrivial P := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have : Nat.card A ≤ 1 := by
      exact Finite.card_le_one_iff_subsingleton.2 inferInstance
    rw [hA, pow_one] at this
    exact absurd this (by have := (Fact.out : p.Prime).two_le; omega)
  obtain ⟨B, hB, hBe, hBc⟩ := exists_central_of_order p P hP hnt
  exact ⟨B, hB, hBe.1, by rw [hBc, pow_one]⟩

end Kourovka
