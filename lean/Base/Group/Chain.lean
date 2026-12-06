import Base.Group.Filtration
/-!
# Counting along a chain of subgroups

In a finite `p`-group, if `x_k ∉ H ⊔ ⟨x_j : k < j < m⟩` for all `k < m`, then
`|H ⊔ ⟨x_0, …, x_{m-1}⟩| ≥ p^m |H|`. This replaces the paper's support/projection argument in
Lemma `n7top` (and Lemma 3.3).
-/
open Subgroup

namespace K7.Grp

variable {P : Type*} [Group P] [Finite P] {p : ℕ} [hp : Fact p.Prime]

lemma card_mul_le_of_lt (hP : IsPGroup p P) {H K : Subgroup P} (hHK : H < K) :
    p * Nat.card H ≤ Nat.card K := by
  obtain ⟨a, ha⟩ := (hP.to_subgroup H).exists_card_eq
  obtain ⟨b, hb⟩ := (hP.to_subgroup K).exists_card_eq
  have hlt := Subgroup.card_lt_of_lt hHK
  rw [ha, hb] at hlt ⊢
  have : a < b := (Nat.pow_lt_pow_iff_right hp.out.one_lt).1 hlt
  rw [← pow_succ']
  exact Nat.pow_le_pow_right hp.out.pos this

theorem card_chain (hP : IsPGroup p P) (H : Subgroup P) (x : ℕ → P) (m : ℕ)
    (hx : ∀ k < m, x k ∉ H ⊔ closure (x '' Set.Ico (k + 1) m)) :
    p ^ m * Nat.card H ≤ Nat.card (H ⊔ closure (x '' Set.Iio m) : Subgroup P) := by
  have key : ∀ d, d ≤ m → p ^ d * Nat.card H ≤
      Nat.card (H ⊔ closure (x '' Set.Ico (m - d) m) : Subgroup P) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have hk : m - (d + 1) < m := by omega
      set k := m - (d + 1)
      have hk1 : k + 1 = m - d := by omega
      have hsub : H ⊔ closure (x '' Set.Ico (k + 1) m) ≤ H ⊔ closure (x '' Set.Ico k m) :=
        sup_le_sup_left (Subgroup.closure_mono (Set.image_mono (Set.Ico_subset_Ico_left (Nat.le_succ k)))) _
      have hmem : x k ∈ H ⊔ closure (x '' Set.Ico k m) :=
        mem_sup_right (subset_closure ⟨k, ⟨le_rfl, hk⟩, rfl⟩)
      have hlt : H ⊔ closure (x '' Set.Ico (k + 1) m) < H ⊔ closure (x '' Set.Ico k m) :=
        lt_of_le_of_ne hsub (fun h => hx k hk (h ▸ hmem))
      have := card_mul_le_of_lt hP hlt
      rw [hk1] at this
      calc p ^ (d + 1) * Nat.card H = p * (p ^ d * Nat.card H) := by ring
        _ ≤ p * Nat.card (H ⊔ closure (x '' Set.Ico (m - d) m) : Subgroup P) :=
          Nat.mul_le_mul_left _ (ih (by omega))
        _ ≤ _ := this
  have := key m le_rfl
  have hI : Set.Ico (m - m) m = Set.Iio m := by ext j; simp
  rwa [hI] at this

end K7.Grp
