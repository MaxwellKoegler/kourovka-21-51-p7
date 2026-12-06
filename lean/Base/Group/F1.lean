import Mathlib
/-!
# (F1) for finite `p`-groups: normal subgroups of every intermediate order

If `H ≤ N` are normal subgroups of a finite `p`-group `G` and `|H| ∣ p^k ∣ |N|`, there is a normal
subgroup `K` of `G` with `H ≤ K ≤ N` and `|K| = p^k`.  (The paper's (F1): a chain of `G`-normal
subgroups from `1` to `N` with factors of order `p`, used through this consequence, also in its
relative form `Z ≤ B' ≤ BZ`.)
-/
open Subgroup

namespace K7.Grp

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]

/-- one step: a normal `H < N` has a normal `H'` with `H ≤ H' ≤ N`, `|H'| = |H| * p`. -/
lemma exists_normal_step (hG : IsPGroup p G) {H N : Subgroup G} [hH : H.Normal] [hN : N.Normal]
    (hHN : H ≤ N) (hne : H ≠ N) :
    ∃ H' : Subgroup G, H'.Normal ∧ H ≤ H' ∧ H' ≤ N ∧ Nat.card H' = Nat.card H * p := by
  classical
  have hQ : IsPGroup p (G ⧸ H) := hG.to_quotient H
  haveI : Group.IsNilpotent (G ⧸ H) := hQ.isNilpotent
  let f := QuotientGroup.mk' H
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective H
  haveI hNb : (N.map f).Normal := hN.map f hf
  have hNne : N.map f ≠ ⊥ := by
    intro h
    apply hne
    apply le_antisymm hHN
    intro x hx
    have : f x ∈ N.map f := mem_map_of_mem f hx
    rw [h, mem_bot] at this
    simpa [f] using this
  have hL := Group.IsNilpotent.inf_center_ne_bot_of_normal hNne
  set L := N.map f ⊓ center (G ⧸ H)
  have hLp : IsPGroup p L := hQ.to_subgroup L
  have hcard : p ∣ Nat.card L := by
    rcases hLp.card_eq_or_dvd with h | h
    · exact absurd ((card_eq_one).1 h) hL
    · exact h
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := L) p hcard
  let Z := zpowers (z : G ⧸ H)
  have hZc : Z ≤ center (G ⧸ H) := (zpowers_le).2 (mem_inf.1 z.2).2
  haveI hZn : Z.Normal := normal_of_le_center hZc
  have hZN : Z ≤ N.map f := (zpowers_le).2 (mem_inf.1 z.2).1
  refine ⟨Z.comap f, hZn.comap f, ?_, ?_, ?_⟩
  · intro x hx
    show f x ∈ Z
    rw [show f x = 1 from (QuotientGroup.eq_one_iff x).2 hx]
    exact one_mem _
  · calc Z.comap f ≤ (N.map f).comap f := comap_mono hZN
      _ = N := by
        rw [comap_map_eq, QuotientGroup.ker_mk']
        exact sup_eq_left.2 hHN
  · have h1 := QuotientGroup.card_preimage_mk H (Z : Set (G ⧸ H))
    have h2 : Nat.card Z = p := by
      rw [Nat.card_zpowers, Subgroup.orderOf_coe, hz]
    have h3 : Nat.card (Z : Set (G ⧸ H)) = p := h2
    rw [h3] at h1
    exact h1

theorem exists_normal_between (hG : IsPGroup p G) {H N : Subgroup G} [H.Normal] [N.Normal]
    (hHN : H ≤ N) {k : ℕ} (hH : Nat.card H ∣ p ^ k) (hN : p ^ k ∣ Nat.card N) :
    ∃ K : Subgroup G, K.Normal ∧ H ≤ K ∧ K ≤ N ∧ Nat.card K = p ^ k := by
  induction hd : Nat.card N - Nat.card H using Nat.strong_induction_on generalizing H with
  | _ d ih =>
  by_cases hk : Nat.card H = p ^ k
  · exact ⟨H, inferInstance, le_rfl, hHN, hk⟩
  have hne : H ≠ N := by
    rintro rfl; exact hk (Nat.dvd_antisymm hH hN)
  obtain ⟨H', hH'n, hHH', hH'N, hcard⟩ := exists_normal_step hG hHN hne
  obtain ⟨a, ha⟩ := (hG.to_subgroup H).exists_card_eq
  have hak : a ≤ k := (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).1 (ha ▸ hH)
  have hak' : a ≠ k := fun h => hk (by rw [ha, h])
  have hH'k : Nat.card H' ∣ p ^ k := by
    rw [hcard, ha, ← pow_succ]
    exact Nat.pow_dvd_pow p (by omega)
  have hlt : Nat.card H < Nat.card H' := by
    rw [hcard]; exact lt_mul_of_one_lt_right Nat.card_pos hp.out.one_lt
  have hle : Nat.card H' ≤ Nat.card N := Subgroup.card_le_of_le hH'N
  obtain ⟨K, hK, h1, h2, h3⟩ := ih (Nat.card N - Nat.card H') (by omega) hH'N hH'k rfl
  exact ⟨K, hK, hHH'.trans h1, h2, h3⟩

/-- (F1) with `H = ⊥`. -/
theorem exists_normal_le (hG : IsPGroup p G) {N : Subgroup G} [N.Normal] {k : ℕ}
    (hN : p ^ k ∣ Nat.card N) : ∃ K : Subgroup G, K.Normal ∧ K ≤ N ∧ Nat.card K = p ^ k := by
  obtain ⟨K, hK, -, h2, h3⟩ := exists_normal_between hG bot_le (by simp) hN
  exact ⟨K, hK, h2, h3⟩

end K7.Grp
