import Base.Group.Minimality
/-!
# Relative (F1) inside `M`, and Lemma `ZinB` (abstract form)
-/
open Subgroup Kourovka

namespace K7.Grp

variable {P : Type*} [Group P] [Finite P] {p : ℕ} [hp : Fact p.Prime]

/-- relative (F1) inside a subgroup `M`: `H ≤ X ≤ M` both normalised by `M`,
`|H| ∣ p^k ∣ |X|` ⟹ an `M`-normal `B'` with `H ≤ B' ≤ X`, `|B'| = p^k`. -/
lemma exists_normalIn_between (hP : IsPGroup p P) {M H X : Subgroup P} (hHX : H ≤ X)
    (hXM : X ≤ M) (hH : NormalIn M H) (hX : NormalIn M X) {k : ℕ}
    (hHk : Nat.card H ∣ p ^ k) (hk : p ^ k ∣ Nat.card X) :
    ∃ B' : Subgroup P, H ≤ B' ∧ B' ≤ X ∧ NormalIn M B' ∧ Nat.card B' = p ^ k := by
  have norm_of : ∀ Y : Subgroup P, NormalIn M Y → (Y.subgroupOf M).Normal := fun Y hY =>
    ⟨fun n hn g => by
      rw [mem_subgroupOf] at hn ⊢
      simpa using hY g g.2 n hn⟩
  haveI := norm_of H hH
  haveI := norm_of X hX
  have hcard : ∀ Y : Subgroup P, Y ≤ M → Nat.card (Y.subgroupOf M) = Nat.card Y := fun Y hY =>
    Nat.card_congr (subgroupOfEquivOfLe hY).toEquiv
  obtain ⟨K, hK, hHK, hKX, hKc⟩ := exists_normal_between (hP.to_subgroup M)
    (H := H.subgroupOf M) (N := X.subgroupOf M) (fun x hx => mem_subgroupOf.2 (hHX (mem_subgroupOf.1 hx)))
    (by rw [hcard H (hHX.trans hXM)]; exact hHk) (by rw [hcard X hXM]; exact hk)
  refine ⟨K.map M.subtype, ?_, ?_, ?_, ?_⟩
  · intro h hh
    exact ⟨⟨h, hHX.trans hXM hh⟩, hHK (mem_subgroupOf.2 hh), rfl⟩
  · rintro _ ⟨k, hk, rfl⟩
    exact mem_subgroupOf.1 (hKX hk)
  · rintro m hm _ ⟨k, hk, rfl⟩
    exact ⟨⟨m, hm⟩ * k * ⟨m, hm⟩⁻¹, hK.conj_mem k hk ⟨m, hm⟩, by simp⟩
  · rw [card_map_of_injective M.subtype_injective, hKc]

/-- **Lemma `ZinB`** (abstract form): if `B ⊴ M` is abelian of order `p^n`, and `Z ⊴ P`,
`Z ≤ M`, is abelian, commutes with `B`, and `|Z| ≤ p^n`, then there is an abelian `B' ⊴ M` with
`Z ≤ B' ≤ BZ` and `|B'| = p^n`. -/
theorem exists_config_above {M B Z : Subgroup P} (hP : IsPGroup p P) (hBM : B ≤ M)
    (hBn : NormalIn M B) (hBab : IsAbelianSubgroup B) [hZ : Z.Normal] (hZM : Z ≤ M)
    (hZab : IsAbelianSubgroup Z) (hZB : ∀ z ∈ Z, ∀ b ∈ B, z * b = b * z) {n : ℕ}
    (hBc : Nat.card B = p ^ n) (hZc : Nat.card Z ≤ p ^ n) :
    ∃ B' : Subgroup P, Z ≤ B' ∧ B' ≤ B ⊔ Z ∧ NormalIn M B' ∧ IsAbelianSubgroup B' ∧
      Nat.card B' = p ^ n := by
  have hX : NormalIn M (B ⊔ Z) := by
    intro g hg x hx
    obtain ⟨b, hb, z, hz, rfl⟩ := mem_sup_of_normal_right.1 hx
    have : g * (b * z) * g⁻¹ = (g * b * g⁻¹) * (g * z * g⁻¹) := by group
    rw [this]
    exact mul_mem (mem_sup_left (hBn g hg b hb)) (mem_sup_right (hZ.conj_mem z hz g))
  have hXab : IsAbelianSubgroup (B ⊔ Z) := by
    intro x hx y hy
    obtain ⟨b, hb, z, hz, rfl⟩ := mem_sup_of_normal_right.1 hx
    obtain ⟨b', hb', z', hz', rfl⟩ := mem_sup_of_normal_right.1 hy
    have h1 := hZB z hz b' hb'
    have h2 := hZB z' hz' b hb
    have h3 := hBab b hb b' hb'
    have h4 := hZab z hz z' hz'
    calc b * z * (b' * z') = b * (z * b') * z' := by group
      _ = b * b' * (z * z') := by rw [h1]; group
      _ = b' * b * (z' * z) := by rw [h3, h4]
      _ = b' * (z' * b) * z := by rw [h2]; group
      _ = b' * z' * (b * z) := by group
  have hZn : NormalIn M Z := fun g _ z hz => hZ.conj_mem z hz g
  obtain ⟨a, ha⟩ := (hP.to_subgroup Z).exists_card_eq
  obtain ⟨c, hc⟩ := (hP.to_subgroup (B ⊔ Z)).exists_card_eq
  have hBX : Nat.card B ≤ Nat.card (B ⊔ Z : Subgroup P) := card_le_of_le le_sup_left
  rw [hBc, hc] at hBX
  rw [ha] at hZc
  have han : a ≤ n := (Nat.pow_le_pow_iff_right hp.out.one_lt).1 hZc
  have hnc : n ≤ c := (Nat.pow_le_pow_iff_right hp.out.one_lt).1 hBX
  obtain ⟨B', h1, h2, h3, h4⟩ := exists_normalIn_between hP (le_sup_right : Z ≤ B ⊔ Z)
    (sup_le hBM hZM) hZn hX (k := n) (by rw [ha]; exact Nat.pow_dvd_pow p han)
    (by rw [hc]; exact Nat.pow_dvd_pow p hnc)
  exact ⟨B', h1, h2, h3, fun x hx y hy => hXab x (h2 hx) y (h2 hy), h4⟩

end K7.Grp
