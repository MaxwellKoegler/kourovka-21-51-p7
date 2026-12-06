import Base.Group.F1
import Base.Statement
/-!
# Lemma `minimality` (§7.2) in abstract form

The paper's proof uses only: `B ⊴ M` abelian (and admissible), `E = C_Q(A)` and `A` normal in `P`,
`A ≤ E`, `E` centralises `A`, `A ≤ M`, and the minimality of `(M, B)` in the form "no admissible
abelian `B' ⊴ M` of order `|B|` lies in `E`".  Under these hypotheses
`|B : B ∩ E| > |A : A ∩ B|`, stated multiplicatively as `|B ∩ E| · |A| < |B| · |A ∩ B|`.
-/
open Subgroup Kourovka

namespace K7.Grp

variable {P : Type*} [Group P] [Finite P] {p : ℕ} [hp : Fact p.Prime]

/-- `B` is normalised by `M` -/
def NormalIn (M B : Subgroup P) : Prop := ∀ m ∈ M, ∀ b ∈ B, m * b * m⁻¹ ∈ B

/-- `|H ⊔ N| · |N ⊓ H| = |H| · |N|` for `N` normal -/
lemma card_sup_mul_card_inf (H N : Subgroup P) [N.Normal] :
    Nat.card (H ⊔ N : Subgroup P) * Nat.card (N ⊓ H : Subgroup P) = Nat.card H * Nat.card N := by
  have h1 := relIndex_mul_card N (H ⊔ N)
  have h2 := relIndex_mul_card N H
  rw [relIndex_sup_right, inf_eq_left.2 le_sup_right] at h1
  rw [← h1, ← h2]; ring

/-- an `M`-normal subgroup `X ≤ M` of a `p`-group contains `M`-normal subgroups of every order
`p^k ∣ |X|` -/
lemma exists_normalIn_le (hP : IsPGroup p P) {M X : Subgroup P} (hXM : X ≤ M) (hX : NormalIn M X)
    {k : ℕ} (hk : p ^ k ∣ Nat.card X) :
    ∃ B' : Subgroup P, B' ≤ X ∧ NormalIn M B' ∧ Nat.card B' = p ^ k := by
  haveI hN : (X.subgroupOf M).Normal := ⟨fun n hn g => by
    rw [mem_subgroupOf] at hn ⊢
    simpa using hX g g.2 n hn⟩
  have hcard : Nat.card (X.subgroupOf M) = Nat.card X :=
    Nat.card_congr (subgroupOfEquivOfLe hXM).toEquiv
  obtain ⟨K, hK, hKX, hKc⟩ := exists_normal_le (hP.to_subgroup M) (N := X.subgroupOf M)
    (hcard ▸ hk)
  refine ⟨K.map M.subtype, ?_, ?_, ?_⟩
  · rintro _ ⟨k, hk, rfl⟩
    exact mem_subgroupOf.1 (hKX hk)
  · rintro m hm _ ⟨k, hk, rfl⟩
    refine ⟨⟨m, hm⟩ * k * ⟨m, hm⟩⁻¹, hK.conj_mem k hk ⟨m, hm⟩, ?_⟩
    simp
  · rw [card_map_of_injective M.subtype_injective, hKc]

theorem minimality {M B E A : Subgroup P} (hP : IsPGroup p P)
    (hBM : B ≤ M) (hBn : NormalIn M B) (hBab : IsAbelianSubgroup B)
    [hE : E.Normal] [hA : A.Normal] (hAab : IsAbelianSubgroup A) (hAE : A ≤ E) (hAM : A ≤ M)
    (hEc : ∀ e ∈ E, ∀ a ∈ A, e * a = a * e)
    (Adm : Subgroup P → Prop) (hadm : ∀ B', B' ≤ (B ⊓ E) ⊔ A → Adm B')
    (hmin : ∀ B', B' ≤ M → NormalIn M B' → IsAbelianSubgroup B' → Adm B' →
      Nat.card B' = Nat.card B → ¬ B' ≤ E) :
    Nat.card (B ⊓ E : Subgroup P) * Nat.card A < Nat.card B * Nat.card (A ⊓ B : Subgroup P) := by
  set X := (B ⊓ E) ⊔ A with hXdef
  have hXc := card_sup_mul_card_inf (B ⊓ E) A
  have hinf : A ⊓ (B ⊓ E) = A ⊓ B := by
    apply le_antisymm
    · exact inf_le_inf_left _ inf_le_left
    · exact le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans hAE))
  rw [hinf] at hXc
  have hpos : 0 < Nat.card (A ⊓ B : Subgroup P) := Nat.card_pos
  by_contra hcon
  push_neg at hcon
  -- `|X| ≥ |B|`
  have hXB : Nat.card B ≤ Nat.card X := by
    by_contra h
    push_neg at h
    have := Nat.mul_lt_mul_of_pos_right h hpos
    rw [hXc] at this
    omega
  obtain ⟨n, hn⟩ := (hP.to_subgroup B).exists_card_eq
  obtain ⟨m, hm⟩ := (hP.to_subgroup X).exists_card_eq
  have hnm : n ≤ m := by
    rw [hn, hm] at hXB
    exact (Nat.pow_le_pow_iff_right hp.out.one_lt).1 hXB
  have hdvd : p ^ n ∣ Nat.card X := hm ▸ Nat.pow_dvd_pow p hnm
  have hXM : X ≤ M := sup_le (inf_le_left.trans hBM) hAM
  have hXn : NormalIn M X := by
    intro g hg x hx
    obtain ⟨b, hb, a, ha, rfl⟩ := mem_sup_of_normal_right.1 hx
    have : g * (b * a) * g⁻¹ = (g * b * g⁻¹) * (g * a * g⁻¹) := by group
    rw [this]
    exact mul_mem (mem_sup_left ⟨hBn g hg b (mem_inf.1 hb).1, hE.conj_mem b (mem_inf.1 hb).2 g⟩)
      (mem_sup_right (hA.conj_mem a ha g))
  have hXab : IsAbelianSubgroup X := by
    intro x hx y hy
    obtain ⟨b, hb, a, ha, rfl⟩ := mem_sup_of_normal_right.1 hx
    obtain ⟨b', hb', a', ha', rfl⟩ := mem_sup_of_normal_right.1 hy
    have h1 : a * b' = b' * a := (hEc b' (mem_inf.1 hb').2 a ha).symm
    have h2 : a' * b = b * a' := (hEc b (mem_inf.1 hb).2 a' ha').symm
    have h3 : b * b' = b' * b := hBab b (mem_inf.1 hb).1 b' (mem_inf.1 hb').1
    have h4 : a * a' = a' * a := hAab a ha a' ha'
    calc b * a * (b' * a') = b * (a * b') * a' := by group
      _ = b * b' * (a * a') := by rw [h1]; group
      _ = b' * b * (a' * a) := by rw [h3, h4]
      _ = b' * (a' * b) * a := by rw [h2]; group
      _ = b' * a' * (b * a) := by group
  obtain ⟨B', hB'X, hB'n, hB'c⟩ := exists_normalIn_le hP hXM hXn hdvd
  apply hmin B' (hB'X.trans hXM) hB'n (fun x hx y hy => hXab x (hB'X hx) y (hB'X hy))
    (hadm B' hB'X) (by rw [hB'c, hn])
  exact hB'X.trans (sup_le (inf_le_right) hAE)

end K7.Grp

namespace K7.Grp

variable {P : Type*} [Group P] [Finite P] {p : ℕ} [hp : Fact p.Prime]

/-- **Lemma `T1`** (abstract form): if `A ⊴ P` is abelian of order `p^k`, `A ≤ Q ⊴ P`, every abelian
subgroup of `Q` is admissible, and no admissible abelian normal subgroup of `P` has order
`p^(k+1)`, then `C_Q(A) = A`. -/
theorem centralizer_eq_self {Q A : Subgroup P} (hP : IsPGroup p P) [Q.Normal] [hA : A.Normal]
    (hAQ : A ≤ Q) (hAab : IsAbelianSubgroup A) {k : ℕ} (hAc : Nat.card A = p ^ k)
    (Adm : Subgroup P → Prop) (hadm : ∀ K, K ≤ Q → IsAbelianSubgroup K → Adm K)
    (hno : ∀ K : Subgroup P, K.Normal → IsAbelianSubgroup K → Adm K → Nat.card K ≠ p ^ (k + 1)) :
    centralizer (A : Set P) ⊓ Q = A := by
  set C := centralizer (A : Set P) ⊓ Q
  have hAC : A ≤ C := le_inf (fun x hx => mem_centralizer_iff.2 fun y hy => hAab y hy x hx) hAQ
  by_contra hne
  have hlt : A < C := lt_of_le_of_ne hAC (Ne.symm hne)
  obtain ⟨m, hm⟩ := (hP.to_subgroup C).exists_card_eq
  have hAlt : Nat.card A < Nat.card C := Subgroup.card_lt_of_lt hlt
  have hkm : k + 1 ≤ m := by
    rw [hAc, hm] at hAlt
    exact (Nat.pow_lt_pow_iff_right hp.out.one_lt).1 hAlt
  obtain ⟨K, hKn, hAK, hKC, hKc⟩ := exists_normal_between hP hAC
    (k := k + 1) (by rw [hAc]; exact Nat.pow_dvd_pow p (Nat.le_succ k))
    (by rw [hm]; exact Nat.pow_dvd_pow p hkm)
  have hKab : IsAbelianSubgroup K := by
    haveI : (A.subgroupOf K).Normal := hA.subgroupOf K
    have hq : Nat.card (K ⧸ A.subgroupOf K) = p := by
      have h1 := card_eq_card_quotient_mul_card_subgroup (A.subgroupOf K)
      have h2 : Nat.card (A.subgroupOf K) = Nat.card A :=
        Nat.card_congr (subgroupOfEquivOfLe hAK).toEquiv
      rw [h2, hKc, hAc, pow_succ'] at h1
      exact (Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos k) h1.symm)
    haveI : IsCyclic (K ⧸ A.subgroupOf K) := isCyclic_of_prime_card (hp := hp) hq
    have hker : (QuotientGroup.mk' (A.subgroupOf K)).ker ≤ center K := by
      rw [QuotientGroup.ker_mk']
      intro a ha
      rw [mem_subgroupOf] at ha
      rw [mem_center_iff]
      intro g
      apply Subtype.ext
      have := mem_centralizer_iff.1 (mem_inf.1 (hKC g.2)).1 a ha
      simpa using this.symm
    intro x hx y hy
    have := commutative_of_cyclic_center_quotient _ hker ⟨x, hx⟩ ⟨y, hy⟩
    simpa using congrArg Subtype.val this
  exact hno K hKn hKab (hadm K (hKC.trans inf_le_right) hKab) hKc

end K7.Grp
