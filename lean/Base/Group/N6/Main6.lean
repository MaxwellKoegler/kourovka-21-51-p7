import Base.Group.N6.Class5_6
import Base.Group.N6.Class4_6
import Base.Group.N6.Class3_6
import Base.Group.N6.Class2_6
/-!
# n = 6: assembly, and the Main Theorem

`noMinConfig6`: a minimal configuration (n = 6) with `Z(Q) ≤ B` in a 7-group without normal
admissible subgroups of order `7^6` does not exist (class `≤ 4` by `class5_6`, then `class4_6`,
`class3_6`, and class two by `class2_n6`/`class2_n6_b` with `velem6`).
`S6_all`: least counterexample by strong induction on `|P|` (as `S7_of_noMinConfig`).
**`n6 : AssertionA 7 6 ∧ AssertionB 7 6`** and **`Kourovka.mainTheorem : Kourovka.MainTheorem`**.
-/
open Subgroup Kourovka
open scoped commutatorElement

namespace K7.Grp

theorem noMinConfig6 (P : Type) [Group P] [Finite P] (hP : IsPGroup 7 P) (e : Bool)
    (hno : ∀ K : Subgroup P, K.Normal → Adm e K → Nat.card K ≠ 7 ^ 6)
    (c : Config P e 6) (hm : c.IsMinimal) (hZB : c.ZQ ≤ c.B) : False := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h5 := class5_6 hP c hno hZB
  have h4 := class4_6 hP c hno hZB h5
  have h3 := class3_6 hP c hm hno hZB h4
  have hcl : ⁅c.Q, c.Q⁆ ≤ c.ZQ := fun x hx =>
    c.mem_ZQ.2 ⟨lcs_le_Q _ 1 hx, central_of_lcs h3 hx⟩
  cases e with
  | true => exact Config.class2_n6_b hP c hm hno hZB hcl
  | false => exact Config.class2_n6 hP c hm hno hZB hcl (velem6 hP hno c hm hZB hcl)

/-- `S6 e P`: Assertion (a) (`e = false`) or (b) (`e = true`) for `P` at `n = 6` -/
def S6 (e : Bool) (P : Type) [Group P] : Prop :=
  (∃ A : Subgroup P, Adm e A ∧ Nat.card A = 7 ^ 6) →
    ∃ A : Subgroup P, A.Normal ∧ Adm e A ∧ Nat.card A = 7 ^ 6

theorem S6_all (e : Bool) :
    ∀ (n : ℕ) (P : Type) [Group P] [Finite P], Nat.card P = n → IsPGroup 7 P → S6 e P := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P _ _ hn hP ⟨A, hA, hAc⟩
  by_contra hno'
  have hno : ∀ K : Subgroup P, K.Normal → Adm e K → Nat.card K ≠ 7 ^ 6 :=
    fun K hK hadm hKc => hno' ⟨K, hK, hadm, hKc⟩
  -- `A` lies in a maximal subgroup `M`
  have hAtop : A ≠ ⊤ := by
    rintro rfl; exact hno ⊤ inferInstance hA hAc
  obtain ⟨M, hMc, hAM⟩ := (eq_top_or_exists_le_coatom A).resolve_left hAtop
  obtain ⟨hMn, hMi⟩ := coatom_normal_index hP hMc
  -- by minimality of `P`, `M` has a normal admissible subgroup of order `7^7`
  have hMlt : Nat.card M < n := by
    have := card_lt_of_lt (lt_top_iff_ne_top.2 hMc.1)
    rwa [card_top, hn] at this
  obtain ⟨B', hB'n, hB'adm, hB'c⟩ := ih _ hMlt M rfl (hP.to_subgroup M)
    ⟨A.subgroupOf M,
      ⟨fun x _ y _ => Subtype.ext (hA.1 x.1 ‹_› y.1 ‹_›),
        fun he x hx => Subtype.ext (by simpa using hA.2 he x.1 hx)⟩,
      by rw [← hAc]; exact Nat.card_congr (subgroupOfEquivOfLe hAM).toEquiv⟩
  set B := B'.map M.subtype
  have hBM : B ≤ M := by rintro _ ⟨b, _, rfl⟩; exact b.2
  have hBn : NormalIn M B := by
    rintro m hm _ ⟨b, hb, rfl⟩
    exact ⟨⟨m, hm⟩ * b * ⟨m, hm⟩⁻¹, hB'n.conj_mem b hb _, by simp⟩
  have hBadm : Adm e B := by
    refine ⟨?_, fun he => ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact congrArg Subtype.val (hB'adm.1 x hx y hy)
    · rintro _ ⟨x, hx, rfl⟩
      have := congrArg Subtype.val (hB'adm.2 he x hx)
      simpa using this
  have hBc : Nat.card B = 7 ^ 6 := by
    rw [card_map_of_injective M.subtype_injective, hB'c]
  obtain ⟨g, hg⟩ : ∃ g, g ∉ M := by
    by_contra hall
    push_neg at hall
    exact hMc.1 (eq_top_iff.2 fun x _ => hall x)
  let c : Config P e 6 := ⟨M, hMn, hMi, B, hBM, hBn, hBadm, hBc, g, hg⟩
  obtain ⟨c₀, hc₀⟩ := exists_minimal_n c
  obtain ⟨c₁, -, -, hQ, hc₁, hZB⟩ := Config.ZinB6 hP c₀ hc₀ hno
  have hZ : c₁.ZQ = c₀.ZQ := by unfold Config.ZQ; rw [hQ]
  exact noMinConfig6 P hP e hno c₁ hc₁ (hZ ▸ hZB)

/-- **Theorem (n = 6)**: Assertions A and B of Kourovka 21.51 for `p = 7`, `n = 6`. -/
theorem n6 : AssertionA 7 6 ∧ AssertionB 7 6 := by
  constructor
  · intro P _ _ hP ⟨A, hA, hAc⟩
    obtain ⟨K, hKn, hK, hKc⟩ := S6_all false _ P rfl hP ⟨A, ⟨hA, by simp⟩, hAc⟩
    exact ⟨K, hKn, hK.1, hKc⟩
  · intro P _ _ hP ⟨A, hA, hAc⟩
    obtain ⟨K, hKn, hK, hKc⟩ := S6_all true _ P rfl hP ⟨A, ⟨hA.1, fun _ => hA.2⟩, hAc⟩
    exact ⟨K, hKn, ⟨hK.1, hK.2 rfl⟩, hKc⟩

end K7.Grp

namespace Kourovka

/-- **Main Theorem** (Koegler–Sharma–Maddox): Kourovka 21.51 (a) and (b) hold for `p = 7` and
`n ∈ {6, 7}`. -/
theorem mainTheorem : MainTheorem :=
  ⟨K7.Grp.n6.1, K7.Grp.n6.2, K7.Grp.n7.1, K7.Grp.n7.2⟩

end Kourovka
