import Base.Group.Class2N7
import Base.Statement
/-!
# n = 7: the minimal-counterexample reduction (§7.1)

`NoMinConfig7`: in a finite 7-group with no normal admissible subgroup of order `7^7`, there is
no minimal configuration with `Z(Q) ≤ B`. We prove
* `n7_of_noMinConfig : NoMinConfig7 → AssertionA 7 7 ∧ AssertionB 7 7` (least counterexample;
  configurations exist since a maximal subgroup of a `p`-group is normal of index `p` and,
  by minimality of `P`, contains a normal admissible subgroup of order `7^7`; a configuration with
  `|Q|` least exists; Lemma `ZinB` (`ZinB7`) gives `Z(Q) ≤ B`);
* `noMinConfig7_of`: `NoMinConfig7` follows from the two remaining n = 7 steps, stated as
  hypotheses: `Class2Step7` (classes 3–5 are impossible, i.e. `[Q,Q] ≤ Z(Q)`, Props
  n7class5/4/3) and `VelemStep7` (Lemma `Velem` in case (a)), using `class2_n7`.
-/
open Subgroup Kourovka

namespace K7.Grp

/-- no minimal configuration with `Z(Q) ≤ B` in a group without normal admissible `7^7` -/
def NoMinConfig7 : Prop :=
  ∀ (P : Type) [Group P] [Finite P], IsPGroup 7 P → ∀ e : Bool,
    (∀ K : Subgroup P, K.Normal → Adm e K → Nat.card K ≠ 7 ^ 7) →
    ∀ c : Config P e 7, c.IsMinimal → c.ZQ ≤ c.B → False

/-- Props n7class5, n7class4, n7class3 (to be formalized): a minimal configuration with
`Z(Q) ≤ B` has `Q` of class `≤ 2` -/
def Class2Step7 : Prop :=
  ∀ (P : Type) [Group P] [Finite P], IsPGroup 7 P → ∀ e : Bool,
    (∀ K : Subgroup P, K.Normal → Adm e K → Nat.card K ≠ 7 ^ 7) →
    ∀ c : Config P e 7, c.IsMinimal → c.ZQ ≤ c.B → ⁅c.Q, c.Q⁆ ≤ c.ZQ

/-- Lemma `Velem`, case (a) (to be formalized): then `Q/Z(Q)` has exponent 7 -/
def VelemStep7 : Prop :=
  ∀ (P : Type) [Group P] [Finite P], IsPGroup 7 P →
    (∀ K : Subgroup P, K.Normal → Adm false K → Nat.card K ≠ 7 ^ 7) →
    ∀ c : Config P false 7, c.IsMinimal → c.ZQ ≤ c.B → ⁅c.Q, c.Q⁆ ≤ c.ZQ →
      ∀ x ∈ c.Q, x ^ 7 ∈ c.ZQ

theorem noMinConfig7_of (h2 : Class2Step7) (hv : VelemStep7) : NoMinConfig7 := by
  intro P _ _ hP e hno c hm hZB
  have hcl := h2 P hP e hno c hm hZB
  cases e with
  | true => exact Config.class2_n7_b hP c hm hno hZB hcl
  | false => exact Config.class2_n7 hP c hm hno hZB hcl (hv P hP hno c hm hZB hcl)

/-- `S e P`: Assertion (a) (`e = false`) or (b) (`e = true`) for `P` at `n = 7` -/
def S7 (e : Bool) (P : Type) [Group P] : Prop :=
  (∃ A : Subgroup P, Adm e A ∧ Nat.card A = 7 ^ 7) →
    ∃ A : Subgroup P, A.Normal ∧ Adm e A ∧ Nat.card A = 7 ^ 7

/-- maximal subgroups of finite `p`-groups are normal of index `p` -/
lemma coatom_normal_index {P : Type} [Group P] [Finite P] (hP : IsPGroup 7 P) {M : Subgroup P}
    (hM : IsCoatom M) : M.Normal ∧ M.index = 7 := by
  haveI : Group.IsNilpotent P := hP.isNilpotent
  exact ⟨Group.normalizerCondition_of_isNilpotent.normal_of_coatom M hM,
    hP.isCoatom_iff_index_eq_prime.1 hM⟩

/-- a configuration with `|Q|` least exists as soon as one exists -/
lemma exists_minimal {P : Type} [Group P] [Finite P] {e : Bool} (c : Config P e 7) :
    ∃ c₀ : Config P e 7, c₀.IsMinimal := by
  classical
  have hex : ∃ k, ∃ c' : Config P e 7, Nat.card c'.Q = k := ⟨_, c, rfl⟩
  obtain ⟨c₀, hc₀⟩ := Nat.find_spec hex
  refine ⟨c₀, fun c' => ?_⟩
  rw [hc₀]
  exact Nat.find_min' hex ⟨c', rfl⟩

theorem S7_of_noMinConfig (h : NoMinConfig7) (e : Bool) :
    ∀ (n : ℕ) (P : Type) [Group P] [Finite P], Nat.card P = n → IsPGroup 7 P → S7 e P := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P _ _ hn hP ⟨A, hA, hAc⟩
  by_contra hno'
  have hno : ∀ K : Subgroup P, K.Normal → Adm e K → Nat.card K ≠ 7 ^ 7 :=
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
  have hBc : Nat.card B = 7 ^ 7 := by
    rw [card_map_of_injective M.subtype_injective, hB'c]
  obtain ⟨g, hg⟩ : ∃ g, g ∉ M := by
    by_contra hall
    push_neg at hall
    exact hMc.1 (eq_top_iff.2 fun x _ => hall x)
  let c : Config P e 7 := ⟨M, hMn, hMi, B, hBM, hBn, hBadm, hBc, g, hg⟩
  obtain ⟨c₀, hc₀⟩ := exists_minimal c
  obtain ⟨c₁, -, -, hQ, hc₁, hZB⟩ := Config.ZinB7 hP c₀ hc₀ hno
  have hZ : c₁.ZQ = c₀.ZQ := by unfold Config.ZQ; rw [hQ]
  exact h P hP e hno c₁ hc₁ (hZ ▸ hZB)

/-- **n = 7 assembly**: `NoMinConfig7` implies both assertions of the Main Theorem for `n = 7`. -/
theorem n7_of_noMinConfig (h : NoMinConfig7) : AssertionA 7 7 ∧ AssertionB 7 7 := by
  constructor
  · intro P _ _ hP ⟨A, hA, hAc⟩
    obtain ⟨K, hKn, hK, hKc⟩ := S7_of_noMinConfig h false _ P rfl hP ⟨A, ⟨hA, by simp⟩, hAc⟩
    exact ⟨K, hKn, hK.1, hKc⟩
  · intro P _ _ hP ⟨A, hA, hAc⟩
    obtain ⟨K, hKn, hK, hKc⟩ := S7_of_noMinConfig h true _ P rfl hP
      ⟨A, ⟨hA.1, fun _ => hA.2⟩, hAc⟩
    exact ⟨K, hKn, ⟨hK.1, hK.2 rfl⟩, hKc⟩

/-- **n = 7**, conditional on the two steps not yet formalized (classes 3–5; `Velem` (a)). -/
theorem n7_of_steps (h2 : Class2Step7) (hv : VelemStep7) : AssertionA 7 7 ∧ AssertionB 7 7 :=
  n7_of_noMinConfig (noMinConfig7_of h2 hv)

end K7.Grp
