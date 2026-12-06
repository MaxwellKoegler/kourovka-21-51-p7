import Base.Group.Chain
import Base.Group.F1
/-!
# Lemma `n7top`: the top layers of the intersection filtration (n = 7)

Abstract hypotheses: `B : ZMod 7 → Subgroup P` abelian, normalised by `Q = ⨆ B_i`, permuted
cyclically by `g` (`x ∈ B_i ↔ g x g⁻¹ ∈ B_{i+1}`); `|L₄| ≤ 7^6`; `Q`, `L₄` normal in `P`;
`|Q| ≥ 7^7`; and no abelian normal `K ≤ Q` of order `7^7` (the paper's (eq n7); in case (b)
abelian subgroups of `Q` are admissible by (F3′)). Conclusion: `L₅ = L₇`, `L₆ = L₇`, and `L₇`
is central in `Q`. The paper's projection/support count is replaced by `card_chain`.
-/
open Subgroup
open scoped commutatorElement

namespace K7.Grp

variable {P : Type*} [Group P] [Finite P]

lemma natCast_inj7 {j k : ℕ} (hj : j < 7) (hk : k < 7) (h : (j : ZMod 7) = k) : j = k := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hk] at h

lemma conj_mem_iff {B : ZMod 7 → Subgroup P} {g : P}
    (hg : ∀ i x, x ∈ B i ↔ g * x * g⁻¹ ∈ B (i + 1)) (k : ℕ) (i : ZMod 7) (x : P) :
    x ∈ B i ↔ g ^ k * x * (g ^ k)⁻¹ ∈ B (i + k) := by
  induction k generalizing i x with
  | zero => simp
  | succ k ih =>
    rw [ih, hg, show g * (g ^ k * x * (g ^ k)⁻¹) * g⁻¹ = g ^ (k + 1) * x * (g ^ (k + 1))⁻¹ by
      group, Nat.cast_succ, add_assoc]

lemma Lr_seven (B : ZMod 7 → Subgroup P) : Lr B 7 = BI B Finset.univ := by
  apply le_antisymm
  · refine iSup_le fun I => ?_
    rw [Finset.eq_univ_of_card I.1 (by rw [I.2]; rfl)]
  · have := BI_le_Lr B (Finset.univ : Finset (ZMod 7))
    rwa [Finset.card_univ, ZMod.card] at this

lemma mem_Lr_seven {B : ZMod 7 → Subgroup P} {x : P} : x ∈ Lr B 7 ↔ ∀ i, x ∈ B i := by
  rw [Lr_seven, mem_BI]; simp

lemma Lr_succ_le (B : ZMod 7 → Subgroup P) {r : ℕ} (hr : 1 ≤ r) : Lr B (r + 1) ≤ Lr B r := by
  refine iSup_le fun I => ?_
  obtain ⟨i, hi⟩ := Finset.card_pos.1 (by rw [I.2]; omega : 0 < I.1.card)
  have hc : (I.1.erase i).card = r := by rw [Finset.card_erase_of_mem hi, I.2]; rfl
  refine le_trans ?_ (hc ▸ BI_le_Lr B (I.1.erase i))
  intro x hx
  rw [mem_BI] at hx ⊢
  intro j hj; exact hx j (Finset.mem_of_mem_erase hj)

lemma Lr_le_of_le {B : ZMod 7 → Subgroup P} {r s : ℕ} (hr : 1 ≤ r) (h : r ≤ s) :
    Lr B s ≤ Lr B r := by
  induction s, h using Nat.le_induction with
  | base => exact le_rfl
  | succ s hs ih => exact (Lr_succ_le B (by omega)).trans ih

lemma mem_Lr_of_forall {B : ZMod 7 → Subgroup P} {x : P} (J : Finset (ZMod 7))
    (hx : ∀ i ∈ J, x ∈ B i) : x ∈ Lr B J.card := BI_le_Lr B J (mem_BI.2 hx)

/-- a group `K ⊇ L` with `|K| = p·|L|` and `L` central in `K` is abelian -/
lemma abelian_of_central_index {p : ℕ} [hp : Fact p.Prime] {K L : Subgroup P} (hLK : L ≤ K)
    (hcard : Nat.card K = p * Nat.card L) (hc : ∀ l ∈ L, ∀ k ∈ K, l * k = k * l) :
    ∀ x ∈ K, ∀ y ∈ K, x * y = y * x := by
  haveI : (L.subgroupOf K).Normal := by
    constructor
    intro n hn g
    rw [mem_subgroupOf] at hn ⊢
    have : ((g * n * g⁻¹ : K) : P) = n := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      rw [← hc n hn g g.2]; group
    rw [this]; exact hn
  have hq : Nat.card (K ⧸ L.subgroupOf K) = p := by
    have h1 := card_eq_card_quotient_mul_card_subgroup (L.subgroupOf K)
    have h2 : Nat.card (L.subgroupOf K) = Nat.card L :=
      Nat.card_congr (subgroupOfEquivOfLe hLK).toEquiv
    rw [h2, hcard] at h1
    exact (Nat.eq_of_mul_eq_mul_right Nat.card_pos h1.symm)
  haveI : IsCyclic (K ⧸ L.subgroupOf K) := isCyclic_of_prime_card (hp := hp) hq
  have hker : (QuotientGroup.mk' (L.subgroupOf K)).ker ≤ center K := by
    rw [QuotientGroup.ker_mk']
    intro a ha
    rw [mem_subgroupOf] at ha
    rw [mem_center_iff]
    intro g
    apply Subtype.ext
    simpa using (hc a ha g g.2).symm
  intro x hx y hy
  have := commutative_of_cyclic_center_quotient _ hker ⟨x, hx⟩ ⟨y, hy⟩
  simpa using congrArg Subtype.val this

lemma card_erase7 (i : ZMod 7) : (Finset.univ.erase i).card = 6 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]

/-- Step `L₆ = L₇` of Lemma `n7top` -/
theorem L6_le_L7 [Fact (Nat.Prime 7)] (hP : IsPGroup 7 P) {B : ZMod 7 → Subgroup P} {g : P}
    (hg : ∀ i x, x ∈ B i ↔ g * x * g⁻¹ ∈ B (i + 1)) (hL4 : Nat.card (Lr B 4) ≤ 7 ^ 6) :
    Lr B 6 ≤ Lr B 7 := by
  refine iSup_le fun I => ?_
  intro x hx
  by_contra hx7
  rw [mem_BI] at hx
  obtain ⟨u, hu⟩ : ∃ u, u ∉ I.1 := by
    by_contra h
    push_neg at h
    have h1 := I.2
    rw [Finset.eq_univ_of_forall h, Finset.card_univ, ZMod.card] at h1
    omega
  have hI : ∀ i, i ≠ u → i ∈ I.1 := by
    have hsub : I.1 ⊆ Finset.univ.erase u := fun i hi =>
      Finset.mem_erase.2 ⟨fun h => hu (h ▸ hi), Finset.mem_univ _⟩
    have hcard : (Finset.univ.erase u).card ≤ I.1.card := by rw [card_erase7, I.2]
    have := Finset.eq_of_subset_of_card_le hsub hcard
    intro i hi; rw [this]; exact Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩
  have hxi : ∀ i, i ≠ u → x ∈ B i := fun i hi => hx i (hI i hi)
  have hxu : x ∉ B u := fun h => hx7 (mem_Lr_seven.2 fun i => by
    by_cases hi : i = u
    · exact hi ▸ h
    · exact hxi i hi)
  set y : ℕ → P := fun k => g ^ k * x * (g ^ k)⁻¹ with hy
  have hy_mem : ∀ k : ℕ, ∀ i, i ≠ u + k → y k ∈ B i := by
    intro k i hi
    have := (conj_mem_iff hg k (i - k) x).1 (hxi _ (by intro h; apply hi; rw [← h]; ring))
    simpa using this
  have hy_not : ∀ k : ℕ, y k ∉ B (u + k) := fun k h => hxu ((conj_mem_iff hg k u x).2 h)
  have hchain := card_chain hP (Lr B 7) y 7 (by
    intro k hk hmem
    have hle : Lr B 7 ⊔ closure (y '' Set.Ico (k + 1) 7) ≤ B (u + k) := by
      refine sup_le (fun z hz => mem_Lr_seven.1 hz _) ((closure_le _).2 ?_)
      rintro _ ⟨j, hj, rfl⟩
      apply hy_mem
      intro h
      have h' : (k : ZMod 7) = j := add_left_cancel h
      have := natCast_inj7 hk hj.2 h'
      have := hj.1
      omega
    exact hy_not k (hle hmem))
  have hle4 : Lr B 7 ⊔ closure (y '' Set.Iio 7) ≤ Lr B 4 := by
    refine sup_le (Lr_le_of_le (by norm_num) (by norm_num)) ((closure_le _).2 ?_)
    rintro _ ⟨k, _, rfl⟩
    have := mem_Lr_of_forall (B := B) (Finset.univ.erase (u + k))
      (fun i hi => hy_mem k i (Finset.ne_of_mem_erase hi))
    rw [card_erase7] at this
    exact Lr_le_of_le (B := B) (by norm_num) (by norm_num) this
  have h1 : 1 ≤ Nat.card (Lr B 7) := Nat.card_pos
  have := (hchain.trans (card_le_of_le hle4)).trans hL4
  have : 7 ^ 7 ≤ 7 ^ 6 := le_trans (Nat.le_mul_of_pos_right _ h1) this
  norm_num at this

lemma card_compl2 {I : Finset (ZMod 7)} (h : I.card = 5) : Iᶜ.card = 2 := by
  rw [Finset.card_compl, ZMod.card, h]

/-- **Lemma `n7top`** (abstract form): `L₅ = L₆ = L₇` and `L₇` is central in `Q`. -/
theorem top_layers [Fact (Nat.Prime 7)] (hP : IsPGroup 7 P) {B : ZMod 7 → Subgroup P}
    {Q : Subgroup P} (hQ : Q = ⨆ i, B i) (hn : ∀ i, NormBy Q (B i))
    (hab : ∀ i, ∀ x ∈ B i, ∀ y ∈ B i, x * y = y * x) {g : P}
    (hg : ∀ i x, x ∈ B i ↔ g * x * g⁻¹ ∈ B (i + 1)) (hL4 : Nat.card (Lr B 4) ≤ 7 ^ 6)
    [hQn : Q.Normal] [hL4n : (Lr B 4).Normal] (hQ7 : 7 ^ 7 ≤ Nat.card Q)
    (hno : ∀ K : Subgroup P, K.Normal → K ≤ Q → (∀ x ∈ K, ∀ y ∈ K, x * y = y * x) →
      Q.lowerCentralSeries 6 = ⊥ → Nat.card K ≠ 7 ^ 7) :
    Lr B 5 = Lr B 7 ∧ Lr B 6 = Lr B 7 ∧ ∀ x ∈ Lr B 7, ∀ q ∈ Q, x * q = q * x := by
  have hBQ : ∀ i, B i ≤ Q := fun i => hQ ▸ le_iSup B i
  have hA : Lr B 6 = Lr B 7 := le_antisymm (L6_le_L7 hP hg hL4) (Lr_succ_le B (by norm_num))
  have hQL1 : Q ≤ Lr B 1 := lcs_le_Lr hQ hn hab 0
  have hcent : ∀ x ∈ Lr B 7, ∀ q ∈ Q, x * q = q * x := by
    intro x hx q hq
    have hxB := mem_Lr_seven.1 hx
    have : Q ≤ centralizer {x} := by
      rw [hQ]; refine iSup_le fun i => ?_
      intro b hb
      rw [mem_centralizer_iff]
      intro z hz
      rw [Set.mem_singleton_iff.1 hz]
      exact (hab i x (hxB i) b hb)
    exact mem_centralizer_iff.1 (this hq) x rfl
  have hB : Lr B 5 ≤ Lr B 6 := by
    refine iSup_le fun I => ?_
    intro x hx
    by_contra hx6
    rw [mem_BI] at hx
    obtain ⟨u, v, huv, hUV⟩ := Finset.card_eq_two.1 (card_compl2 I.2)
    have hxi : ∀ i, i ≠ u → i ≠ v → x ∈ B i := by
      intro i hiu hiv
      apply hx i
      by_contra h
      have : i ∈ I.1ᶜ := Finset.mem_compl.2 h
      rw [hUV] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      tauto
    have hxu : x ∉ B u := fun h => hx6 (by
      have := mem_Lr_of_forall (B := B) (Finset.univ.erase v) (fun i hi => by
        by_cases hiu : i = u
        · exact hiu ▸ h
        · exact hxi i hiu (Finset.ne_of_mem_erase hi))
      rwa [card_erase7] at this)
    have hxv : x ∉ B v := fun h => hx6 (by
      have := mem_Lr_of_forall (B := B) (Finset.univ.erase u) (fun i hi => by
        by_cases hiv : i = v
        · exact hiv ▸ h
        · exact hxi i (Finset.ne_of_mem_erase hi) hiv)
      rwa [card_erase7] at this)
    set δ : ZMod 7 := v - u with hδdef
    have hδ : δ ≠ 0 := sub_ne_zero.2 huv.symm
    have hv : v = u + δ := by rw [hδdef]; ring
    have hcast : ∀ k : ℕ, ((k * δ.val : ℕ) : ZMod 7) = k * δ := by
      intro k; push_cast; rw [ZMod.natCast_zmod_val]
    set y : ℕ → P := fun k => g ^ (k * δ.val) * x * (g ^ (k * δ.val))⁻¹ with hy
    have hy_mem : ∀ k : ℕ, ∀ i, i ≠ u + k * δ → i ≠ u + (k + 1) * δ → y k ∈ B i := by
      intro k i h1 h2
      have := (conj_mem_iff hg (k * δ.val) (i - k * δ) x).1 (hxi _
        (by intro h; apply h1; linear_combination h) (by intro h; apply h2; linear_combination h + hv))
      rw [hcast] at this
      simpa using this
    have hy_not : ∀ k : ℕ, y k ∉ B (u + k * δ) := fun k h =>
      hxu ((conj_mem_iff hg (k * δ.val) u x).2 (by rw [hcast]; exact h))
    have hinj : ∀ j k : ℕ, j < 7 → k < 7 → (j : ZMod 7) * δ = k * δ → j = k := by
      intro j k hj hk h
      exact natCast_inj7 hj hk (mul_right_cancel₀ hδ h)
    have hchain := card_chain hP (Lr B 7) y 6 (by
      intro k hk hmem
      have hle : Lr B 7 ⊔ closure (y '' Set.Ico (k + 1) 6) ≤ B (u + k * δ) := by
        refine sup_le (fun z hz => mem_Lr_seven.1 hz _) ((closure_le _).2 ?_)
        rintro _ ⟨j, hj, rfl⟩
        have hj1 := hj.1
        have hj2 := hj.2
        apply hy_mem
        · intro h
          have := hinj k j (by omega) (by omega) (add_left_cancel h)
          omega
        · intro h
          have h' : (k : ZMod 7) * δ = ((j + 1 : ℕ) : ZMod 7) * δ := by
            push_cast; exact add_left_cancel h
          have := hinj k (j + 1) (by omega) (by omega) h'
          omega
      exact hy_not k (hle hmem))
    have hle5 : Lr B 7 ⊔ closure (y '' Set.Iio 6) ≤ Lr B 5 := by
      refine sup_le (Lr_le_of_le (by norm_num) (by norm_num)) ((closure_le _).2 ?_)
      rintro _ ⟨k, _, rfl⟩
      have hne : u + k * δ ≠ u + (k + 1) * δ := by
        intro h
        have : δ = 0 := by linear_combination -h
        exact hδ this
      have := mem_Lr_of_forall (B := B) ({u + k * δ, u + (k + 1) * δ}ᶜ) (fun i hi => by
        simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        exact hy_mem k i hi.1 hi.2)
      rwa [Finset.card_compl, ZMod.card, Finset.card_pair hne] at this
    have h54 : Lr B 5 ≤ Lr B 4 := Lr_succ_le B (by norm_num)
    have hc := (hchain.trans (card_le_of_le hle5))
    have hc5 := card_le_of_le h54
    have h1 : 1 ≤ Nat.card (Lr B 7) := Nat.card_pos
    -- `L₇ = 1`, `L₅ = L₄` of order `7^6`
    have hL7 : Nat.card (Lr B 7) = 1 := by
      by_contra h
      have : 2 ≤ Nat.card (Lr B 7) := by omega
      have := (Nat.mul_le_mul_left (7 ^ 6) this).trans (hc.trans (hc5.trans hL4))
      norm_num at this
    have hL7b : Lr B 7 = ⊥ := (card_eq_one).1 hL7
    rw [hL7, mul_one] at hc
    have hL5eq : Lr B 5 = Lr B 4 := eq_of_le_of_card_ge h54 (hL4.trans hc)
    have hL4c : Nat.card (Lr B 4) = 7 ^ 6 := le_antisymm hL4 (hL5eq ▸ hc)
    -- `L₄` is central in `Q`
    have hcomm : ⁅Lr B 4, Q⁆ = ⊥ := by
      apply le_bot_iff.1
      calc ⁅Lr B 4, Q⁆ ≤ ⁅Lr B 5, Lr B 1⁆ := by rw [hL5eq]; exact commutator_mono le_rfl hQL1
        _ ≤ Lr B 6 := commutator_Lr_le hBQ hn hab (by norm_num) le_rfl
        _ = ⊥ := by rw [hA, hL7b]
    have hcen : ∀ l ∈ Lr B 4, ∀ q ∈ Q, l * q = q * l := by
      intro l hl q hq
      have : ⁅l, q⁆ = 1 := by
        have := commutator_mem_commutator hl hq
        rw [hcomm, mem_bot] at this; exact this
      exact (commutatorElement_eq_one_iff_mul_comm).1 this
    -- a normal abelian subgroup of order `7^7`
    have hL4Q : Lr B 4 ≤ Q := Lr_le hBQ (by norm_num)
    obtain ⟨b, hb⟩ := (hP.to_subgroup Q).exists_card_eq
    have h7b : 7 ≤ b := by
      rw [hb] at hQ7; exact (Nat.pow_le_pow_iff_right (by norm_num)).1 hQ7
    obtain ⟨K, hKn, hLK, hKQ, hKc⟩ := exists_normal_between hP hL4Q (k := 7)
      (by rw [hL4c]; exact Nat.pow_dvd_pow 7 (by norm_num)) (by rw [hb]; exact Nat.pow_dvd_pow 7 h7b)
    have hKab := abelian_of_central_index (p := 7) hLK (by rw [hKc, hL4c]; ring)
      (fun l hl k hk => hcen l hl k (hKQ hk))
    -- class `≤ 4` at this point (needed for admissibility in case (b))
    have hcl : Q.lowerCentralSeries 6 = ⊥ := by
      have h4 : Q.lowerCentralSeries 4 = ⊥ := by
        apply le_bot_iff.1
        rw [lowerCentralSeries_succ, ← hcomm]
        exact commutator_mono (lcs_le_Lr hQ hn hab 3) le_rfl
      exact le_bot_iff.1 (h4 ▸ Q.lowerCentralSeries_antitone (by norm_num : 4 ≤ 6))
    exact hno K hKn hKQ hKab hcl hKc
  have h56 : Lr B 5 = Lr B 6 := le_antisymm hB (Lr_succ_le B (by norm_num))
  exact ⟨h56.trans hA, hA, hcent⟩

end K7.Grp
