import Base.Group.Class2Lin
/-!
# n = 7, class two (§9): the configuration form

For a minimal configuration (n = 7) with `Z(Q) ≤ B` (Lemma `ZinB`), `Q` of class `≤ 2`
(`[Q,Q] ≤ Z(Q)`) and `Q/Z(Q)` of exponent 7 (Lemma `Velem`; automatic in case (b)), we derive the
hypotheses of `class2_bridge`:
* `|Z(Q)| = 7^z`, `z ≤ 6` (eq n7 + F1);
* Lemma `m2` in group form: `|[Q,Q]| ≥ 49` (via F1, the minimality lemma and `b ↦ [x,b]`);
* the conjugates of `B` under `h ∉ M` span `Q` and meet in `Z(Q)` (`h` may replace `g`);
* Lemma `key`: no normal abelian `K` with `Z ≤ K ≤ Q`, `|K| = 7^7` (eq n7, admissibility in `Q`).
Hence `class2_n7 : False`.
-/
open Subgroup Kourovka
open scoped commutatorElement

namespace K7.Grp
namespace Config

variable {P : Type*} [Group P] [Finite P] {e : Bool}

/-- the same `M`, `B` with another `h ∉ M` in place of `g` -/
def withG {n : ℕ} (c : Config P e n) (h : P) (hh : h ∉ c.M) : Config P e n :=
  ⟨c.M, c.M_normal, c.M_index, c.B, c.BM, c.Bn, c.Badm, c.Bcard, h, hh⟩

/-- `Q` does not depend on `g` (it is the normal closure of `B`) -/
lemma withG_Q {n : ℕ} (c : Config P e n) (h : P) (hh : h ∉ c.M) : (c.withG h hh).Q = c.Q :=
  le_antisymm ((c.withG h hh).Q_le_of_normal (c.B_le_Q))
    (c.Q_le_of_normal (E := (c.withG h hh).Q) (c.withG h hh).B_le_Q)

/-- between `L` (order `7^z`) and `K` (order `7^(z+1)`), a subgroup containing an element outside
`L` is `K` -/
lemma eq_of_between [Fact (Nat.Prime 7)] (hP : IsPGroup 7 P) {L H K : Subgroup P} (hLH : L ≤ H)
    (hHK : H ≤ K) {z : ℕ} (hL : Nat.card L = 7 ^ z) (hK : Nat.card K = 7 ^ (z + 1))
    {x : P} (hxH : x ∈ H) (hxL : x ∉ L) : H = K := by
  obtain ⟨a, ha⟩ := (hP.to_subgroup H).exists_card_eq
  have h1 : Nat.card L < Nat.card H :=
    card_lt_of_lt (lt_of_le_of_ne hLH (fun h => hxL (h ▸ hxH)))
  have h2 := card_le_of_le hHK
  rw [hL, ha] at h1
  rw [ha, hK] at h2
  have h1' := (Nat.pow_lt_pow_iff_right (by norm_num)).1 h1
  have h2' := (Nat.pow_le_pow_iff_right (by norm_num)).1 h2
  exact eq_of_le_of_card_ge hHK (by rw [ha, hK]; exact Nat.pow_le_pow_right (by norm_num) (by omega))

/-- **Lemma `m2`** (group form): `|[Q, Q]| ≥ 49` -/
theorem m2_7 [Fact (Nat.Prime 7)] (hP : IsPGroup 7 P) (c : Config P e 7) (hm : c.IsMinimal)
    (hno : ∀ K : Subgroup P, K.Normal → Adm e K → Nat.card K ≠ 7 ^ 7) (hZB : c.ZQ ≤ c.B)
    (hcl : ⁅c.Q, c.Q⁆ ≤ c.ZQ) : 49 ≤ Nat.card (⁅c.Q, c.Q⁆ : Subgroup P) := by
  have hZQ : c.ZQ ≤ c.Q := inf_le_right
  have hZab : IsAbelianSubgroup c.ZQ := fun x hx y hy => (c.mem_ZQ.1 hx).2 y (c.mem_ZQ.1 hy).1
  obtain ⟨z, hz⟩ := (hP.to_subgroup c.ZQ).exists_card_eq
  have hz6 : Nat.card c.ZQ ≤ 7 ^ 6 := card_le_of_no hP (k := 6) hno (adm_le_Q hP c hno hZQ hZab)
  rw [hz] at hz6
  have hz6' := (Nat.pow_le_pow_iff_right (by norm_num)).1 hz6
  obtain ⟨q, hq⟩ := (hP.to_subgroup c.Q).exists_card_eq
  have hq7 : 7 ^ 7 ≤ 7 ^ q := hq ▸ c.Bcard ▸ card_le_of_le c.B_le_Q
  have hq7' := (Nat.pow_le_pow_iff_right (by norm_num)).1 hq7
  -- (F1): `Z < A ≤ Q`, `A ⊴ P`, `|A : Z| = 7`
  obtain ⟨A, hAn, hZA, hAQ, hAc⟩ := exists_normal_between hP hZQ (k := z + 1)
    (by rw [hz]; exact Nat.pow_dvd_pow 7 (by omega)) (by rw [hq]; exact Nat.pow_dvd_pow 7 (by omega))
  have hAab : IsAbelianSubgroup A := abelian_of_central_index (p := 7) hZA
    (by rw [hAc, hz]; ring) (fun l hl k hk => (c.mem_ZQ.1 hl).2 k (hAQ hk))
  obtain ⟨x, hxA, hxZ⟩ : ∃ x ∈ A, x ∉ c.ZQ := by
    by_contra h
    push_neg at h
    have := card_le_of_le h
    rw [hAc, hz] at this
    have := Nat.pow_le_pow_iff_right (by norm_num : 1 < 7) |>.1 this
    omega
  have hxQ : x ∈ c.Q := hAQ hxA
  -- `A ∩ B = Z`
  have hAB : A ⊓ c.B = c.ZQ := by
    refine le_antisymm ?_ (le_inf hZA hZB)
    intro y hy
    by_contra hyZ
    have hAeq := eq_of_between hP (le_inf hZA hZB) inf_le_left hz hAc hy hyZ
    have hAB : A ≤ c.B := hAeq ▸ inf_le_right
    have hAi : ∀ i, A ≤ c.Bi i := by
      intro i a ha
      rw [mem_Bi]
      apply hAB
      have := hAn.conj_mem a ha (c.g ^ i.val)⁻¹
      rwa [inv_inv] at this
    have hAL : A ≤ c.ZQ := by
      rw [(ZQ_eq_L7 hP c hno hZB).2]
      intro a ha; exact mem_Lr_seven.2 fun i => hAi i ha
    exact hxZ (hAL hxA)
  -- the minimality lemma
  have hAZ : ¬ ∀ a ∈ A, ∀ q ∈ c.Q, a * q = q * a := fun h => hxZ (c.mem_ZQ.2 ⟨hxQ, h x hxA⟩)
  have hmin := minimality7 hP c hm hno hAab hAQ hAZ
  rw [hAB, hAc, hz, c.Bcard] at hmin
  -- `b ↦ [x, b]` on `B`
  let f : ↥c.B →* ↥(⁅c.Q, c.Q⁆ : Subgroup P) :=
    { toFun := fun b => ⟨⁅x, (b : P)⁆, commutator_mem_commutator hxQ (c.B_le_Q b.2)⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := fun b b' => by
        apply Subtype.ext
        change ⁅x, (b : P) * b'⁆ = ⁅x, (b : P)⁆ * ⁅x, (b' : P)⁆
        have hc := (c.mem_ZQ.1 (hcl (commutator_mem_commutator hxQ (c.B_le_Q b'.2)))).2 b
          (c.B_le_Q b.2)
        calc ⁅x, (b : P) * b'⁆ = ⁅x, (b : P)⁆ * ((b : P) * ⁅x, (b' : P)⁆ * (b : P)⁻¹) := by
              simp only [commutatorElement_def]; group
          _ = _ := by rw [← hc, mul_inv_cancel_right] }
  have hcard := Subgroup.card_ker_mul_card_range f
  have hrange : Nat.card f.range ≤ Nat.card (⁅c.Q, c.Q⁆ : Subgroup P) := card_le_card_group _
  have hker : Nat.card f.ker ≤
      Nat.card (c.B ⊓ (centralizer (A : Set P) ⊓ c.Q) : Subgroup P) := by
    have hle : f.ker.map c.B.subtype ≤ c.B ⊓ (centralizer (A : Set P) ⊓ c.Q) := by
      rintro _ ⟨b, hb, rfl⟩
      have hb' : ⁅x, (b : P)⁆ = 1 := congrArg Subtype.val hb
      rw [commutatorElement_eq_one_iff_mul_comm] at hb'
      have hbQ := c.B_le_Q b.2
      have hH := eq_of_between hP (H := A ⊓ centralizer {(b : P)})
        (le_inf hZA (fun l hl => mem_centralizer_iff.2 fun y hy => by
          rw [Set.mem_singleton_iff.1 hy]; exact ((c.mem_ZQ.1 hl).2 _ hbQ).symm))
        inf_le_left hz hAc (mem_inf.2 ⟨hxA, mem_centralizer_iff.2 fun y hy => by
          rw [Set.mem_singleton_iff.1 hy]; exact hb'.symm⟩) hxZ
      refine ⟨b.2, mem_centralizer_iff.2 fun a ha => ?_, hbQ⟩
      have ha' : a ∈ A ⊓ centralizer {(b : P)} := by rw [hH]; exact ha
      exact (mem_centralizer_iff.1 (mem_inf.1 ha').2 (b : P) rfl).symm
    rw [← card_map_of_injective c.B.subtype_injective]
    exact card_le_of_le hle
  rw [c.Bcard] at hcard
  set BE := Nat.card (c.B ⊓ (centralizer (A : Set P) ⊓ c.Q) : Subgroup P)
  have h1 : BE * 7 < 7 ^ 7 := by
    have : BE * 7 * 7 ^ z < 7 ^ 7 * 7 ^ z := by
      calc BE * 7 * 7 ^ z = BE * 7 ^ (z + 1) := by ring
        _ < _ := hmin
    exact Nat.lt_of_mul_lt_mul_right this
  have h2 : 7 ^ 7 ≤ BE * Nat.card (⁅c.Q, c.Q⁆ : Subgroup P) :=
    hcard ▸ Nat.mul_le_mul hker hrange
  obtain ⟨w, hw⟩ := (hP.to_subgroup (⁅c.Q, c.Q⁆ : Subgroup P)).exists_card_eq
  rw [hw] at h2 ⊢
  by_contra hlt
  push_neg at hlt
  have hw1 : w ≤ 1 := by
    by_contra h
    have : 7 ^ 2 ≤ 7 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have : 7 ^ w ≤ 7 := by
    calc 7 ^ w ≤ 7 ^ 1 := Nat.pow_le_pow_right (by norm_num) hw1
      _ = 7 := by norm_num
  have := Nat.mul_le_mul_left BE this
  omega


lemma withG_ZQ {n : ℕ} (c : Config P e n) (h : P) (hh : h ∉ c.M) : (c.withG h hh).ZQ = c.ZQ := by
  unfold ZQ; rw [withG_Q]

/-- **n = 7, class two**: a minimal configuration with `Z(Q) ≤ B`, `Q` of class `≤ 2` and
`Q/Z(Q)` of exponent 7 does not exist. -/
theorem class2_n7 {P : Type} [Group P] [Finite P] [Fact (Nat.Prime 7)] (hP : IsPGroup 7 P)
    (c : Config P e 7) (hm : c.IsMinimal)
    (hno : ∀ K : Subgroup P, K.Normal → Adm e K → Nat.card K ≠ 7 ^ 7) (hZB : c.ZQ ≤ c.B)
    (hcl : ⁅c.Q, c.Q⁆ ≤ c.ZQ) (h7 : ∀ x ∈ c.Q, x ^ 7 ∈ c.ZQ) : False := by
  let d : C2Data P := ⟨c.Q, c.Q_normal, c.ZQ, c.ZQ_normal, fun _ => c.mem_ZQ, hcl, h7⟩
  have hZQ : c.ZQ ≤ c.Q := inf_le_right
  have hZab : IsAbelianSubgroup c.ZQ := fun x hx y hy => (c.mem_ZQ.1 hx).2 y (c.mem_ZQ.1 hy).1
  obtain ⟨z, hz⟩ := (hP.to_subgroup c.ZQ).exists_card_eq
  have hz6 : Nat.card c.ZQ ≤ 7 ^ 6 := card_le_of_no hP (k := 6) hno (adm_le_Q hP c hno hZQ hZab)
  rw [hz] at hz6
  have hz6' := (Nat.pow_le_pow_iff_right (by norm_num)).1 hz6
  haveI := c.M_normal
  refine class2_bridge hP d 7 le_rfl z hz (by omega) (m2_7 hP c hm hno hZB hcl) c.M c.M_index c.B c.B_le_Q hZB
    c.Badm.1 c.Bcard c.Bn ?_ ?_ ?_
  · intro h hh
    show c.Q ≤ _
    rw [← c.withG_Q h hh]
    refine iSup_le fun j => ?_
    intro x hx
    rw [mem_Bi] at hx
    apply le_iSup (fun i : Fin 7 => c.B.map (MulAut.conj (h ^ (i : ℕ))).toMonoidHom)
      ⟨j.val, ZMod.val_lt j⟩
    refine ⟨_, hx, ?_⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    change h ^ j.val * ((h ^ j.val)⁻¹ * x * h ^ j.val) * (h ^ j.val)⁻¹ = x
    group
  · intro h hh x hx
    show x ∈ c.ZQ
    have hZB' : (c.withG h hh).ZQ ≤ (c.withG h hh).B := by rw [withG_ZQ]; exact hZB
    rw [← c.withG_ZQ h hh, (ZQ_eq_L7 hP (c.withG h hh) hno hZB').2]
    refine mem_Lr_seven.2 fun j => ?_
    rw [mem_Bi]
    obtain ⟨b, hb, hbx⟩ := (mem_iInf.1 hx) ⟨j.val, ZMod.val_lt j⟩
    change b ∈ c.B at hb
    change (h ^ j.val)⁻¹ * x * h ^ j.val ∈ c.B
    rw [← hbx]
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    rw [show (h ^ j.val)⁻¹ * (h ^ j.val * b * (h ^ j.val)⁻¹) * h ^ j.val = b by group]
    exact hb
  · intro K hKn _ hKQ hKab hKc
    exact hno K hKn (adm_le_Q hP c hno hKQ hKab) hKc

/-- case (b): `Q` has exponent 7, so `Q/Z(Q)` is elementary abelian automatically -/
theorem class2_n7_b {P : Type} [Group P] [Finite P] [Fact (Nat.Prime 7)] (hP : IsPGroup 7 P)
    (c : Config P true 7) (hm : c.IsMinimal)
    (hno : ∀ K : Subgroup P, K.Normal → Adm true K → Nat.card K ≠ 7 ^ 7) (hZB : c.ZQ ≤ c.B)
    (hcl : ⁅c.Q, c.Q⁆ ≤ c.ZQ) : False :=
  class2_n7 hP c hm hno hZB hcl (fun x hx => by
    rw [(top_layers7 hP c hno).2.2.2.2 rfl x hx]; exact one_mem _)

end Config
end K7.Grp
