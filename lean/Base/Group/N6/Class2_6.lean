import Base.Group.N6.Config6
/-!
# n = 6, class at most two (§4) — via the §9 linear core

Instead of the paper's Proposition A (class-two replacement theorem), the minimal-configuration
form of the n = 7 argument is used with `n = 6`:
* `m2_6` (Lemma `m2`): `|[Q,Q]| ≥ 49`, as `m2_7`;
* `velem6` (case (a)): `Q/Z(Q)` has exponent 7 (as `velemStep7`; the count closes at once);
* `class2_n6`: `class2_bridge` with `|B| = 7^6`, i.e. `class2_linear` with `z' = z + 1`.
-/
open Subgroup Kourovka
open scoped commutatorElement

namespace K7.Grp
namespace Config

variable {P : Type*} [Group P] [Finite P] {e : Bool}

/-- **Lemma `m2`** (group form, n = 6): `|[Q, Q]| ≥ 49` -/
theorem m2_6 [Fact (Nat.Prime 7)] (hP : IsPGroup 7 P) (c : Config P e 6) (hm : c.IsMinimal)
    (hno : ∀ K : Subgroup P, K.Normal → Adm e K → Nat.card K ≠ 7 ^ 6) (hZB : c.ZQ ≤ c.B)
    (hcl : ⁅c.Q, c.Q⁆ ≤ c.ZQ) : 49 ≤ Nat.card (⁅c.Q, c.Q⁆ : Subgroup P) := by
  have hZQ : c.ZQ ≤ c.Q := inf_le_right
  have hZab : IsAbelianSubgroup c.ZQ := fun x hx y hy => (c.mem_ZQ.1 hx).2 y (c.mem_ZQ.1 hy).1
  obtain ⟨z, hz⟩ := (hP.to_subgroup c.ZQ).exists_card_eq
  have hz6 : Nat.card c.ZQ ≤ 7 ^ 5 := card_ZQ6 hP c hno
  rw [hz] at hz6
  have hz6' := (Nat.pow_le_pow_iff_right (by norm_num)).1 hz6
  obtain ⟨q, hq⟩ := (hP.to_subgroup c.Q).exists_card_eq
  have hq7 : 7 ^ 7 ≤ 7 ^ q := hq ▸ c.Q_card6 hP hno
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
      rw [(ZQ_eq_L6 hP c hno hZB).2]
      intro a ha; exact mem_Lr_seven.2 fun i => hAi i ha
    exact hxZ (hAL hxA)
  -- the minimality lemma
  have hAZ : ¬ ∀ a ∈ A, ∀ q ∈ c.Q, a * q = q * a := fun h => hxZ (c.mem_ZQ.2 ⟨hxQ, h x hxA⟩)
  have hmin := minimality6 hP c hm hno hAab hAQ hAZ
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
  have h1 : BE * 7 < 7 ^ 6 := by
    have : BE * 7 * 7 ^ z < 7 ^ 6 * 7 ^ z := by
      calc BE * 7 * 7 ^ z = BE * 7 ^ (z + 1) := by ring
        _ < _ := hmin
    exact Nat.lt_of_mul_lt_mul_right this
  have h2 : 7 ^ 6 ≤ BE * Nat.card (⁅c.Q, c.Q⁆ : Subgroup P) :=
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



/-- **n = 6, class two**: a minimal configuration (n = 6) with `Z(Q) ≤ B`, `Q` of class `≤ 2` and
`Q/Z(Q)` of exponent 7 does not exist (`class2_bridge` with `n = 6`). -/
theorem class2_n6 {P : Type} [Group P] [Finite P] [Fact (Nat.Prime 7)] (hP : IsPGroup 7 P)
    (c : Config P e 6) (hm : c.IsMinimal)
    (hno : ∀ K : Subgroup P, K.Normal → Adm e K → Nat.card K ≠ 7 ^ 6) (hZB : c.ZQ ≤ c.B)
    (hcl : ⁅c.Q, c.Q⁆ ≤ c.ZQ) (h7 : ∀ x ∈ c.Q, x ^ 7 ∈ c.ZQ) : False := by
  let d : C2Data P := ⟨c.Q, c.Q_normal, c.ZQ, c.ZQ_normal, fun _ => c.mem_ZQ, hcl, h7⟩
  have hZQ : c.ZQ ≤ c.Q := inf_le_right
  have hZab : IsAbelianSubgroup c.ZQ := fun x hx y hy => (c.mem_ZQ.1 hx).2 y (c.mem_ZQ.1 hy).1
  obtain ⟨z, hz⟩ := (hP.to_subgroup c.ZQ).exists_card_eq
  have hz6 : Nat.card c.ZQ ≤ 7 ^ 5 := card_ZQ6 hP c hno
  rw [hz] at hz6
  have hz6' := (Nat.pow_le_pow_iff_right (by norm_num)).1 hz6
  haveI := c.M_normal
  refine class2_bridge hP d 6 (by norm_num) z hz (by omega) (m2_6 hP c hm hno hZB hcl) c.M c.M_index c.B c.B_le_Q hZB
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
    rw [← c.withG_ZQ h hh, (ZQ_eq_L6 hP (c.withG h hh) hno hZB').2]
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
    exact hno K hKn (adm_le_Q6 hP c hno hKQ hKab) hKc

/-- case (b), n = 6: `Q` has exponent 7, so `Q/Z(Q)` is elementary abelian automatically -/
theorem class2_n6_b {P : Type} [Group P] [Finite P] [Fact (Nat.Prime 7)] (hP : IsPGroup 7 P)
    (c : Config P true 6) (hm : c.IsMinimal)
    (hno : ∀ K : Subgroup P, K.Normal → Adm true K → Nat.card K ≠ 7 ^ 6) (hZB : c.ZQ ≤ c.B)
    (hcl : ⁅c.Q, c.Q⁆ ≤ c.ZQ) : False :=
  class2_n6 hP c hm hno hZB hcl (fun x hx => by
    rw [(top_layers6 hP c hno).2.2.2.2 rfl x hx]; exact one_mem _)

end Config

/-- **Lemma `Velem` (n = 6, case (a))**: a minimal configuration with `Z(Q) ≤ B` and class `≤ 2`
has `Q/Z(Q)` of exponent 7. As `velemStep7`, but `|A : Z| ≥ 49`, `|Z| ≥ 7^4` already contradict
`|A| ≤ 7^5`. -/
theorem velem6 {P : Type} [Group P] [Finite P] (hP : IsPGroup 7 P)
    (hno : ∀ K : Subgroup P, K.Normal → Adm false K → Nat.card K ≠ 7 ^ 6)
    (c : Config P false 6) (hm : c.IsMinimal) (hZB : c.ZQ ≤ c.B) (hcl : ⁅c.Q, c.Q⁆ ≤ c.ZQ) :
    ∀ x ∈ c.Q, x ^ 7 ∈ c.ZQ := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  classical
  have hZ : ∀ z ∈ c.ZQ, ∀ q ∈ c.Q, z * q = q * z := fun z hz => (c.mem_ZQ.1 hz).2
  have hZQ : c.ZQ ≤ c.Q := inf_le_right
  have hZab : ∀ x ∈ c.ZQ, ∀ y ∈ c.ZQ, x * y = y * x := fun x hx y hy => hZ x hx y (hZQ hy)
  by_contra hne
  push Not at hne
  obtain ⟨x1, hx1Q, hx1⟩ := hne
  -- the exponent `7^e` of `Q/Z`, `e ≥ 2`
  have hex : ∃ k, ∀ x ∈ c.Q, x ^ (7 ^ k) ∈ c.ZQ := by
    obtain ⟨n, hn⟩ := hP.exists_card_eq
    exact ⟨n, fun x _ => by rw [← hn, pow_card_eq_one']; exact one_mem _⟩
  have he := Nat.find_spec hex
  have he2 : 2 ≤ Nat.find hex := by
    rw [Nat.le_find_iff]
    intro m hm hall
    interval_cases m
    · exact hx1 (pow_mem (by simpa using hall x1 hx1Q) 7)
    · exact hx1 (by simpa using hall x1 hx1Q)
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 2 := ⟨Nat.find hex - 2, by omega⟩
  set N := 7 ^ (k + 1) with hN
  have hN7 : ∀ x ∈ c.Q, x ^ (N * 7) ∈ c.ZQ := by
    intro x hx; have := he x hx; rwa [hk, pow_succ] at this
  obtain ⟨x0, hx0Q, hx0⟩ : ∃ x0 ∈ c.Q, x0 ^ N ∉ c.ZQ := by
    have := Nat.find_min hex (show k + 1 < Nat.find hex by omega)
    push Not at this; exact this
  -- class-two identities
  have hswap : ∀ x ∈ c.Q, ∀ w ∈ c.Q, ⁅x ^ N, w⁆ = ⁅x, w ^ N⁆ := by
    intro x hx w hw; rw [cl2_pow_left hZ hcl hx hw, cl2_pow_right hZ hcl hx hw]
  have hNN : ∀ x ∈ c.Q, ∀ y ∈ c.Q, x ^ N * y ^ N = y ^ N * x ^ N := by
    intro x hx y hy
    rw [← commutatorElement_eq_one_iff_mul_comm, cl2_pow_left hZ hcl hx (pow_mem hy N),
      cl2_pow_right hZ hcl hx hy, ← pow_mul]
    obtain ⟨j, hj⟩ : N * 7 ∣ N * N := Nat.mul_dvd_mul_left N (dvd_pow_self 7 (by omega))
    rw [hj, pow_mul, ← cl2_pow_left hZ hcl hx hy, comm_Z_left hZ (hN7 x hx) hy, one_pow]
  -- `A = ⟨x^N : x ∈ Q⟩ Z`
  set S : Set P := {a | ∃ x ∈ c.Q, x ^ N = a} ∪ (c.ZQ : Set P) with hS
  set A := closure S
  have hSQ : S ⊆ c.Q := by
    rintro _ (⟨x, hx, rfl⟩ | hz)
    · exact pow_mem hx N
    · exact hZQ hz
  have hAQ : A ≤ c.Q := (closure_le _).2 hSQ
  have hAab : IsAbelianSubgroup A := closure_abelian (by
    rintro _ (⟨x, hx, rfl⟩ | ha) _ (⟨y, hy, rfl⟩ | hb)
    · exact hNN x hx y hy
    · exact (hZ _ hb _ (pow_mem hx N)).symm
    · exact hZ _ ha _ (pow_mem hy N)
    · exact hZ _ ha _ (hZQ hb))
  haveI hAn : A.Normal := by
    constructor
    intro x hx p
    have : A ≤ A.comap (MulAut.conj p).toMonoidHom := by
      refine (closure_le _).2 fun s hs => ?_
      rw [SetLike.mem_coe, mem_comap]
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      apply Subgroup.subset_closure
      rcases hs with ⟨y, hy, rfl⟩ | hz
      · exact Or.inl ⟨p * y * p⁻¹, c.Q_normal.conj_mem y hy p, conj_pow⟩
      · exact Or.inr (c.ZQ_normal.conj_mem _ hz p)
    exact this hx
  have hZA : c.ZQ ≤ A := fun z hz => subset_closure (Or.inr hz)
  have hx0A : x0 ^ N ∈ A := subset_closure (Or.inl ⟨x0, hx0Q, rfl⟩)
  -- `[A, Q] ≤ Z^N`, and `[A, Q]` is not cyclic (Corollary `cyclic`)
  have hAQ' : ⁅A, c.Q⁆ ≤ c.ZQ := (commutator_mono hAQ le_rfl).trans hcl
  have hAQY : ⁅A, c.Q⁆ ≤ powImg c.ZQ hZab N := by
    rw [commutator_le]
    intro a ha q hq
    have hL : ∀ x ∈ c.Q, ∀ x' ∈ c.Q, (fun x => ⁅x, q⁆) (x * x') =
        (fun x => ⁅x, q⁆) x * (fun x => ⁅x, q⁆) x' := fun x hx x' hx' =>
      cl2_mul_left hZ hcl hx hx' hq
    have : A ≤ preSub c.Q (fun x => ⁅x, q⁆) hL (powImg c.ZQ hZab N) := by
      refine (closure_le _).2 ?_
      rintro _ (⟨x, hx, rfl⟩ | hz)
      · refine ⟨pow_mem hx N, ⁅x, q⁆, hcl (commutator_mem_commutator hx hq), ?_⟩
        exact (cl2_pow_left hZ hcl hx hq N).symm
      · exact ⟨hZQ hz, by show ⁅_, q⁆ ∈ _; rw [comm_Z_left hZ hz hq]; exact one_mem _⟩
    exact (this ha).2
  have hnc : ¬ IsCyclic ↥(⁅A, c.Q⁆ : Subgroup P) := by
    intro hcyc
    have := Config.cyclic6 hP c hm hno hAab hAQ (fun x hx q hq => hZ x (hAQ' hx) q hq)
    exact hx0 (c.mem_ZQ.2 ⟨hAQ hx0A, this _ hx0A⟩)
  -- `|Z| ≥ 7^4`
  have hZ4 : 7 ^ 4 ≤ Nat.card c.ZQ := card_ge_of_noncyclic_pow hP hZab k
    (fun x hx => hAQY hx) hnc
  -- `|A| ≤ 7^5` (eq 31)
  have hA6 : Nat.card A ≤ 7 ^ 5 := card_le_of_no hP (k := 5) hno ⟨hAab, by simp⟩
  -- `|A : Z| ≥ 49`
  have hA49 : 49 * Nat.card c.ZQ ≤ Nat.card A := by
    set A1 := closure {x0 ^ N} ⊔ c.ZQ
    have hZA1 : c.ZQ < A1 := lt_of_le_of_ne le_sup_right
      (fun h => hx0 (h ▸ mem_sup_left (subset_closure rfl)))
    have hA1A : A1 ≤ A := sup_le ((closure_le _).2 (by simpa using hx0A)) hZA
    have hne : A1 ≠ A := by
      intro hEq
      apply hx0
      refine c.mem_ZQ.2 ⟨pow_mem hx0Q N, fun x hx => ?_⟩
      have hc : A1 ≤ centralizer {x0} := by
        refine sup_le ((closure_le _).2 ?_) ?_
        · rintro _ rfl
          rw [SetLike.mem_coe, mem_centralizer_singleton_iff]
          exact ((Commute.self_pow x0 N).eq).symm
        · intro z hz
          rw [mem_centralizer_singleton_iff]
          exact hZ z hz x0 hx0Q
      have hxN : x ^ N ∈ A1 := hEq ▸ subset_closure (Or.inl ⟨x, hx, rfl⟩)
      have h1 := mem_centralizer_singleton_iff.1 (hc hxN)
      have h2 : ⁅x0, x ^ N⁆ = 1 := by
        rw [commutatorElement_eq_one_iff_mul_comm]; exact h1.symm
      rw [← hswap x0 hx0Q x hx, commutatorElement_eq_one_iff_mul_comm] at h2
      exact h2
    have h1 := card_mul_le_of_lt' hP hZA1
    have h2 := card_mul_le_of_lt' hP (lt_of_le_of_ne hA1A hne)
    omega
  have : 49 * 7 ^ 4 ≤ 49 * Nat.card c.ZQ := Nat.mul_le_mul_left _ hZ4
  omega

end K7.Grp
