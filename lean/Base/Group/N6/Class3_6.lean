import Base.Group.N6.Config6
/-!
# n = 6, class three (§5)

As `class3_7` (same sections `Sec`, data `C3Data`, Hall–Witt Jacobi identity, linear part
`C3.case_X12`): the middle layer on the Frattini section gives `|D : Z| ≥ 7^3`, so `|Z| ≤ 49`
(`|D| ≤ 7^5`); `C = γ₃` is not cyclic (Corollary `cyclic`), so `C^7` is cyclic, `D^7 ≤ Z`,
`C^7 = 1`; then `z = 2`, `s = 3`, `s_B = 2`, `c = 2` and the minimality count gives `t ≥ 2`, which
is the codimension-one case `(2,3)` of `case_X12` (Lemma X1). This replaces the paper's
ternary-cubic/secant-line argument.
-/
open Subgroup Kourovka Module
open scoped commutatorElement

namespace K7.Grp

variable {P : Type*} [Group P] [Finite P]

/-- **Class three (n = 6)**: a minimal configuration (n = 6) with `Z(Q) ≤ B` and class `≤ 3`
has class `≤ 2`. -/
theorem class3_6 (hP : IsPGroup 7 P) {e : Bool} (c : Config P e 6) (hm : c.IsMinimal)
    (hno : ∀ K : Subgroup P, K.Normal → Adm e K → Nat.card K ≠ 7 ^ 6) (hZB : c.ZQ ≤ c.B)
    (h4 : c.Q.lowerCentralSeries 3 = ⊥) : c.Q.lowerCentralSeries 2 = ⊥ := by
  classical
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  haveI := c.Q_normal
  obtain ⟨hZi, hZL⟩ := Config.ZQ_eq_L6 hP c hno hZB
  have hZ : ∀ z ∈ c.ZQ, ∀ q ∈ c.Q, z * q = q * z := fun z hz => (c.mem_ZQ.1 hz).2
  have hZQ : c.ZQ ≤ c.Q := inf_le_right
  have hZab : IsAbelianSubgroup c.ZQ := fun x hx y hy => hZ x hx y (hZQ hy)
  have hZQc : ⁅c.ZQ, c.Q⁆ = ⊥ := by
    rw [eq_bot_iff, commutator_le]
    intro z hz q hq
    rw [mem_bot, commutatorElement_eq_one_iff_mul_comm]; exact hZ z hz q hq
  by_contra hne
  have h3Z : c.Q.lowerCentralSeries 2 ≤ c.ZQ := fun x hx =>
    c.mem_ZQ.2 ⟨lcs_le_Q _ 2 hx, central_of_lcs h4 hx⟩
  have h2ab : IsAbelianSubgroup (c.Q.lowerCentralSeries 1) := by
    intro x hx y hy
    have h := commutator_lcs_le c.Q 1 1 (commutator_mem_commutator hx hy)
    rw [show 1 + 1 + 1 = 3 by rfl, h4, mem_bot, commutatorElement_eq_one_iff_mul_comm] at h
    exact h
  set D := c.Q.lowerCentralSeries 1 ⊔ c.ZQ with hDdef
  set C := c.Q.lowerCentralSeries 2 with hCdef
  have hDab : IsAbelianSubgroup D :=
    sup_abelian h2ab hZab (fun x hx z hz => (hZ z hz x (lcs_le_Q _ 1 hx)).symm)
  have hDQ : D ≤ c.Q := sup_le (lcs_le_Q _ 1) hZQ
  have hZD : c.ZQ ≤ D := le_sup_right
  have hDadm : Adm e D := Config.adm_le_Q6 hP c hno hDQ hDab
  have hcommD : ⁅D, c.Q⁆ = C := by
    rw [hDdef, commutator_sup_right, hZQc, sup_bot_eq, ← lowerCentralSeries_succ]
  have hD6 : Nat.card D ≤ 7 ^ 5 := card_le_of_no hP (k := 5) hno hDadm
  have hDcen : (∀ a ∈ D, ∀ q ∈ c.Q, a * q = q * a) → False := by
    intro hcen
    apply hne
    rw [hCdef, lowerCentralSeries_succ, eq_bot_iff, commutator_le]
    intro a ha q hq
    rw [mem_bot, commutatorElement_eq_one_iff_mul_comm]
    exact hcen a (mem_sup_left ha) q hq
  have hDB : ¬ D ≤ c.B := by
    intro hDB
    apply hDcen
    intro a ha q hq
    have haZ : a ∈ c.ZQ := by
      rw [hZL]
      refine mem_Lr_seven.2 fun i => ?_
      rw [c.mem_Bi]
      apply hDB
      have := (inferInstance : D.Normal).conj_mem a ha (c.g ^ i.val)⁻¹
      rwa [inv_inv] at this
    exact hZ a haZ q hq
  have hCZ : C ≤ c.ZQ := h3Z
  have hCab : ∀ x ∈ C, ∀ y ∈ C, x * y = y * x := fun x hx y hy => hZ x (hCZ hx) y (hZQ (hCZ hy))
  have hDC : ∀ d ∈ D, ∀ q ∈ c.Q, ⁅d, q⁆ ∈ C := fun d hd q hq =>
    hcommD ▸ commutator_mem_commutator hd hq
  -- `C` is not cyclic (Corollary `cyclic`)
  have hCnc : ¬ IsCyclic C := by
    intro hcyc
    haveI : IsCyclic ↥(⁅D, c.Q⁆ : Subgroup P) := by rw [hcommD]; exact hcyc
    exact hDcen (Config.cyclic6 hP c hm hno hDab hDQ (fun x hx q hq => hZ x (hCZ (hcommD ▸ hx)) q hq))
  -- the middle layer on the Frattini quotient `D / Z D^7`
  set D7 := pow7 D hDab
  haveI : D7.Normal := pow7_normal D hDab
  set Xb : Sec P := ⟨D, c.ZQ ⊔ D7, inferInstance, inferInstance, sup_le hZD (pow7_le D hDab), hDab,
    fun x hx => mem_sup_right ⟨x, hx, rfl⟩⟩
  have hXbtop : Xb.sub c.B ≠ ⊤ := by
    intro htop
    apply hDB
    have h1 : D ≤ (c.B ⊓ D) ⊔ c.ZQ := frattini_P hP hDab (sup_le inf_le_right hZD) (by
      intro x hx
      have hv : Xb.v ⟨x, hx⟩ ∈ Xb.sub c.B := by rw [htop]; trivial
      obtain ⟨b, hb, he⟩ := Xb.mem_sub_iff.1 hv
      rw [Xb.v_eq_v] at he
      have : x = b * ((b : P)⁻¹ * x) := by group
      rw [this, sup_assoc]
      exact mul_mem (mem_sup_left ⟨hb, b.2⟩) (mem_sup_right he))
    exact h1.trans (sup_le inf_le_left hZB)
  have hmidb := C3.middle (Xb.act c.g) (Xb.act c.g⁻¹) (Xb.act_inv_mul c.g) (Xb.sub c.B) hXbtop
    (c.sub_per Xb) (c.sub_pairs Xb rfl le_sup_left h3Z)
  have hsb3 : 3 ≤ finrank F Xb.T := by
    have := Submodule.finrank_lt hXbtop
    omega
  have hZ3 : Nat.card c.ZQ ≤ 7 ^ 2 := by
    have h1 := Xb.card_T
    rw [Xb.card_T_eq] at h1
    have h2 : Nat.card c.ZQ ≤ Nat.card Xb.N := card_le_of_le le_sup_left
    have h3 : 7 ^ 3 ≤ 7 ^ finrank F Xb.T := Nat.pow_le_pow_right (by norm_num) hsb3
    have h4 : Nat.card Xb.A = Nat.card D := rfl
    nlinarith
  -- elementarity: `C^7` is cyclic, so `D^7 ≤ Z` (Corollary `cyclic`), so `C^7 = 1`
  have hC7c : IsCyclic (pow7 C hCab) := by
    have h1 := card_pow7_mul hP C hCab hCnc
    have h2 : Nat.card C ≤ 7 ^ 3 := (card_le_of_le hCZ).trans (hZ3.trans (by norm_num))
    obtain ⟨k, hk⟩ := (hP.to_subgroup (pow7 C hCab)).exists_card_eq
    rw [hk] at h1
    have hk1 : k ≤ 1 := by
      by_contra h
      have : 7 ^ 2 ≤ 7 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · rw [pow_zero] at hk
      haveI : Subsingleton (pow7 C hCab) := (Nat.card_eq_one_iff_unique.1 hk).1
      exact isCyclic_of_subsingleton
    · exact isCyclic_of_prime_card (by rw [hk, pow_one])
  have hNab : IsAbelianSubgroup Xb.N := fun x hx y hy => hDab x (Xb.NA hx) y (Xb.NA hy)
  have hNQ : Xb.N ≤ c.Q := Xb.NA.trans hDQ
  haveI : Xb.N.Normal := Xb.Nn
  have hpowc : ∀ d ∈ D, ∀ q ∈ c.Q, ⁅d ^ 7, q⁆ = ⁅d, q⁆ ^ 7 := fun d hd q hq =>
    comm_pow_left_of (D := D) (Q := c.Q) hd (fun n => hZ _ (hCZ (hDC d hd q hq)) _ (pow_mem (hDQ hd) n)) 7
  have hNcomm : ⁅Xb.N, c.Q⁆ ≤ pow7 C hCab := by
    change ⁅c.ZQ ⊔ D7, c.Q⁆ ≤ _
    rw [commutator_sup_right, hZQc, bot_sup_eq, commutator_le]
    rintro _ ⟨d, hd, rfl⟩ q hq
    exact ⟨_, hDC d hd q hq, (hpowc d hd q hq).symm⟩
  have hNcen : ∀ a ∈ Xb.N, ∀ q ∈ c.Q, a * q = q * a := by
    haveI : IsCyclic ↥(⁅Xb.N, c.Q⁆ : Subgroup P) :=
      isCyclic_of_injective (inclusion hNcomm) (inclusion_injective hNcomm)
    exact Config.cyclic6 hP c hm hno hNab hNQ (fun x hx q hq =>
      hZ x (hCZ (pow7_le C hCab (hNcomm hx))) q hq)
  have hD7 : ∀ d ∈ D, d ^ 7 ∈ c.ZQ := fun d hd =>
    c.mem_ZQ.2 ⟨hNQ (mem_sup_right ⟨d, hd, rfl⟩), hNcen _ (mem_sup_right ⟨d, hd, rfl⟩)⟩
  have hC7 : ∀ x ∈ C, x ^ 7 = 1 := by
    let K : Subgroup P :=
      { carrier := {x | x ∈ C ∧ x ^ 7 = 1}
        mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by
          rw [(Commute.mul_pow (hCab a ha.1 b hb.1) 7), ha.2, hb.2, one_mul]⟩
        one_mem' := ⟨one_mem _, one_pow _⟩
        inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
    have : C ≤ K := by
      rw [← hcommD, commutator_le]
      intro d hd q hq
      refine ⟨hDC d hd q hq, ?_⟩
      rw [← hpowc d hd q hq, commutatorElement_eq_one_iff_mul_comm]
      exact hZ _ (hD7 d hd) q hq
    exact fun x hx => (this hx).2
  -- the data `(Q, Z, D, C)`
  let X : C3Data P :=
    { Q := c.Q, Z := c.ZQ, D := D, C := C, Qn := inferInstance, Zn := inferInstance,
      Dn := inferInstance, Cn := inferInstance, hZ := fun z hz => c.mem_ZQ.1 hz, ZD := hZD,
      DQ := hDQ, CZ := hCZ, Dab := hDab,
      hDgen := by
        rw [hDdef, lowerCentralSeries_succ, lowerCentralSeries_zero],
      hγ := fun x hx y hy => by
        refine mem_sup_left ?_
        rw [lowerCentralSeries_succ, lowerCentralSeries_zero]
        exact commutator_mem_commutator hx hy,
      hDC := hDC, hD7 := hD7, hC7 := hC7 }
  have hXD : X.SS.A = D := rfl
  have hXZ : X.SS.N = c.ZQ := rfl
  have hXC : X.CS.A = C := rfl
  set S₀ := X.SS.sub c.B with hS₀def
  set g := c.g
  -- numerical invariants
  obtain ⟨z, hz⟩ := (hP.to_subgroup c.ZQ).exists_card_eq
  set s := finrank F X.SS.T with hsdef
  set cc := finrank F X.CS.T with hccdef
  set sB := finrank F S₀ with hsBdef
  have hDcard : Nat.card D = 7 ^ (s + z) := by
    have := X.SS.card_T; rw [X.SS.card_T_eq] at this
    rw [← hXD, ← this, pow_add, ← hz]; rfl
  have hCcard : Nat.card C = 7 ^ cc := by
    have := X.CS.card_T; rw [X.CS.card_T_eq] at this
    rw [← hXC, ← this]
    have : Nat.card (X.CS.N) = 1 := Subgroup.card_bot
    rw [this, mul_one]
  have hDBcard : Nat.card (D ⊓ c.B : Subgroup P) = 7 ^ (sB + z) := by
    have h1 := X.SS.card_sub (H := c.B ⊓ D) (le_inf hZB hZD) inf_le_right
    have h2 : X.SS.sub (c.B ⊓ D) = S₀ := sub_inf X.SS c.B
    rw [h2, X.SS.card_eq] at h1
    rw [inf_comm, ← h1, pow_add, ← hz]; rfl
  have hsz6 : s + z ≤ 5 := by
    rw [hDcard] at hD6; exact (Nat.pow_le_pow_iff_right (by norm_num)).1 hD6
  have hcz : cc ≤ z := by
    have := card_le_of_le hCZ; rw [hCcard, hz] at this
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this
  have hc2 : 2 ≤ cc := by
    have := card_pow7_mul hP C hCab hCnc
    rw [hCcard] at this
    have h1 : 7 ^ 2 ≤ 7 ^ cc := by
      have := Nat.card_pos (α := pow7 C hCab); nlinarith
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h1
  -- the middle layer on `D/Z`
  have hS₀top : S₀ ≠ ⊤ := by
    intro htop
    apply hDB
    intro d hd
    have hv : X.SS.v ⟨d, hd⟩ ∈ S₀ := by rw [htop]; trivial
    exact (X.SS.mem_sub (H := c.B) hZB ⟨d, hd⟩).1 hv
  have hpairs := c.sub_pairs X.SS rfl le_rfl h3Z
  obtain ⟨hdist, hsB2⟩ := C3.middle (X.SS.act g) (X.SS.act g⁻¹) (X.SS.act_inv_mul g) S₀ hS₀top
    (c.sub_per X.SS) hpairs
  have hsBs : sB < s := Submodule.finrank_lt hS₀top
  -- the image `T = θ(B)` and the minimality count
  set H₀ : Subgroup ↥c.Q := c.B.subgroupOf c.Q
  set T := C3.imSub X.θ X.θ_mul H₀
  set t := finrank F T
  set E : Subgroup P := c.B ⊓ (centralizer (D : Set P) ⊓ c.Q)
  have hEQ : E ≤ c.Q := inf_le_right.trans inf_le_right
  have hTcount : 7 ^ t * Nat.card E = 7 ^ 6 := by
    have h1 := card_imSub X.θ X.θ_mul H₀ (E.subgroupOf c.Q) (fun x => by
      rw [mem_subgroupOf, X.θ_eq_zero, mem_subgroupOf]
      simp only [E, mem_inf, mem_centralizer_iff, SetLike.coe_mem, and_true]
      rfl)
    have h2 : Nat.card T = 7 ^ t := by
      rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_zmod]
    have h3 : Nat.card (E.subgroupOf c.Q) = Nat.card E :=
      Nat.card_congr (subgroupOfEquivOfLe hEQ).toEquiv
    have h4 : Nat.card H₀ = 7 ^ 6 := by
      rw [← c.Bcard]; exact Nat.card_congr (subgroupOfEquivOfLe c.B_le_Q).toEquiv
    rw [← h2, ← h3, ← h4]; exact h1
  have hmin := Config.minimality6 hP c hm hno hDab hDQ (fun h => hDcen h)
  rw [hDcard, hDBcard, c.Bcard] at hmin
  have htlow : s < t + sB := by
    have h1 : Nat.card E * 7 ^ (s + z) * 7 ^ t < 7 ^ 6 * 7 ^ (sB + z) * 7 ^ t :=
      Nat.mul_lt_mul_of_pos_right hmin (by positivity)
    have h2 : 7 ^ (s + z) * 7 ^ 6 < 7 ^ (sB + z) * 7 ^ t * 7 ^ 6 := by
      calc 7 ^ (s + z) * 7 ^ 6 = Nat.card E * 7 ^ (s + z) * 7 ^ t := by rw [← hTcount]; ring
        _ < _ := h1
        _ = _ := by ring
    have h3 := lt_of_mul_lt_mul_right h2 (Nat.zero_le _)
    rw [← pow_add] at h3
    have := (Nat.pow_lt_pow_iff_right (by norm_num)).1 h3
    omega
  -- `Q = ⨆ τ^i(B)`
  have hgen : ∀ x, x ∈ ⨆ i : Fin 7, H₀.map ((X.τ g) ^ (i : ℕ)).toMonoidHom := by
    set K := ⨆ i : Fin 7, H₀.map ((X.τ g) ^ (i : ℕ)).toMonoidHom
    have hle : c.Q ≤ K.map c.Q.subtype := by
      refine iSup_le fun i => ?_
      intro b hb
      rw [c.mem_Bi] at hb
      have hb' : (g ^ i.val)⁻¹ * b * g ^ i.val ∈ c.Q := c.B_le_Q hb
      refine ⟨((X.τ g) ^ i.val) ⟨_, hb'⟩, ?_, ?_⟩
      · exact mem_iSup_of_mem (⟨i.val, ZMod.val_lt i⟩ : Fin 7) ⟨⟨_, hb'⟩, hb, rfl⟩
      · show (((X.τ g ^ i.val) ⟨_, hb'⟩ : ↥X.Q) : P) = b
        rw [X.τ_pow_apply]; group
    intro x
    obtain ⟨y, hy, hyx⟩ := hle x.2
    rw [show x = y from Subtype.ext hyx.symm]; exact hy
  have hiso : ∀ x ∈ H₀, ∀ y ∈ H₀, X.β x y = 0 := by
    intro x hx y hy
    refine (X.SS.v_eq_zero).2 ?_
    change ⁅(x : P), (y : P)⁆ ∈ c.ZQ
    have : ⁅(x : P), (y : P)⁆ = 1 :=
      commutatorElement_eq_one_iff_mul_comm.2 (c.Badm.1 _ (mem_subgroupOf.1 hx) _ (mem_subgroupOf.1 hy))
    rw [this]; exact one_mem _
  have hkill : ∀ x ∈ H₀, ∀ w ∈ S₀, X.θ x w = 0 := by
    intro x hx w hw
    obtain ⟨a, ha, rfl⟩ := X.SS.mem_sub_iff.1 hw
    rw [X.θ_v, X.CS_v_eq_zero]
    exact commutatorElement_eq_one_iff_mul_comm.2 (c.Badm.1 _ ha _ (mem_subgroupOf.1 hx))
  -- unipotence
  obtain ⟨k, hk⟩ := hP.exists_card_eq
  have hgk : ∀ h : P, h ^ (7 ^ k) = 1 := fun h => by rw [← hk]; exact pow_card_eq_one'
  have hnil : ∀ (Y : Sec P) (h : P), IsNilpotent (Y.act h - 1) := fun Y h =>
    nil_of_pow _ k (by rw [← Y.act_pow, hgk, Y.act_one])
  -- dispatch to Lemmas X1/X2 (codimension one) and X3
  have hcod : sB + 1 = s := by omega
  exact C3.case_X12 X.θ X.θ_mul X.β X.β_mul_left X.β_mul_right X.β_self X.jacobi (X.τ g) H₀ hgen
    hiso (X.SS.act g) (X.SS.act g⁻¹) (X.SS.act_inv_mul g) (X.SS.act_mul_inv g) (X.CS.act g)
    (X.CS.act g⁻¹) (X.CS.act_mul_inv g) (X.θ_τ g) (X.β_τ g) X.β_span
    (show s = 3 ∨ s = 4 by omega) (show cc = 2 ∨ cc = 3 by omega)
    (show s = 4 → cc = 2 by omega) (hnil X.SS g⁻¹) (hnil X.CS g) S₀ hcod hkill hpairs
    (show 2 ≤ t by omega)
    (show cc = 3 → t ≤ 2 from fun h3 => absurd h3 (by omega))
    (show 6 ≤ cc + s → _ from fun h6 => absurd h6 (by omega))

end K7.Grp
