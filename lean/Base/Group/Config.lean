import Base.Group.Top7
import Base.Group.Minimality
import Base.Group.F3
import Base.Group.Cyclic
import Base.Group.ZinB
/-!
# Configurations (§3.1, §7.1): from `(P, M, B, g)` to the abstract hypotheses

A `Config P e n` is `M ⊴ P` of index 7, `B ⊴ M` admissible of order `7^n` (`Adm e`: abelian, and
of exponent 7 when `e = true`, i.e. case (b)), and `g ∉ M`. We put `B_i = g^i B g^{-i}`
(`i ∈ ZMod 7`, defined with the representative `i.val`; well defined mod 7 as `g^7 ∈ M`) and
`Q = ⨆ B_i`, and derive the hypotheses used by the abstract lemmas `top_layers`, `minimality`,
`cyclic_corollary`, `exists_config_above`, `centralizer_eq_self`:
* `B_i ⊴ M`, `B_i ≤ M`, `B_i` admissible, `g` permutes the `B_i` cyclically;
* conjugation by any `p ∈ P` shifts the index (`p ∈ g^k M`), so `Q` and all `L_r` are normal in `P`;
* `L₄` is abelian (two 4-subsets of `ZMod 7` meet) and admissible;
* `|L₄| ≤ 7^6` from "no normal admissible subgroup of order `7^7`" (the paper's (eq n7)) + (F1);
* `top_layers` for configurations (n = 7), with class `≤ 5` and, in case (b), exponent 7 of `Q`
  ((F3′)), hence every subgroup of `Q` is admissible.
For minimal configurations (`IsMinimal`: `|Q|` least among all configurations), the minimality
lemma, Corollary `cyclic`, Lemma `ZinB` and Lemma `T1` in configuration form.
-/
open Subgroup Kourovka
open scoped commutatorElement

namespace K7.Grp

variable {P : Type*} [Group P] [Finite P]

/-- admissibility: abelian, and of exponent 7 in case (b) (`e = true`) -/
def Adm (e : Bool) (K : Subgroup P) : Prop :=
  IsAbelianSubgroup K ∧ (e = true → ∀ x ∈ K, x ^ 7 = 1)

lemma Adm.mono {e : Bool} {K L : Subgroup P} (h : Adm e L) (hKL : K ≤ L) : Adm e K :=
  ⟨fun x hx y hy => h.1 x (hKL hx) y (hKL hy), fun he x hx => h.2 he x (hKL hx)⟩

/-- a join of pairwise commuting subgroups is abelian -/
lemma iSup_abelian {α : Type*} {X : α → Subgroup P}
    (h : ∀ a b, ∀ x ∈ X a, ∀ y ∈ X b, x * y = y * x) : IsAbelianSubgroup (⨆ a, X a) := by
  have hle : (⨆ a, X a) ≤ centralizer ((⨆ a, X a : Subgroup P) : Set P) := by
    refine iSup_le fun a => ?_
    rw [le_centralizer_iff]
    refine iSup_le fun b => ?_
    intro y hy
    rw [mem_centralizer_iff]
    intro x hx
    exact h a b x hx y hy
  intro x hx y hy
  exact (mem_centralizer_iff.1 (hle hx) y hy).symm

/-- `H ⊔ K` is abelian if `H`, `K` are abelian and commute elementwise -/
lemma sup_abelian {H K : Subgroup P} (hH : IsAbelianSubgroup H) (hK : IsAbelianSubgroup K)
    (hHK : ∀ x ∈ H, ∀ y ∈ K, x * y = y * x) : IsAbelianSubgroup (H ⊔ K) := by
  have : H ⊔ K = ⨆ b : Bool, cond b H K := by
    rw [iSup_bool_eq]; rfl
  rw [this]
  apply iSup_abelian
  intro a b x hx y hy
  cases a <;> cases b <;> simp only [cond_true, cond_false] at hx hy
  · exact hK x hx y hy
  · exact (hHK y hy x hx).symm
  · exact hHK x hx y hy
  · exact hH x hx y hy

lemma abelian_lcs {H : Subgroup P} (hH : IsAbelianSubgroup H) (k : ℕ) :
    H.lowerCentralSeries (k + 1) = ⊥ := by
  have h1 : H.lowerCentralSeries 1 = ⊥ := by
    rw [lowerCentralSeries_succ, lowerCentralSeries_zero]
    apply le_bot_iff.1
    rw [commutator_le]
    intro x hx y hy
    rw [mem_bot, commutatorElement_eq_one_iff_mul_comm]
    exact hH x hx y hy
  exact le_bot_iff.1 (h1 ▸ H.lowerCentralSeries_antitone (by omega : 1 ≤ k + 1))

/-- from (eq n7)-type hypothesis "no normal admissible subgroup of order `7^(k+1)`" via (F1):
every normal admissible subgroup has order `≤ 7^k` -/
lemma card_le_of_no [Fact (Nat.Prime 7)] (hP : IsPGroup 7 P) {e : Bool} {k : ℕ}
    (hno : ∀ K : Subgroup P, K.Normal → Adm e K → Nat.card K ≠ 7 ^ (k + 1))
    {A : Subgroup P} [A.Normal] (hA : Adm e A) : Nat.card A ≤ 7 ^ k := by
  obtain ⟨m, hm⟩ := (hP.to_subgroup A).exists_card_eq
  by_contra h
  push_neg at h
  rw [hm] at h
  have hkm : k + 1 ≤ m := (Nat.pow_lt_pow_iff_right (by norm_num)).1 h
  obtain ⟨K, hKn, hKA, hKc⟩ := exists_normal_le hP (N := A) (k := k + 1)
    (hm ▸ Nat.pow_dvd_pow 7 hkm)
  exact hno K hKn (hA.mono hKA) hKc

/-- A configuration: `M ⊴ P` of index 7, `B ⊴ M` admissible of order `7^n`, `g ∉ M`. -/
structure Config (P : Type*) [Group P] [Finite P] (e : Bool) (n : ℕ) where
  M : Subgroup P
  M_normal : M.Normal
  M_index : M.index = 7
  B : Subgroup P
  BM : B ≤ M
  Bn : NormalIn M B
  Badm : Adm e B
  Bcard : Nat.card B = 7 ^ n
  g : P
  gM : g ∉ M

namespace Config

variable {e : Bool} {n : ℕ} (c : Config P e n)

lemma card_quot : Nat.card (P ⧸ c.M) = 7 := c.M_index

lemma pow_seven_mem : c.g ^ 7 ∈ c.M := by
  haveI := c.M_normal
  have h := pow_card_eq_one' (G := P ⧸ c.M) (x := (c.g : P ⧸ c.M))
  rw [c.card_quot, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h
  exact h

lemma conj_mem_M {m : P} (hm : m ∈ c.M) (h : P) : h⁻¹ * m * h ∈ c.M := by
  haveI := c.M_normal
  simpa using c.M_normal.conj_mem m hm h⁻¹

lemma mem_mod (a : ℕ) (x : P) :
    (c.g ^ a)⁻¹ * x * c.g ^ a ∈ c.B ↔ (c.g ^ (a % 7))⁻¹ * x * c.g ^ (a % 7) ∈ c.B := by
  set m := c.g ^ (7 * (a / 7)) with hmdef
  have hm : m ∈ c.M := by rw [hmdef, pow_mul]; exact pow_mem c.pow_seven_mem _
  have ha : c.g ^ a = c.g ^ (a % 7) * m := by rw [hmdef, ← pow_add, Nat.mod_add_div]
  set y := (c.g ^ (a % 7))⁻¹ * x * c.g ^ (a % 7)
  have hy : (c.g ^ a)⁻¹ * x * c.g ^ a = m⁻¹ * y * m := by rw [ha]; simp only [y]; group
  rw [hy]
  constructor
  · intro h
    have := c.Bn m hm _ h
    rwa [show m * (m⁻¹ * y * m) * m⁻¹ = y by group] at this
  · intro h
    have := c.Bn m⁻¹ (inv_mem hm) _ h
    rwa [inv_inv] at this

/-- `B_i = g^i B g^{-i}` (representative `i.val`) -/
def Bi (i : ZMod 7) : Subgroup P where
  carrier := {x | (c.g ^ i.val)⁻¹ * x * c.g ^ i.val ∈ c.B}
  mul_mem' {x y} hx hy := by
    have := mul_mem hx hy
    simp only [Set.mem_setOf_eq] at this ⊢
    rwa [show (c.g ^ i.val)⁻¹ * x * c.g ^ i.val * ((c.g ^ i.val)⁻¹ * y * c.g ^ i.val) =
      (c.g ^ i.val)⁻¹ * (x * y) * c.g ^ i.val by group] at this
  one_mem' := by simp
  inv_mem' {x} hx := by
    have := inv_mem hx
    simp only [Set.mem_setOf_eq] at this ⊢
    rwa [show ((c.g ^ i.val)⁻¹ * x * c.g ^ i.val)⁻¹ = (c.g ^ i.val)⁻¹ * x⁻¹ * c.g ^ i.val by
      group] at this

lemma mem_Bi (i : ZMod 7) (x : P) : x ∈ c.Bi i ↔ (c.g ^ i.val)⁻¹ * x * c.g ^ i.val ∈ c.B :=
  Iff.rfl

lemma mem_Bi_nat (a : ℕ) (x : P) : x ∈ c.Bi a ↔ (c.g ^ a)⁻¹ * x * c.g ^ a ∈ c.B := by
  rw [mem_Bi, ZMod.val_natCast]; exact (c.mem_mod a x).symm

lemma Bi_zero : c.Bi 0 = c.B := by ext x; simp [mem_Bi]

/-- `g` permutes the `B_i` cyclically -/
lemma hg (i : ZMod 7) (x : P) : x ∈ c.Bi i ↔ c.g * x * c.g⁻¹ ∈ c.Bi (i + 1) := by
  have : i + 1 = ((i.val + 1 : ℕ) : ZMod 7) := by push_cast; rw [ZMod.natCast_zmod_val]
  rw [this, mem_Bi_nat, mem_Bi, pow_succ]
  rw [show (c.g ^ i.val * c.g)⁻¹ * (c.g * x * c.g⁻¹) * (c.g ^ i.val * c.g) =
    (c.g ^ i.val)⁻¹ * x * c.g ^ i.val by group]

lemma Bi_le_M (i : ZMod 7) : c.Bi i ≤ c.M := by
  intro x hx
  rw [mem_Bi] at hx
  have := c.conj_mem_M (c.BM hx) (c.g ^ i.val)⁻¹
  rwa [show ((c.g ^ i.val)⁻¹)⁻¹ * ((c.g ^ i.val)⁻¹ * x * c.g ^ i.val) * (c.g ^ i.val)⁻¹ = x by
    group] at this

lemma Bi_normalIn (i : ZMod 7) : NormalIn c.M (c.Bi i) := by
  intro m hm x hx
  rw [mem_Bi] at hx ⊢
  set h := c.g ^ i.val
  have := c.Bn _ (c.conj_mem_M hm h) _ hx
  rwa [show h⁻¹ * m * h * (h⁻¹ * x * h) * (h⁻¹ * m * h)⁻¹ = h⁻¹ * (m * x * m⁻¹) * h by group]
    at this

lemma Bi_adm (i : ZMod 7) : Adm e (c.Bi i) := by
  set h := c.g ^ i.val
  refine ⟨fun x hx y hy => ?_, fun he x hx => ?_⟩
  · rw [mem_Bi] at hx hy
    have := c.Badm.1 _ hx _ hy
    calc x * y = h * ((h⁻¹ * x * h) * (h⁻¹ * y * h)) * h⁻¹ := by group
      _ = h * ((h⁻¹ * y * h) * (h⁻¹ * x * h)) * h⁻¹ := by rw [this]
      _ = y * x := by group
  · rw [mem_Bi] at hx
    have h7 := c.Badm.2 he _ hx
    have e2 : (h⁻¹ * x * h) ^ 7 = h⁻¹ * x ^ 7 * h := by
      rw [show h⁻¹ * x * h = h⁻¹ * x * h⁻¹⁻¹ by rw [inv_inv], conj_pow, inv_inv]
    calc x ^ 7 = h * (h⁻¹ * x ^ 7 * h) * h⁻¹ := by group
      _ = 1 := by rw [← e2, h7]; group

/-- `Q = B_0 B_1 ⋯ B_6` -/
def Q : Subgroup P := ⨆ i, c.Bi i

lemma Bi_le_Q (i : ZMod 7) : c.Bi i ≤ c.Q := le_iSup c.Bi i

lemma B_le_Q : c.B ≤ c.Q := c.Bi_zero ▸ c.Bi_le_Q 0

lemma Q_le_M : c.Q ≤ c.M := iSup_le c.Bi_le_M

lemma normBy (i : ZMod 7) : NormBy c.Q (c.Bi i) :=
  fun q hq x hx => c.Bi_normalIn i q (c.Q_le_M hq) x hx

lemma Bi_abelian (i : ZMod 7) : ∀ x ∈ c.Bi i, ∀ y ∈ c.Bi i, x * y = y * x := (c.Bi_adm i).1

/-- every `p ∈ P` lies in some coset `g^k M` -/
lemma exists_coset (p : P) : ∃ k : ℕ, (c.g ^ k)⁻¹ * p ∈ c.M := by
  haveI := c.M_normal
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hg1 : (c.g : P ⧸ c.M) ≠ 1 := by rw [Ne, QuotientGroup.eq_one_iff]; exact c.gM
  have hp := mem_zpowers_of_prime_card c.card_quot hg1 (g' := (p : P ⧸ c.M))
  rw [← mem_powers_iff_mem_zpowers] at hp
  obtain ⟨k, hk⟩ := hp
  refine ⟨k, ?_⟩
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
    QuotientGroup.mk_pow, ← (hk : (c.g : P ⧸ c.M) ^ k = p), inv_mul_cancel]

/-- conjugation by any `p ∈ P` shifts the index of the `B_i` -/
lemma conj_shift (p : P) : ∃ k : ZMod 7, ∀ i x, x ∈ c.Bi i → p * x * p⁻¹ ∈ c.Bi (i + k) := by
  obtain ⟨k, hk⟩ := c.exists_coset p
  refine ⟨k, fun i x hx => ?_⟩
  set m := (c.g ^ k)⁻¹ * p
  have h1 := c.Bi_normalIn i m hk x hx
  have h2 := (conj_mem_iff c.hg k i _).1 h1
  rwa [show c.g ^ k * (m * x * m⁻¹) * (c.g ^ k)⁻¹ = p * x * p⁻¹ by simp only [m]; group] at h2

/-- generic: an index shift preserves every `L_r` -/
lemma Lr_conj {B : ZMod 7 → Subgroup P} {p : P} {k : ZMod 7}
    (h : ∀ i x, x ∈ B i → p * x * p⁻¹ ∈ B (i + k)) (r : ℕ) :
    ∀ x ∈ Lr B r, p * x * p⁻¹ ∈ Lr B r := by
  have : Lr B r ≤ (Lr B r).comap (MulAut.conj p).toMonoidHom := by
    refine iSup_le fun I => ?_
    intro y hy
    rw [mem_comap]
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    have hc : (I.1.image (· + k)).card = r := by
      rw [Finset.card_image_of_injective _ (add_left_injective k), I.2]
    have := BI_le_Lr B (I.1.image (· + k))
    rw [hc] at this
    apply this
    rw [mem_BI] at hy ⊢
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
    exact h i y (hy i hi)
  exact fun x hx => this hx

instance Q_normal : c.Q.Normal := by
  constructor
  intro x hx p
  obtain ⟨k, hk⟩ := c.conj_shift p
  have : c.Q ≤ c.Q.comap (MulAut.conj p).toMonoidHom := by
    refine iSup_le fun i => ?_
    intro y hy
    rw [mem_comap]
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    exact c.Bi_le_Q _ (hk i y hy)
  exact this hx

instance Lr_normal (r : ℕ) : (Lr c.Bi r).Normal := by
  constructor
  intro x hx p
  obtain ⟨k, hk⟩ := c.conj_shift p
  exact Lr_conj hk r x hx

/-- two 4-subsets of `ZMod 7` meet -/
lemma meet4 {I J : Finset (ZMod 7)} (hI : I.card = 4) (hJ : J.card = 4) : ¬ Disjoint I J := by
  intro hd
  have h1 := Finset.card_union_of_disjoint hd
  have h2 := Finset.card_le_univ (I ∪ J)
  rw [h1, hI, hJ, ZMod.card] at h2
  omega

/-- `L₄` is abelian -/
lemma L4_abelian : IsAbelianSubgroup (Lr c.Bi 4) := by
  apply iSup_abelian
  intro I J x hx y hy
  obtain ⟨i, hiI, hiJ⟩ := Finset.not_disjoint_iff.1 (meet4 I.2 J.2)
  exact c.Bi_abelian i x (mem_BI.1 hx i hiI) y (mem_BI.1 hy i hiJ)

/-- exponent 7 of `Q` once `Q` has class `≤ 6` (F3′) -/
lemma Q_exp (hcl : c.Q.lowerCentralSeries 6 = ⊥) (he : e = true) : ∀ x ∈ c.Q, x ^ 7 = 1 := by
  intro x hx
  apply exponent_seven c.Bi c.Bi_le_Q (fun i => c.normBy i) c.Bi_abelian
    (fun i => (c.Bi_adm i).2 he) hcl Finset.univ
  simpa [Q] using hx

/-- `L₄` is admissible -/
lemma L4_adm : Adm e (Lr c.Bi 4) := by
  refine ⟨c.L4_abelian, fun he x hx => ?_⟩
  have hab := c.L4_abelian
  have hcl := abelian_lcs hab 5
  have := exponent_seven (Q := Lr c.Bi 4) (fun I : {I : Finset (ZMod 7) // I.card = 4} => BI c.Bi I)
    (fun I => BI_le_Lr c.Bi I.1 |>.trans (by rw [I.2]))
    (fun I q hq b hb => by
      rw [hab q hq b (by have := BI_le_Lr c.Bi I.1; rw [I.2] at this; exact this hb)]
      rw [mul_inv_cancel_right]; exact hb)
    (fun I x hx y hy => by
      obtain ⟨i, hi⟩ := Finset.card_pos.1 (by rw [I.2]; norm_num : 0 < I.1.card)
      exact c.Bi_abelian i x (mem_BI.1 hx i hi) y (mem_BI.1 hy i hi))
    (fun I x hx => by
      obtain ⟨i, hi⟩ := Finset.card_pos.1 (by rw [I.2]; norm_num : 0 < I.1.card)
      exact (c.Bi_adm i).2 he x (mem_BI.1 hx i hi))
    hcl Finset.univ
  apply this
  simpa [Lr] using hx

/-- `|L₄| ≤ 7^6` from (eq n7) -/
lemma L4_card [Fact (Nat.Prime 7)] (hP : IsPGroup 7 P)
    (hno : ∀ K : Subgroup P, K.Normal → Adm e K → Nat.card K ≠ 7 ^ 7) :
    Nat.card (Lr c.Bi 4) ≤ 7 ^ 6 :=
  card_le_of_no hP (k := 6) hno c.L4_adm

/-- **Lemma `n7top` for configurations** (n = 7): `L₅ = L₆ = L₇ ≤ Z(Q)`, `Q` has class `≤ 5`
(`γ₆(Q) = 1`), and in case (b) `Q` has exponent 7. -/
theorem top_layers7 [Fact (Nat.Prime 7)] (hP : IsPGroup 7 P) (c : Config P e 7)
    (hno : ∀ K : Subgroup P, K.Normal → Adm e K → Nat.card K ≠ 7 ^ 7) :
    Lr c.Bi 5 = Lr c.Bi 7 ∧ Lr c.Bi 6 = Lr c.Bi 7 ∧ (∀ x ∈ Lr c.Bi 7, ∀ q ∈ c.Q, x * q = q * x) ∧
      c.Q.lowerCentralSeries 5 = ⊥ ∧ (e = true → ∀ x ∈ c.Q, x ^ 7 = 1) := by
  have hQ7 : 7 ^ 7 ≤ Nat.card c.Q := c.Bcard ▸ card_le_of_le c.B_le_Q
  obtain ⟨h5, h6, hc⟩ := top_layers hP (B := c.Bi) (Q := c.Q) rfl c.normBy c.Bi_abelian c.hg
    (c.L4_card hP hno) hQ7 (fun K hKn hKQ hKab hcl =>
      hno K hKn ⟨hKab, fun he x hx => c.Q_exp hcl he x (hKQ hx)⟩)
  have hcl5 : c.Q.lowerCentralSeries 5 = ⊥ := by
    apply le_bot_iff.1
    rw [lowerCentralSeries_succ, commutator_le]
    intro x hx q hq
    have hx7 : x ∈ Lr c.Bi 7 := h5 ▸ lcs_le_Lr (B := c.Bi) rfl c.normBy c.Bi_abelian 4 hx
    rw [mem_bot, commutatorElement_eq_one_iff_mul_comm]
    exact hc x hx7 q hq
  have hcl6 : c.Q.lowerCentralSeries 6 = ⊥ :=
    le_bot_iff.1 (hcl5 ▸ c.Q.lowerCentralSeries_antitone (by norm_num : 5 ≤ 6))
  exact ⟨h5, h6, hc, hcl5, c.Q_exp hcl6⟩

/-- in a configuration with `n = 7`, every abelian subgroup of `Q` is admissible -/
lemma adm_le_Q [Fact (Nat.Prime 7)] (hP : IsPGroup 7 P) (c : Config P e 7)
    (hno : ∀ K : Subgroup P, K.Normal → Adm e K → Nat.card K ≠ 7 ^ 7)
    {X : Subgroup P} (hX : X ≤ c.Q) (hab : IsAbelianSubgroup X) : Adm e X :=
  ⟨hab, fun he x hx => (top_layers7 hP c hno).2.2.2.2 he x (hX hx)⟩

/-- the normal closure of `B` lies in every normal subgroup containing `B` -/
lemma Q_le_of_normal {E : Subgroup P} [hE : E.Normal] (hB : c.B ≤ E) : c.Q ≤ E := by
  refine iSup_le fun i => fun x hx => ?_
  rw [mem_Bi] at hx
  have := hE.conj_mem _ (hB hx) (c.g ^ i.val)
  rwa [show c.g ^ i.val * ((c.g ^ i.val)⁻¹ * x * c.g ^ i.val) * (c.g ^ i.val)⁻¹ = x by group]
    at this

/-- the same `M`, `g` with another `B'` -/
def withB (B' : Subgroup P) (hBM : B' ≤ c.M) (hBn : NormalIn c.M B') (hadm : Adm e B')
    (hc : Nat.card B' = 7 ^ n) : Config P e n :=
  ⟨c.M, c.M_normal, c.M_index, B', hBM, hBn, hadm, hc, c.g, c.gM⟩

/-- `(M, B)` is a minimal configuration: `|Q|` is least among all configurations -/
def IsMinimal : Prop := ∀ c' : Config P e n, Nat.card c.Q ≤ Nat.card c'.Q

/-- the hypothesis `hmin` of the minimality lemma, for a normal `E` smaller than `Q` -/
lemma hmin_of_minimal (hm : c.IsMinimal) {E : Subgroup P} [E.Normal]
    (hE : Nat.card E < Nat.card c.Q) :
    ∀ B', B' ≤ c.M → NormalIn c.M B' → IsAbelianSubgroup B' → Adm e B' →
      Nat.card B' = Nat.card c.B → ¬ B' ≤ E := by
  intro B' hBM hBn _ hadm hc hBE
  have := hm (c.withB B' hBM hBn hadm (hc.trans c.Bcard))
  have h2 := card_le_of_le ((c.withB B' hBM hBn hadm (hc.trans c.Bcard)).Q_le_of_normal hBE)
  omega

/-- `Z(Q)` as a subgroup of `P` -/
def ZQ : Subgroup P := centralizer (c.Q : Set P) ⊓ c.Q

lemma mem_ZQ {x : P} : x ∈ c.ZQ ↔ x ∈ c.Q ∧ ∀ q ∈ c.Q, x * q = q * x := by
  simp only [ZQ, mem_inf, mem_centralizer_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2, fun q hq => (h1 q hq).symm⟩
  · rintro ⟨h1, h2⟩; exact ⟨fun q hq => (h2 q hq).symm, h1⟩

instance ZQ_normal : c.ZQ.Normal := by unfold ZQ; infer_instance

lemma card_lt_of_not_central {A : Subgroup P} (hAZ : ¬ ∀ a ∈ A, ∀ q ∈ c.Q, a * q = q * a) :
    Nat.card (centralizer (A : Set P) ⊓ c.Q : Subgroup P) < Nat.card c.Q := by
  by_contra h
  push_neg at h
  have heq := eq_of_le_of_card_ge (inf_le_right : centralizer (A : Set P) ⊓ c.Q ≤ c.Q) h
  apply hAZ
  intro a ha q hq
  rw [← heq] at hq
  exact mem_centralizer_iff.1 (mem_inf.1 hq).1 a ha

/-- the admissibility hypothesis `hadm` of the minimality lemma, for `E = C_Q(A)` -/
lemma hadm_centralizer [Fact (Nat.Prime 7)] (hP : IsPGroup 7 P) (c : Config P e 7)
    (hno : ∀ K : Subgroup P, K.Normal → Adm e K → Nat.card K ≠ 7 ^ 7)
    {A : Subgroup P} [A.Normal] (hAab : IsAbelianSubgroup A) (hAQ : A ≤ c.Q) :
    ∀ B', B' ≤ (c.B ⊓ (centralizer (A : Set P) ⊓ c.Q)) ⊔ A → Adm e B' := by
  intro B' hB'
  refine Adm.mono (adm_le_Q hP c hno ?_ ?_) hB'
  · exact sup_le (inf_le_left.trans c.B_le_Q) hAQ
  · refine sup_abelian (fun x hx y hy => c.Badm.1 x (mem_inf.1 hx).1 y (mem_inf.1 hy).1) hAab ?_
    intro x hx a ha
    exact (mem_centralizer_iff.1 (mem_inf.1 (mem_inf.1 hx).2).1 a ha).symm

/-- **Minimality lemma, configuration form** (n = 7): for a minimal configuration and
`A ⊴ P` abelian, `A ≤ Q`, `A ≰ Z(Q)`: `|B ∩ C_Q(A)| · |A| < |B| · |A ∩ B|`. -/
theorem minimality7 [Fact (Nat.Prime 7)] (hP : IsPGroup 7 P) (c : Config P e 7)
    (hm : c.IsMinimal) (hno : ∀ K : Subgroup P, K.Normal → Adm e K → Nat.card K ≠ 7 ^ 7)
    {A : Subgroup P} [A.Normal] (hAab : IsAbelianSubgroup A) (hAQ : A ≤ c.Q)
    (hAZ : ¬ ∀ a ∈ A, ∀ q ∈ c.Q, a * q = q * a) :
    Nat.card (c.B ⊓ (centralizer (A : Set P) ⊓ c.Q) : Subgroup P) * Nat.card A <
      Nat.card c.B * Nat.card (A ⊓ c.B : Subgroup P) := by
  have hAE : A ≤ centralizer (A : Set P) ⊓ c.Q :=
    le_inf (fun x hx => mem_centralizer_iff.2 fun y hy => hAab y hy x hx) hAQ
  have hEc : ∀ e ∈ centralizer (A : Set P) ⊓ c.Q, ∀ a ∈ A, e * a = a * e :=
    fun e he a ha => (mem_centralizer_iff.1 (mem_inf.1 he).1 a ha).symm
  exact minimality hP c.BM c.Bn c.Badm.1 hAab hAE (hAQ.trans c.Q_le_M) hEc (Adm e)
    (hadm_centralizer hP c hno hAab hAQ) (c.hmin_of_minimal hm (c.card_lt_of_not_central hAZ))

/-- **Corollary `cyclic`, configuration form**: for a minimal configuration and `A ⊴ P` abelian,
`A ≤ Q`, with `[A, Q]` central in `Q` and cyclic, `A ≤ Z(Q)`. -/
theorem cyclic7 [Fact (Nat.Prime 7)] (hP : IsPGroup 7 P) (c : Config P e 7)
    (hm : c.IsMinimal) (hno : ∀ K : Subgroup P, K.Normal → Adm e K → Nat.card K ≠ 7 ^ 7)
    {A : Subgroup P} [A.Normal] (hAab : IsAbelianSubgroup A) (hAQ : A ≤ c.Q)
    (hcen : ∀ x ∈ ⁅A, c.Q⁆, ∀ q ∈ c.Q, x * q = q * x) [IsCyclic ↥(⁅A, c.Q⁆ : Subgroup P)] :
    ∀ a ∈ A, ∀ q ∈ c.Q, a * q = q * a := by
  by_contra hAZ
  exact cyclic_corollary hP c.BM c.Bn c.Badm.1 c.B_le_Q hAab hAQ (hAQ.trans c.Q_le_M) hcen
    (Adm e) (hadm_centralizer hP c hno hAab hAQ)
    (c.hmin_of_minimal hm (c.card_lt_of_not_central hAZ))

/-- **Lemma `T1`, configuration form**: `A ⊴ P` admissible of order `7^6`, `A ≤ Q` ⇒
`C_Q(A) = A`. -/
theorem T1_7 [Fact (Nat.Prime 7)] (hP : IsPGroup 7 P) (c : Config P e 7)
    (hno : ∀ K : Subgroup P, K.Normal → Adm e K → Nat.card K ≠ 7 ^ 7)
    {A : Subgroup P} [A.Normal] (hA : Adm e A) (hAc : Nat.card A = 7 ^ 6) (hAQ : A ≤ c.Q) :
    centralizer (A : Set P) ⊓ c.Q = A :=
  centralizer_eq_self hP hAQ hA.1 hAc (Adm e) (fun K hKQ hK => adm_le_Q hP c hno hKQ hK)
    (fun K hKn _ hK => hno K hKn hK)

/-- **Lemma `ZinB`, configuration form**: a minimal configuration can be replaced by one with
the same `M`, `g`, `Q` (hence again minimal) and `Z(Q) ≤ B`. -/
theorem ZinB7 [Fact (Nat.Prime 7)] (hP : IsPGroup 7 P) (c : Config P e 7)
    (hm : c.IsMinimal) (hno : ∀ K : Subgroup P, K.Normal → Adm e K → Nat.card K ≠ 7 ^ 7) :
    ∃ c' : Config P e 7, c'.M = c.M ∧ c'.g = c.g ∧ c'.Q = c.Q ∧ c'.IsMinimal ∧ c.ZQ ≤ c'.B := by
  have hZab : IsAbelianSubgroup c.ZQ := fun x hx y hy =>
    (c.mem_ZQ.1 hx).2 y (c.mem_ZQ.1 hy).1
  have hZQ : c.ZQ ≤ c.Q := inf_le_right
  have hZc : Nat.card c.ZQ ≤ 7 ^ 7 :=
    (card_le_of_no hP (k := 6) hno (adm_le_Q hP c hno hZQ hZab)).trans (by norm_num)
  obtain ⟨B', hZB', hB'BZ, hB'n, hB'ab, hB'c⟩ := exists_config_above hP c.BM c.Bn c.Badm.1
    (hZQ.trans c.Q_le_M) hZab (fun z hz b hb => (c.mem_ZQ.1 hz).2 b (c.B_le_Q hb)) c.Bcard hZc
  have hB'Q : B' ≤ c.Q := hB'BZ.trans (sup_le c.B_le_Q hZQ)
  set c' := c.withB B' (hB'Q.trans c.Q_le_M) hB'n (adm_le_Q hP c hno hB'Q hB'ab) hB'c
  have hQ' : c'.Q = c.Q := eq_of_le_of_card_ge (c'.Q_le_of_normal hB'Q) (hm c')
  refine ⟨c', rfl, rfl, hQ', fun c'' => hQ' ▸ hm c'', hZB'⟩

/-- consequences of `Z(Q) ≤ B` (Lemma `ZinB`): `Z(Q) ≤ B_i` for all `i`, and `Z(Q) = L₇`
(`= L₅ = L₆` by `top_layers7`). -/
theorem ZQ_eq_L7 [Fact (Nat.Prime 7)] (hP : IsPGroup 7 P) (c : Config P e 7)
    (hno : ∀ K : Subgroup P, K.Normal → Adm e K → Nat.card K ≠ 7 ^ 7) (hZB : c.ZQ ≤ c.B) :
    (∀ i, c.ZQ ≤ c.Bi i) ∧ c.ZQ = Lr c.Bi 7 := by
  have hZi : ∀ i, c.ZQ ≤ c.Bi i := by
    intro i x hx
    rw [mem_Bi]
    apply hZB
    have := c.ZQ_normal.conj_mem x hx (c.g ^ i.val)⁻¹
    rwa [inv_inv] at this
  refine ⟨hZi, le_antisymm (fun x hx => mem_Lr_seven.2 fun i => hZi i hx) ?_⟩
  intro x hx
  exact c.mem_ZQ.2 ⟨Lr_le c.Bi_le_Q (by norm_num) hx, (top_layers7 hP c hno).2.2.1 x hx⟩

end Config
end K7.Grp
