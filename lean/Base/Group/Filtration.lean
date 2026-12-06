import Mathlib
/-!
# The intersection filtration (§3.2 / §7.1)

`B : ι → Subgroup G` (the conjugates `B_i`), all abelian, contained in `Q` and normalised by `Q`.
`B_I = ⋂_{i∈I} B_i`, `L_r = ∏_{|I| = r} B_I`. Then
* `[B_I, B_J] = 1` if `I ∩ J ≠ ∅`, and `[B_I, B_J] ≤ B_{I∪J}` otherwise;
* `[L_r, L_s] ≤ L_{r+s}` (`r, s ≥ 1`);
* if `Q = ⨆ B_i`, then `γ_r(Q) ≤ L_r` (`Q.lowerCentralSeries k ≤ L_{k+1}`).
Normality in `Q` is expressed by `NormBy Q N` (`Q` normalises `N`).
-/
open Subgroup
open scoped commutatorElement

namespace K7.Grp

variable {G : Type*} [Group G]

/-- `Q` normalises `N` -/
def NormBy (Q N : Subgroup G) : Prop := ∀ q ∈ Q, ∀ n ∈ N, q * n * q⁻¹ ∈ N

lemma normBy_iSup {α : Type*} {Q : Subgroup G} {X : α → Subgroup G} (h : ∀ a, NormBy Q (X a)) :
    NormBy Q (⨆ a, X a) := by
  intro q hq n hn
  rw [iSup_eq_closure] at hn ⊢
  induction hn using closure_induction with
  | mem x hx =>
    obtain ⟨a, hx⟩ := Set.mem_iUnion.1 hx
    exact subset_closure (Set.mem_iUnion.2 ⟨a, h a q hq x hx⟩)
  | one => simp
  | mul x y _ _ hx hy =>
    have : q * (x * y) * q⁻¹ = (q * x * q⁻¹) * (q * y * q⁻¹) := by group
    rw [this]; exact mul_mem hx hy
  | inv x _ hx =>
    have : q * x⁻¹ * q⁻¹ = (q * x * q⁻¹)⁻¹ := by group
    rw [this]; exact inv_mem hx

/-- commutators of joins, modulo a subgroup normalised by everything involved -/
lemma commutator_iSup_le {α β : Type*} {Q N : Subgroup G} {X : α → Subgroup G}
    {Y : β → Subgroup G} (hX : ∀ a, X a ≤ Q) (hY : ∀ b, Y b ≤ Q) (hN : NormBy Q N)
    (h : ∀ a b, ⁅X a, Y b⁆ ≤ N) : ⁅⨆ a, X a, ⨆ b, Y b⁆ ≤ N := by
  have hXQ : (⨆ a, X a) ≤ Q := iSup_le hX
  have hYQ : (⨆ b, Y b) ≤ Q := iSup_le hY
  rw [commutator_le]
  intro x hx y hy
  have hxQ := hXQ hx
  have hyQ := hYQ hy
  rw [iSup_eq_closure] at hx hy
  -- first: generators `x ∈ X a` against all `y`
  have hgen : ∀ a, ∀ x ∈ X a, ∀ y ∈ closure (⋃ b, (Y b : Set G)), ⁅x, y⁆ ∈ N := by
    intro a x hx y hy
    induction hy using closure_induction with
    | mem y hy =>
      obtain ⟨b, hy⟩ := Set.mem_iUnion.1 hy
      exact h a b (commutator_mem_commutator hx hy)
    | one => rw [commutatorElement_one_right]; exact one_mem _
    | mul y1 y2 h1 h2 ih1 ih2 =>
      have h1Q : y1 ∈ Q := hYQ (by rw [iSup_eq_closure]; exact h1)
      have : ⁅x, y1 * y2⁆ = ⁅x, y1⁆ * (y1 * ⁅x, y2⁆ * y1⁻¹) := by
        simp only [commutatorElement_def]; group
      rw [this]; exact mul_mem ih1 (hN y1 h1Q _ ih2)
    | inv y h1 ih =>
      have h1Q : y ∈ Q := hYQ (by rw [iSup_eq_closure]; exact h1)
      have : ⁅x, y⁻¹⁆ = y⁻¹ * ⁅x, y⁆⁻¹ * y⁻¹⁻¹ := by simp only [commutatorElement_def]; group
      rw [this]; exact hN _ (inv_mem h1Q) _ (inv_mem ih)
  induction hx using closure_induction with
  | mem x hx =>
    obtain ⟨a, hx⟩ := Set.mem_iUnion.1 hx
    exact hgen a x hx y hy
  | one => rw [commutatorElement_one_left]; exact one_mem _
  | mul x1 x2 h1 h2 ih1 ih2 =>
    have h1Q : x1 ∈ Q := hXQ (by rw [iSup_eq_closure]; exact h1)
    have h2Q : x2 ∈ Q := hXQ (by rw [iSup_eq_closure]; exact h2)
    have : ⁅x1 * x2, y⁆ = (x1 * ⁅x2, y⁆ * x1⁻¹) * ⁅x1, y⁆ := by
      simp only [commutatorElement_def]; group
    rw [this]; exact mul_mem (hN x1 h1Q _ (ih2 h2Q)) (ih1 h1Q)
  | inv x h1 ih =>
    have h1Q : x ∈ Q := hXQ (by rw [iSup_eq_closure]; exact h1)
    have : ⁅x⁻¹, y⁆ = x⁻¹ * ⁅x, y⁆⁻¹ * x⁻¹⁻¹ := by simp only [commutatorElement_def]; group
    rw [this]; exact hN _ (inv_mem h1Q) _ (inv_mem (ih h1Q))

variable {ι : Type*} [DecidableEq ι]

/-- `B_I = ⋂_{i∈I} B_i` -/
def BI (B : ι → Subgroup G) (I : Finset ι) : Subgroup G := ⨅ i ∈ I, B i

/-- `L_r = ∏_{|I| = r} B_I` -/
def Lr (B : ι → Subgroup G) (r : ℕ) : Subgroup G := ⨆ I : {I : Finset ι // I.card = r}, BI B I

lemma mem_BI {B : ι → Subgroup G} {I : Finset ι} {x : G} : x ∈ BI B I ↔ ∀ i ∈ I, x ∈ B i := by
  simp [BI, mem_iInf]

lemma BI_le_Lr (B : ι → Subgroup G) (I : Finset ι) : BI B I ≤ Lr B I.card := by
  unfold Lr
  exact le_iSup (fun J : {J : Finset ι // J.card = I.card} => BI B J) ⟨I, rfl⟩

lemma BI_le {B : ι → Subgroup G} {Q : Subgroup G} (hBQ : ∀ i, B i ≤ Q) {I : Finset ι}
    (hI : I.Nonempty) : BI B I ≤ Q := by
  obtain ⟨i, hi⟩ := hI
  intro x hx; exact hBQ i (mem_BI.1 hx i hi)

lemma normBy_BI {B : ι → Subgroup G} {Q : Subgroup G} (hn : ∀ i, NormBy Q (B i)) (I : Finset ι) :
    NormBy Q (BI B I) := by
  intro q hq x hx
  rw [mem_BI] at hx ⊢
  intro i hi; exact hn i q hq x (hx i hi)

lemma normBy_Lr {B : ι → Subgroup G} {Q : Subgroup G} (hn : ∀ i, NormBy Q (B i)) (r : ℕ) :
    NormBy Q (Lr B r) := normBy_iSup fun I => normBy_BI hn I

lemma Lr_le {B : ι → Subgroup G} {Q : Subgroup G} (hBQ : ∀ i, B i ≤ Q) {r : ℕ} (hr : 1 ≤ r) :
    Lr B r ≤ Q :=
  iSup_le fun I => BI_le hBQ (Finset.card_pos.1 (by rw [I.2]; omega))

/-- `[B_I, B_J] ≤ L_{|I|+|J|}` -/
lemma commutator_BI_le {B : ι → Subgroup G} {Q : Subgroup G} (hBQ : ∀ i, B i ≤ Q)
    (hn : ∀ i, NormBy Q (B i)) (hab : ∀ i, ∀ x ∈ B i, ∀ y ∈ B i, x * y = y * x)
    {I J : Finset ι} (hI : I.Nonempty) (hJ : J.Nonempty) :
    ⁅BI B I, BI B J⁆ ≤ Lr B (I.card + J.card) := by
  by_cases hd : Disjoint I J
  · rw [← Finset.card_union_of_disjoint hd]
    refine le_trans ?_ (BI_le_Lr B (I ∪ J))
    rw [commutator_le]
    intro x hx y hy
    rw [mem_BI] at hx hy ⊢
    intro i hi
    rcases Finset.mem_union.1 hi with hi | hi
    · have : ⁅x, y⁆ = x * (y * x⁻¹ * y⁻¹) := by rw [commutatorElement_def]; group
      rw [this]
      exact mul_mem (hx i hi) (hn i y (BI_le hBQ hJ (mem_BI.2 hy)) _ (inv_mem (hx i hi)))
    · have : ⁅x, y⁆ = (x * y * x⁻¹) * y⁻¹ := by rw [commutatorElement_def]
      rw [this]
      exact mul_mem (hn i x (BI_le hBQ hI (mem_BI.2 hx)) _ (hy i hi)) (inv_mem (hy i hi))
  · obtain ⟨i, hiI, hiJ⟩ := Finset.not_disjoint_iff.1 hd
    rw [commutator_le]
    intro x hx y hy
    rw [mem_BI] at hx hy
    have : ⁅x, y⁆ = 1 := by
      rw [commutatorElement_eq_one_iff_mul_comm]; exact hab i x (hx i hiI) y (hy i hiJ)
    rw [this]; exact one_mem _

/-- `[L_r, L_s] ≤ L_{r+s}` -/
theorem commutator_Lr_le {B : ι → Subgroup G} {Q : Subgroup G} (hBQ : ∀ i, B i ≤ Q)
    (hn : ∀ i, NormBy Q (B i)) (hab : ∀ i, ∀ x ∈ B i, ∀ y ∈ B i, x * y = y * x)
    {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) : ⁅Lr B r, Lr B s⁆ ≤ Lr B (r + s) := by
  apply commutator_iSup_le (Q := Q)
    (fun I => BI_le hBQ (Finset.card_pos.1 (by rw [I.2]; omega)))
    (fun J => BI_le hBQ (Finset.card_pos.1 (by rw [J.2]; omega))) (normBy_Lr hn _)
  intro I J
  have := commutator_BI_le hBQ hn hab (Finset.card_pos.1 (by rw [I.2]; omega))
    (Finset.card_pos.1 (by rw [J.2]; omega))
  rwa [I.2, J.2] at this

/-- `γ_{k+1}(Q) ≤ L_{k+1}` when `Q = ⨆ B_i` -/
theorem lcs_le_Lr {B : ι → Subgroup G} {Q : Subgroup G} (hQ : Q = ⨆ i, B i)
    (hn : ∀ i, NormBy Q (B i)) (hab : ∀ i, ∀ x ∈ B i, ∀ y ∈ B i, x * y = y * x) (k : ℕ) :
    Q.lowerCentralSeries k ≤ Lr B (k + 1) := by
  have hBQ : ∀ i, B i ≤ Q := fun i => hQ ▸ le_iSup B i
  have hQL : Q ≤ Lr B 1 := by
    rw [hQ]; refine iSup_le fun i => ?_
    have : B i = BI B {i} := by ext x; simp [mem_BI]
    rw [this]; exact BI_le_Lr B {i}
  induction k with
  | zero => exact hQL
  | succ k ih =>
    rw [lowerCentralSeries_succ]
    exact (commutator_mono ih hQL).trans (commutator_Lr_le hBQ hn hab (by omega) le_rfl)

end K7.Grp
