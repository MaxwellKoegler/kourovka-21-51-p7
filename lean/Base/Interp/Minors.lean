import Mathlib
/-!
# Interpolation lemma, part 1: minors of echelon matrices, top coefficients of determinants

Pure matrix algebra used in the Plücker-free proof of Lemma `interp` (see `Base/Interp.lean`).
Column selections `J : Fin r → Fin d` are compared through the bitmask `bm J = Σ 2^(J i)`, which
is the lexicographic order "from the top" used in the paper's Step 4.
-/
open Polynomial Matrix Finset

namespace K7.Interp

/-- bitmask of a column selection -/
def bm {r d : ℕ} (J : Fin r → Fin d) : ℕ := ∑ i, 2 ^ (J i : ℕ)

/-- rows of `R` vanish strictly beyond their pivot -/
def Echelon {Rg : Type*} [Zero Rg] {r d : ℕ} (R : Matrix (Fin r) (Fin d) Rg) (p : Fin r → Fin d) :
    Prop :=
  ∀ i k, p i < k → R i k = 0

lemma sum_range_two_pow (n : ℕ) : ∑ x ∈ range n, 2 ^ x + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, pow_succ]; omega

lemma sum_two_pow_lt (s : Finset ℕ) (n : ℕ) (h : ∀ x ∈ s, x < n) : ∑ x ∈ s, 2 ^ x < 2 ^ n := by
  have hs : s ⊆ range n := fun x hx => mem_range.2 (h x hx)
  have := sum_le_sum_of_subset (f := fun x => 2 ^ x) hs
  have := sum_range_two_pow n
  omega

/-- comparison of strictly monotone selections through bitmasks -/
lemma exists_top_diff {r d : ℕ} {J p : Fin r → Fin d} (hJ : StrictMono J) (hp : StrictMono p)
    (hlt : bm p < bm J) : ∃ k, p k < J k ∧ ∀ l, k < l → J l = p l := by
  classical
  have hne : ∃ k, J k ≠ p k := by
    by_contra h; push_neg at h
    have : J = p := funext h
    rw [this] at hlt; exact lt_irrefl _ hlt
  set S := univ.filter fun k => J k ≠ p k
  have hS : S.Nonempty := by obtain ⟨k, hk⟩ := hne; exact ⟨k, by simp [S, hk]⟩
  set k := S.max' hS
  have hk : J k ≠ p k := by have := S.max'_mem hS; simpa [S] using this
  have hab : ∀ l, k < l → J l = p l := by
    intro l hl; by_contra h
    have : l ≤ k := S.le_max' l (by simp [S, h])
    exact absurd hl (not_lt.2 this)
  refine ⟨k, ?_, hab⟩
  rcases lt_or_gt_of_ne hk with h | h
  · exfalso
    -- bm J < bm p
    have split : ∀ f : Fin r → Fin d, bm f = (∑ l ∈ univ.filter (· < k), 2 ^ (f l : ℕ)) +
        2 ^ (f k : ℕ) + ∑ l ∈ univ.filter (k < ·), 2 ^ (f l : ℕ) := by
      intro f
      unfold bm
      rw [← sum_filter_add_sum_filter_not univ (· < k), ← sum_filter_add_sum_filter_not
        (univ.filter fun l => ¬ l < k) (· = k)]
      have h1 : (univ.filter fun l => ¬ l < k).filter (· = k) = {k} := by
        ext l; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · rintro ⟨_, h⟩; exact h
        · rintro rfl; exact ⟨lt_irrefl _, rfl⟩
      have h2 : (univ.filter fun l => ¬ l < k).filter (fun l => ¬ l = k) = univ.filter (k < ·) := by
        ext l; simp only [mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩; exact lt_of_le_of_ne (not_lt.1 h1) (Ne.symm h2)
        · intro h; exact ⟨not_lt.2 h.le, ne_of_gt h⟩
      rw [h1, h2, sum_singleton]; ring
    have hlow : ∑ l ∈ univ.filter (· < k), 2 ^ (J l : ℕ) < 2 ^ (J k : ℕ) := by
      rw [← sum_image (f := fun x => 2 ^ x) (s := univ.filter (· < k)) (g := fun l => (J l : ℕ))
        (fun a _ b _ hab => hJ.injective (Fin.ext hab))]
      apply sum_two_pow_lt
      intro x hx
      obtain ⟨l, hl, rfl⟩ := mem_image.1 hx
      exact hJ (mem_filter.1 hl).2
    have hhigh : ∑ l ∈ univ.filter (k < ·), 2 ^ (J l : ℕ) = ∑ l ∈ univ.filter (k < ·), 2 ^ (p l : ℕ) :=
      sum_congr rfl fun l hl => by rw [hab l (mem_filter.1 hl).2]
    have hpk : 2 ^ (J k : ℕ) * 2 ≤ 2 ^ (p k : ℕ) := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) h
    have := split J; have := split p
    omega
  · exact h

/-- **vanishing of high minors** of an echelon matrix (any commutative ring) -/
theorem det_eq_zero_of_bm_gt {Rg : Type*} [CommRing Rg] {r d : ℕ} {R : Matrix (Fin r) (Fin d) Rg}
    {p J : Fin r → Fin d} (hp : StrictMono p) (hJ : StrictMono J) (hE : Echelon R p)
    (hlt : bm p < bm J) : (R.submatrix id J).det = 0 := by
  classical
  obtain ⟨k, hk, hab⟩ := exists_top_diff hJ hp hlt
  rw [det_apply]
  refine sum_eq_zero fun σ _ => ?_
  -- some `i ≥ k` has `σ i ≤ k`
  obtain ⟨i, hi, hσi⟩ : ∃ i, k ≤ i ∧ σ i ≤ k := by
    by_contra hall; push_neg at hall
    have hinj : Set.InjOn σ (univ.filter (k ≤ ·) : Finset (Fin r)) := fun a _ b _ h => σ.injective h
    have hmaps : ∀ a ∈ (univ.filter (k ≤ ·) : Finset (Fin r)), σ a ∈ univ.filter (k < ·) := by
      intro a ha; simp only [mem_filter, mem_univ, true_and] at ha ⊢; exact hall a ha
    have hcard := card_le_card_of_injOn σ hmaps hinj
    have e1 : (univ.filter (k ≤ ·) : Finset (Fin r)) = (univ.filter (k < ·)) ∪ {k} := by
      ext a; simp only [mem_filter, mem_univ, true_and, mem_union, mem_singleton]
      constructor
      · intro h; rcases lt_or_eq_of_le h with h | h
        · exact Or.inl h
        · exact Or.inr h.symm
      · rintro (h | rfl)
        · exact h.le
        · exact le_rfl
    rw [e1, card_union_of_disjoint (by simp)] at hcard
    simp at hcard
  have hz : R (σ i) (J i) = 0 := by
    apply hE
    calc p (σ i) ≤ p k := hp.monotone hσi
      _ < J k := hk
      _ ≤ J i := hJ.monotone hi
  rw [prod_eq_zero (mem_univ i) (by simp [hz]), smul_zero]

/-- the pivot minor of an echelon matrix -/
theorem det_pivot {Rg : Type*} [CommRing Rg] {r d : ℕ} {R : Matrix (Fin r) (Fin d) Rg}
    {p : Fin r → Fin d} (hp : StrictMono p) (hE : Echelon R p) :
    (R.submatrix id p).det = ∏ i, R i (p i) := by
  rw [det_of_isLowerTriangular]
  · rfl
  · intro i j hij
    exact hE i (p j) (hp hij)

/-! ### top coefficients -/

lemma coeff_mul_of_le {Rg : Type*} [CommRing Rg] {p q : Rg[X]} {m n : ℕ}
    (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) : (p * q).coeff (m + n) = p.coeff m * q.coeff n := by
  rw [coeff_mul, sum_eq_single (m, n)]
  · rintro ⟨a, b⟩ hab hne
    rw [HasAntidiagonal.mem_antidiagonal] at hab
    rcases lt_trichotomy a m with h | h | h
    · rw [coeff_eq_zero_of_natDegree_lt (p := q) (n := b) (by omega), mul_zero]
    · exfalso; apply hne; ext <;> simp <;> omega
    · rw [coeff_eq_zero_of_natDegree_lt (p := p) (n := a) (by omega), zero_mul]
  · intro h; simp at h

lemma coeff_prod_of_le {Rg ι : Type*} [CommRing Rg] (s : Finset ι) (f : ι → Rg[X]) (n : ι → ℕ)
    (h : ∀ i ∈ s, (f i).natDegree ≤ n i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, n i) = ∏ i ∈ s, (f i).coeff (n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, prod_insert ha]
    rw [coeff_mul_of_le (h a (mem_insert_self _ _))]
    · rw [ih fun i hi => h i (mem_insert_of_mem hi)]
    · refine (natDegree_prod_le _ _).trans (sum_le_sum fun i hi => h i (mem_insert_of_mem hi))

/-- top coefficient of a determinant whose `i`-th row has degree `≤ e i` -/
theorem coeff_det_of_le {Rg : Type*} [CommRing Rg] {r : ℕ} (M : Matrix (Fin r) (Fin r) Rg[X])
    (e : Fin r → ℕ) (h : ∀ i j, (M i j).natDegree ≤ e i) :
    M.det.coeff (∑ i, e i) = (Matrix.of fun i j => (M i j).coeff (e i)).det := by
  rw [det_apply, det_apply, finsetSum_coeff]
  refine sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, ← C_eq_intCast, coeff_C_mul]
  congr 1
  have he : ∑ i, e i = ∑ i, e (σ i) := (Equiv.sum_comp σ e).symm
  rw [he, coeff_prod_of_le _ _ _ fun i _ => h (σ i) i]
  rfl

end K7.Interp
