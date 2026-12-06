import Base.Interp.Degenerate
/-!
# Interpolation lemma, part 4: echelon bases of subspaces of `K^d`

Every subspace of `Fin d → K` has an echelon basis (rows vanishing beyond strictly increasing
pivots, nonzero at the pivot); for any basis `L` of the subspace, the minor of `L` at the pivot
columns is nonzero.
-/
open Polynomial Matrix Finset

namespace K7.Interp

variable {K : Type*} [Field K]

lemma echelon_li {r d : ℕ} {B : Fin r → Fin d → K} {p : Fin r → Fin d} (hp : StrictMono p)
    (hE : ∀ i k, p i < k → B i k = 0) (hpiv : ∀ i, B i (p i) ≠ 0) : LinearIndependent K B := by
  have hBp : (Matrix.submatrix (Matrix.of B) id p).det ≠ 0 := by
    have hEB : Echelon (Matrix.of B) p := fun i k hk => hE i k hk
    rw [det_pivot hp hEB]; exact prod_ne_zero_iff.2 fun i _ => hpiv i
  exact LinearIndependent.of_comp (LinearMap.funLeft K K p)
    (Matrix.linearIndependent_rows_of_det_ne_zero hBp)

/-- the pivot minor of any basis of the span of an echelon family is nonzero -/
theorem det_pivot_ne_zero {r d : ℕ} {B : Fin r → Fin d → K} {p : Fin r → Fin d} (hp : StrictMono p)
    (hE : ∀ i k, p i < k → B i k = 0) (hpiv : ∀ i, B i (p i) ≠ 0)
    {L : Fin r → Fin d → K} (hL : LinearIndependent K L)
    (hsp : Submodule.span K (Set.range L) ≤ Submodule.span K (Set.range B)) :
    (Matrix.submatrix (Matrix.of L) id p).det ≠ 0 := by
  have hBp : (Matrix.submatrix (Matrix.of B) id p).det ≠ 0 := by
    have hEB : Echelon (Matrix.of B) p := fun i k hk => hE i k hk
    rw [det_pivot hp hEB]; exact prod_ne_zero_iff.2 fun i _ => hpiv i
  have hBpli := Matrix.linearIndependent_rows_of_det_ne_zero hBp
  have hdisj : Disjoint (Submodule.span K (Set.range L)) (LinearMap.ker (LinearMap.funLeft K K p)) := by
    rw [Submodule.disjoint_def]
    intro v hv hker
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (hsp hv)
    have h0 : ∑ i, a i • (fun k => B i (p k)) = 0 := by
      have := LinearMap.mem_ker.1 hker
      rw [map_sum] at this
      simpa [LinearMap.funLeft, Function.comp_def] using this
    have hrow : ((Matrix.of B).submatrix id p).row = fun i k => B i (p k) := rfl
    rw [hrow] at hBpli
    have := Fintype.linearIndependent_iff.1 hBpli a h0
    simp [this]
  have hli := hL.map hdisj
  have hrows : LinearIndependent K (Matrix.submatrix (Matrix.of L) id p).row := by
    convert hli using 1
    funext i k; rfl
  have hu := Matrix.linearIndependent_row_iff_isUnit.1 hrows
  exact (Matrix.isUnit_iff_isUnit_det _).1 hu |>.ne_zero

/-- the coordinate flag -/
def flagSub (d k : ℕ) : Submodule K (Fin d → K) where
  carrier := {x | ∀ j : Fin d, k ≤ (j : ℕ) → x j = 0}
  add_mem' hx hy j hj := by simp [hx j hj, hy j hj]
  zero_mem' j _ := rfl
  smul_mem' c x hx j hj := by simp [hx j hj]

lemma flagSub_top (d : ℕ) : flagSub (K := K) d d = ⊤ := by
  rw [eq_top_iff]; intro x _ j hj; exact absurd j.2 (by omega)

/-- echelon bases exist -/
theorem exists_echelon {d : ℕ} (U : Submodule K (Fin d → K)) :
    ∃ (B : Fin (Module.finrank K U) → Fin d → K) (p : Fin (Module.finrank K U) → Fin d),
      StrictMono p ∧ (∀ i k, p i < k → B i k = 0) ∧ (∀ i, B i (p i) ≠ 0) ∧
      Submodule.span K (Set.range B) = U := by
  classical
  have key : ∀ k ≤ d, ∃ (n : ℕ) (B : Fin n → Fin d → K) (p : Fin n → Fin d),
      StrictMono p ∧ (∀ i k, p i < k → B i k = 0) ∧ (∀ i, B i (p i) ≠ 0) ∧
      (∀ i, (p i : ℕ) < k) ∧ Submodule.span K (Set.range B) = U ⊓ flagSub d k := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨0, Fin.elim0, Fin.elim0, fun a => a.elim0, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0, ?_⟩
      rw [Set.range_eq_empty, Submodule.span_empty]
      symm; rw [eq_bot_iff]
      rintro x ⟨_, hx⟩
      rw [Submodule.mem_bot]; funext j; exact hx j (Nat.zero_le _)
    | succ k ih =>
      intro hk
      obtain ⟨n, B, p, hp, hE, hpiv, hlt, hsp⟩ := ih (by omega)
      have hk' : k < d := by omega
      by_cases hex : ∃ x ∈ U ⊓ flagSub d (k + 1), x ⟨k, hk'⟩ ≠ 0
      · obtain ⟨x, hx, hxk⟩ := hex
        refine ⟨n + 1, Fin.snoc B x, Fin.snoc p ⟨k, hk'⟩, ?_, ?_, ?_, ?_, ?_⟩
        · intro a b hab
          induction b using Fin.lastCases with
          | last =>
            induction a using Fin.lastCases with
            | last => exact absurd hab (lt_irrefl _)
            | cast a => simp only [Fin.snoc_castSucc, Fin.snoc_last]; exact hlt a
          | cast b =>
            induction a using Fin.lastCases with
            | last => exact absurd hab (not_lt.2 (Fin.castSucc_lt_last b).le)
            | cast a =>
              simp only [Fin.snoc_castSucc]
              exact hp (Fin.castSucc_lt_castSucc_iff.1 hab)
        · intro i j hij
          induction i using Fin.lastCases with
          | last =>
            simp only [Fin.snoc_last] at hij ⊢
            have : k < (j : ℕ) := hij
            exact hx.2 j (by omega)
          | cast i => simp only [Fin.snoc_castSucc] at hij ⊢; exact hE i j hij
        · intro i
          induction i using Fin.lastCases with
          | last => simpa using hxk
          | cast i => simpa using hpiv i
        · intro i
          induction i using Fin.lastCases with
          | last => simp
          | cast i => simp only [Fin.snoc_castSucc]; have := hlt i; omega
        · apply le_antisymm
          · rw [Submodule.span_le]
            rintro _ ⟨i, rfl⟩
            induction i using Fin.lastCases with
            | last => simpa using hx
            | cast i =>
              simp only [Fin.snoc_castSucc]
              have : B i ∈ U ⊓ flagSub d k := hsp ▸ Submodule.subset_span ⟨i, rfl⟩
              exact ⟨this.1, fun j hj => this.2 j (by omega)⟩
          · intro y hy
            set c := y ⟨k, hk'⟩ / x ⟨k, hk'⟩
            have hy' : y - c • x ∈ U ⊓ flagSub d k := by
              refine ⟨U.sub_mem hy.1 (U.smul_mem _ hx.1), fun j hj => ?_⟩
              rcases Nat.lt_or_ge (j : ℕ) (k + 1) with h | h
              · have : j = ⟨k, hk'⟩ := Fin.ext (show (j : ℕ) = k by omega)
                subst this
                simp [c, div_mul_cancel₀ _ hxk]
              · simp [hy.2 j h, hx.2 j h]
            have hmem : y - c • x ∈ Submodule.span K (Set.range (Fin.snoc B x : Fin (n+1) → _)) := by
              rw [← hsp] at hy'
              refine Submodule.span_mono ?_ hy'
              rintro _ ⟨i, rfl⟩; exact ⟨i.castSucc, by simp⟩
            have hx' : x ∈ Submodule.span K (Set.range (Fin.snoc B x : Fin (n+1) → _)) :=
              Submodule.subset_span ⟨Fin.last n, by simp⟩
            have := Submodule.add_mem _ hmem (Submodule.smul_mem _ c hx')
            simpa using this
      · push_neg at hex
        refine ⟨n, B, p, hp, hE, hpiv, fun i => by have := hlt i; omega, ?_⟩
        rw [hsp]
        apply le_antisymm
        · exact inf_le_inf_left _ fun x hx j hj => hx j (by omega)
        · rintro x ⟨hxU, hxk⟩
          refine ⟨hxU, fun j hj => ?_⟩
          rcases Nat.lt_or_ge (j : ℕ) (k + 1) with h | h
          · have : j = ⟨k, hk'⟩ := Fin.ext (show (j : ℕ) = k by omega)
            subst this; exact hex x ⟨hxU, hxk⟩
          · exact hxk j h
  obtain ⟨n, B, p, hp, hE, hpiv, -, hsp⟩ := key d le_rfl
  rw [flagSub_top, inf_top_eq] at hsp
  have hn : n = Module.finrank K U := by
    rw [← hsp, finrank_span_eq_card (echelon_li hp hE hpiv), Fintype.card_fin]
  subst hn
  exact ⟨B, p, hp, hE, hpiv, hsp⟩

end K7.Interp
