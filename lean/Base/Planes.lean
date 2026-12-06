import Base.MatL
import Base.Interp.Assembly
/-!
# Planes of `F^4`: normal form
-/
open KChk Module

namespace K7

lemma vget_toL {n : ℕ} (v : Fin n → F) {j : ℕ} (hj : j < n) : vget (toL v) j = (v ⟨j, hj⟩).val := by
  simp [vget, toL, List.getD_eq_getElem?_getD, hj]

lemma toL_mem_allVecs {n : ℕ} (v : Fin n → F) : toL v ∈ allVecs n := by
  have := allVecs_length_mem (toL v)
    (by simp only [toL, List.mem_ofFn]; rintro _ ⟨j, rfl⟩; exact ZMod.val_lt _)
  simpa [toL] using this

lemma spanL_pair (d : ℕ) (x y : List ℕ) : spanL d [x, y] = Submodule.span F {ev d x, ev d y} := by
  unfold spanL
  congr 1
  ext v
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, rfl⟩
    fin_cases j <;> simp
  · rintro (rfl | rfl)
    · exact ⟨⟨0, by simp⟩, rfl⟩
    · exact ⟨⟨1, by simp⟩, rfl⟩

lemma val_mod_eq_one {a : F} (h : a = 1) : a.val % 7 = 1 := by subst h; decide
lemma val_mod_eq_zero {a : F} (h : a = 0) : a.val % 7 = 0 := by subst h; decide

/-- every plane of `F^4` has a basis in the normal form enumerated by the checker -/
theorem plane_normal (P : Submodule F (Fin 4 → F)) (hP : finrank F P = 2) :
    ∃ b0 ∈ allVecs 4, ∃ b1 ∈ allVecs 4, (∃ pp ∈ pivPairs, pivCond b0 b1 pp.1 pp.2 = true) ∧
      spanL 4 [b0, b1] = P := by
  obtain ⟨B, p, hp, hE, hpiv, hsp⟩ := Interp.exists_echelon' P hP
  set v0 : Fin 4 → F := (B 0 (p 0))⁻¹ • B 0 with hv0
  set w : Fin 4 → F := (B 1 (p 1))⁻¹ • B 1 with hw
  set v1 : Fin 4 → F := w - w (p 0) • v0 with hv1
  have hp01 : p 0 < p 1 := hp (by decide)
  have hv0p : v0 (p 0) = 1 := by simp [v0, inv_mul_cancel₀ (hpiv 0)]
  have hv0z : ∀ j, p 0 < j → v0 j = 0 := fun j hj => by simp [v0, hE 0 j hj]
  have hwp : w (p 1) = 1 := by simp [w, inv_mul_cancel₀ (hpiv 1)]
  have hwz : ∀ j, p 1 < j → w j = 0 := fun j hj => by simp [w, hE 1 j hj]
  have hv1p : v1 (p 1) = 1 := by simp [v1, hwp, hv0z _ hp01]
  have hv1z : ∀ j, p 1 < j → v1 j = 0 := fun j hj => by
    simp [v1, hwz j hj, hv0z j (hp01.trans hj)]
  have hv1p0 : v1 (p 0) = 0 := by simp [v1, hv0p]
  refine ⟨toL v0, toL_mem_allVecs v0, toL v1, toL_mem_allVecs v1, ⟨(p 0, p 1), ?_, ?_⟩, ?_⟩
  · simp only [pivPairs, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
    exact ⟨p 1, (p 1).2, p 0, hp01, rfl, rfl⟩
  · simp only [pivCond, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [vget_toL v0 (p 0).2]; exact val_mod_eq_one hv0p
    · intro j hj
      by_cases hjp : j ≤ p 0
      · exact Or.inl hjp
      · right; rw [vget_toL v0 hj]
        exact val_mod_eq_zero (hv0z _ (by simp [Fin.lt_def]; omega))
    · rw [vget_toL v1 (p 1).2]; exact val_mod_eq_one hv1p
    · intro j hj
      by_cases hjp : j ≤ p 1
      · exact Or.inl hjp
      · right; rw [vget_toL v1 hj]
        exact val_mod_eq_zero (hv1z _ (by simp [Fin.lt_def]; omega))
    · rw [vget_toL v1 (p 0).2]; exact val_mod_eq_zero hv1p0
  · rw [spanL_pair, ev_toL, ev_toL, ← hsp]
    have hB0 : B 0 ∈ Submodule.span F (Set.range B) := Submodule.subset_span ⟨0, rfl⟩
    have hB1 : B 1 ∈ Submodule.span F (Set.range B) := Submodule.subset_span ⟨1, rfl⟩
    have hv0m : v0 ∈ Submodule.span F (Set.range B) := Submodule.smul_mem _ _ hB0
    have hwm : w ∈ Submodule.span F (Set.range B) := Submodule.smul_mem _ _ hB1
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ (rfl | rfl)
      · exact hv0m
      · exact Submodule.sub_mem _ hwm (Submodule.smul_mem _ _ hv0m)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have h0 : v0 ∈ Submodule.span F {v0, v1} := Submodule.subset_span (by simp)
      have h1 : v1 ∈ Submodule.span F {v0, v1} := Submodule.subset_span (by simp)
      fin_cases i
      · have : B 0 = B 0 (p 0) • v0 := by
          simp [v0, smul_smul, mul_inv_cancel₀ (hpiv 0)]
        simp only [Fin.zero_eta, SetLike.mem_coe]
        rw [this]; exact Submodule.smul_mem _ _ h0
      · have : B 1 = B 1 (p 1) • (v1 + w (p 0) • v0) := by
          simp [v1, w, smul_smul, mul_inv_cancel₀ (hpiv 1)]
        simp only [Fin.mk_one, SetLike.mem_coe]
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.add_mem _ h1 (Submodule.smul_mem _ _ h0))

end K7
