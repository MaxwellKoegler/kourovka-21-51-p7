import Base.Jac
/-!
# Hyperplanes of `F^n` as kernels of normalised functionals; kernel certificates as spans
-/
open KChk Module

namespace K7

theorem exists_hyper {n : ℕ} (W : Submodule F (Fin n → F)) (hW : finrank F W + 1 = n) :
    ∃ f : Fin n → F, f ≠ 0 ∧ ∀ x, x ∈ W ↔ ∑ i, f i * x i = 0 := by
  classical
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  rw [Module.finrank_fin_fun] at h
  have h1 : finrank F W.dualAnnihilator = 1 := by omega
  have hne : W.dualAnnihilator ≠ ⊥ := by
    intro hb; rw [hb, finrank_bot] at h1; omega
  obtain ⟨φ, hφ, hφ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  rw [Submodule.mem_dualAnnihilator] at hφ
  set f : Fin n → F := fun i => φ (fun j => if i = j then 1 else 0)
  have hφx : ∀ x, φ x = ∑ i, f i * x i := by
    intro x
    rw [LinearMap.pi_apply_eq_sum_univ φ x]
    simp [f, mul_comm]
  have hf : f ≠ 0 := by
    intro h0
    apply hφ0
    refine LinearMap.ext fun x => ?_
    rw [hφx]; simp [h0]
  refine ⟨f, hf, ?_⟩
  have hsurj : Function.Surjective φ := by
    obtain ⟨x, hx⟩ : ∃ x, φ x ≠ 0 := by
      by_contra hc; push_neg at hc; exact hφ0 (LinearMap.ext hc)
    intro y
    exact ⟨(y / φ x) • x, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hx]⟩
  have hker : finrank F (LinearMap.ker φ) + 1 = n := by
    have := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self,
      Module.finrank_fin_fun] at this
    omega
  have hle : W ≤ LinearMap.ker φ := fun w hw => hφ w hw
  have heq : W = LinearMap.ker φ := Submodule.eq_of_le_of_finrank_eq hle (by omega)
  intro x
  rw [heq, LinearMap.mem_ker, hφx]

lemma isNorm_scale : ∀ l : List ℕ, (∀ a ∈ l, a < 7) → (∃ a ∈ l, a ≠ 0) →
    ∃ c, c < 7 ∧ c ≠ 0 ∧ isNorm (l.map fun a => c * a % 7) = true
  | [], _, ⟨a, ha, _⟩ => absurd ha (by simp)
  | a :: t, hl, hex => by
    by_cases ha : a = 0
    · subst ha
      obtain ⟨c, hc7, hc0, hc⟩ := isNorm_scale t (fun b hb => hl b (by simp [hb]))
        (by obtain ⟨b, hb, hb0⟩ := hex
            rcases List.mem_cons.1 hb with rfl | hb
            · exact absurd rfl hb0
            · exact ⟨b, hb, hb0⟩)
      exact ⟨c, hc7, hc0, by simpa [isNorm] using hc⟩
    · have ha7 := hl a (by simp)
      obtain ⟨c, hc7, hc0, hca⟩ : ∃ c, c < 7 ∧ c ≠ 0 ∧ c * a % 7 = 1 := by
        interval_cases a
        · exact absurd rfl ha
        · exact ⟨1, by decide⟩
        · exact ⟨4, by decide⟩
        · exact ⟨5, by decide⟩
        · exact ⟨2, by decide⟩
        · exact ⟨3, by decide⟩
        · exact ⟨6, by decide⟩
      exact ⟨c, hc7, hc0, by simp [isNorm, hca]⟩

lemma toL_smul {n : ℕ} (c : F) (f : Fin n → F) :
    toL (c • f) = (toL f).map fun a => c.val * a % 7 := by
  simp [toL, List.map_ofFn, Function.comp_def, ZMod.val_mul]

/-- every hyperplane of `F^n` is the kernel of a normalised functional from `allVecs n` -/
theorem hyper_list {n : ℕ} (W : Submodule F (Fin n → F)) (hW : finrank F W + 1 = n) :
    ∃ fl ∈ allVecs n, isNorm fl = true ∧ ∀ x, x ∈ W ↔ fnl n fl x = 0 := by
  obtain ⟨f, hf, hW⟩ := exists_hyper W hW
  obtain ⟨i, hi⟩ : ∃ i, f i ≠ 0 := by
    by_contra h; push_neg at h; exact hf (funext h)
  obtain ⟨c, hc7, hc0, hc⟩ := isNorm_scale (toL f)
    (by simp only [toL, List.mem_ofFn]; rintro _ ⟨j, rfl⟩; exact ZMod.val_lt _)
    ⟨(f i).val, by simp only [toL, List.mem_ofFn]; exact ⟨i, rfl⟩, by simpa using hi⟩
  set c' : F := (c : F)
  have hcv : c'.val = c := ZMod.val_natCast_of_lt hc7
  have hc'0 : c' ≠ 0 := by
    intro h; apply hc0; rw [← hcv, h, ZMod.val_zero]
  refine ⟨toL (c' • f), ?_, ?_, ?_⟩
  · have := allVecs_length_mem (toL (c' • f))
      (by simp only [toL, List.mem_ofFn]; rintro _ ⟨j, rfl⟩; exact ZMod.val_lt _)
    simpa [toL] using this
  · rw [toL_smul, hcv]; exact hc
  · intro x
    rw [hW, fnl_eq, ev_toL]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    constructor
    · intro h; rw [h, mul_zero]
    · intro h; exact (mul_eq_zero.1 h).resolve_left hc'0

/-- a passing kernel certificate describes the solution space exactly -/
theorem ker_span_iff {n : ℕ} {A : List (List ℕ)} {kc : KerCert} (h : kerCheck n A kc = true)
    (x : Fin n → F) : (∀ a ∈ A, fnl n a x = 0) ↔ x ∈ spanL n kc.K := by
  constructor
  · exact ker_mem_span h x
  · intro hx
    have hK : ∀ k ∈ kc.K, ∀ a ∈ A, fnl n a (ev n k) = 0 := by
      intro k hk a ha
      simp only [kerCheck, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
      have := h.1.2 k hk a ha
      rw [← dot_cast, ← cast_mod7, this]; rfl
    intro a ha
    obtain ⟨d, rfl⟩ := mem_spanL_iff.1 hx
    rw [fnl_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [fnl_smul, hK _ (List.get_mem _ _) a ha, mul_zero]

end K7
