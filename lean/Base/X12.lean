import Base.Hyper
/-!
# Lemmas X1 and X2 of the paper (Lemma `X12`), from the Jacobi-system checker
-/
open KChk Module

namespace K7

/-! ### list lemmas -/

lemma length_flatMap_range {β : Type*} (f : ℕ → List β) (r : ℕ) (hlen : ∀ i, (f i).length = r)
    (m : ℕ) : ((List.range m).flatMap f).length = m * r := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [hlen, Nat.succ_mul]

lemma getD_flatMap_range {β : Type*} (f : ℕ → List β) (r : ℕ) (hlen : ∀ i, (f i).length = r)
    (d : β) : ∀ m i j, i < m → j < r → ((List.range m).flatMap f).getD (i * r + j) d = (f i).getD j d
  | 0, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | m + 1, i, j, hi, hj => by
    rw [List.range_succ, List.flatMap_append]
    have hl := length_flatMap_range f r hlen m
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [List.getD_append _ _ _ _ (by
        rw [hl]
        calc i * r + j < i * r + r := by omega
          _ = (i + 1) * r := by ring
          _ ≤ m * r := Nat.mul_le_mul_right _ hi)]
      exact getD_flatMap_range f r hlen d m i j hi hj
    · rw [List.getD_append_right _ _ _ _ (by omega), hl, Nat.add_sub_cancel_left]
      simp

lemma ev_nil (d : ℕ) : ev d [] = 0 := by funext i; simp [ev, vget]

lemma evH_nil (c s : ℕ) : evH c s [] = 0 := by simp [evH, ev_nil]

/-! ### tensors `γ ⊗ ℓ` -/

/-- `γ ⊗ ℓ : v ↦ (ℓ · v) γ` -/
def tens {c s : ℕ} (γ : Fin c → F) (ℓ : Fin s → F) : (Fin s → F) →ₗ[F] (Fin c → F) where
  toFun v := (∑ b, ℓ b * v b) • γ
  map_add' v w := by simp [mul_add, Finset.sum_add_distrib, add_smul]
  map_smul' a v := by
    show (∑ b, ℓ b * (a * v b)) • γ = a • ((∑ b, ℓ b * v b) • γ)
    rw [smul_smul, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun b _ => by ring

/-- `γ ↦ γ ⊗ ℓ` -/
def tensL {c s : ℕ} (ℓ : Fin s → F) : (Fin c → F) →ₗ[F] ((Fin s → F) →ₗ[F] (Fin c → F)) where
  toFun γ := tens γ ℓ
  map_add' γ δ := by ext v a; simp [tens, smul_add]
  map_smul' a γ := by ext v b; simp [tens]; ring

lemma mget_outer {c s : ℕ} (γ ℓ : List ℕ) {a b : ℕ} (ha : a < c) (hb : b < s) :
    mget s (outer c s γ ℓ) a b = vget γ a * vget ℓ b % 7 := by
  unfold mget outer vget
  rw [getD_flatMap_range _ s (by simp) 0 c a b ha hb]
  simp [hb]

lemma evH_outer (c s : ℕ) (γ ℓ : List ℕ) : evH c s (outer c s γ ℓ) = tens (ev c γ) (ev s ℓ) := by
  refine LinearMap.ext fun v => funext fun a => ?_
  rw [evH_apply]
  simp only [tens, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mget_outer γ ℓ a.2 b.2, cast_mod7, Nat.cast_mul]
  simp only [ev]; ring

lemma ev_iter (st : List ℕ) (d : ℕ) (v : List ℕ) :
    ∀ i, ev d (iter (hL st d) i v) = (junip st d ^ i) (ev d v)
  | 0 => by simp [iter]
  | i + 1 => by rw [iter, ev_hL, ev_iter st d v i, pow_succ', Module.End.mul_apply]

lemma chooseN_eq : ∀ n k, chooseN n k = Nat.choose n k
  | _, 0 => by simp [chooseN]
  | 0, _ + 1 => rfl
  | n + 1, k + 1 => by simp [chooseN, Nat.choose, chooseN_eq n k, chooseN_eq n (k + 1)]

/-- `(binom(i,0), …, binom(i,s-1))` -/
def bin (s i : ℕ) : Fin s → F := fun j => (Nat.choose i j : F)

lemma ev_binomVec (s i : ℕ) : ev s (binomVec s i) = bin s i := by
  funext j
  simp only [ev, binomVec, vget_map_range _ _ j.2, cast_mod7, chooseN_eq, bin]

/-! ### the configuration lemma -/

lemma mem_grpsOf {m r : ℕ} {g : List ℕ} (hg : g ∈ grpsOf m r) :
    ∃ i < m, ∀ a ∈ g, ∃ j < r, a = i * r + j := by
  simp only [grpsOf, List.mem_map, List.mem_range] at hg
  obtain ⟨i, hi, rfl⟩ := hg
  refine ⟨i, hi, fun a ha => ?_⟩
  simp only [List.mem_map, List.mem_range] at ha
  obtain ⟨j, hj, rfl⟩ := ha
  exact ⟨j, hj, rfl⟩

/-- **Configuration lemma.** `𝒱 = Σ_{i<m} φ_i(span K)`, generators `g i k` realising `φ_i k`,
isotropic groups `φ_i(span K)`. If the checker accepts, `α` takes values in `span W`. -/
theorem jac_config {s c d m : ℕ} (K : List (List ℕ)) (g : ℕ → List ℕ → List ℕ)
    (φ : ℕ → (Fin d → F) →ₗ[F] ((Fin s → F) →ₗ[F] (Fin c → F)))
    (hg : ∀ i < m, ∀ j < K.length, evH c s (g i (K.getD j [])) = φ i (ev d (K.getD j [])))
    {cert : JacCert}
    (h : jacCheck s c ((List.range m).flatMap fun i => K.map (g i)) (grpsOf m K.length) cert = true)
    (α : ↥(⨆ i : Fin m, (spanL d K).map (φ i)) →ₗ[F] ↥(⨆ i : Fin m, (spanL d K).map (φ i)) →ₗ[F]
      (Fin s → F))
    (halt : ∀ x, α x x = 0)
    (hjac : ∀ x y z : ↥(⨆ i : Fin m, (spanL d K).map (φ i)),
      (x : (Fin s → F) →ₗ[F] (Fin c → F)) (α y z) + (y : (Fin s → F) →ₗ[F] (Fin c → F)) (α z x) +
        (z : (Fin s → F) →ₗ[F] (Fin c → F)) (α x y) = 0)
    (hiso : ∀ i : Fin m, ∀ x y : ↥(⨆ i : Fin m, (spanL d K).map (φ i)),
      (x : (Fin s → F) →ₗ[F] (Fin c → F)) ∈ (spanL d K).map (φ i) →
      (y : (Fin s → F) →ₗ[F] (Fin c → F)) ∈ (spanL d K).map (φ i) → α x y = 0) :
    ∀ x y, α x y ∈ spanL s cert.W := by
  classical
  set r := K.length
  set gens := (List.range m).flatMap fun i => K.map (g i)
  have hlen : gens.length = m * r := length_flatMap_range _ r (by simp [r]) m
  have hget : ∀ i j, i < m → j < r → gens.getD (i * r + j) [] = g i (K.getD j []) := by
    intro i j hi hj
    rw [getD_flatMap_range _ r (by simp [r]) [] m i j hi hj]
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
      List.getD_eq_getElem _ _ hj]
  have hKmem : ∀ j < r, ev d (K.getD j []) ∈ spanL d K := by
    intro j hj
    rw [List.getD_eq_getElem _ _ hj]
    exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
  have hdec : ∀ a, a < gens.length → ∃ i < m, ∃ j < r, a = i * r + j := by
    intro a ha
    rw [hlen] at ha
    have hr : 0 < r := by
      rcases Nat.eq_zero_or_pos r with h0 | h0
      · rw [h0, mul_zero] at ha; omega
      · exact h0
    refine ⟨a / r, ?_, a % r, Nat.mod_lt _ hr, (Nat.div_add_mod' a r).symm⟩
    exact (Nat.div_lt_iff_lt_mul hr).2 ha
  have hinV : ∀ i (hi : i < m), ∀ j < r, evH c s (gens.getD (i * r + j) []) ∈ (spanL d K).map (φ i) := by
    intro i hi j hj
    rw [hget i j hi hj, hg i hi j hj]
    exact Submodule.mem_map_of_mem (hKmem j hj)
  have hmem : ∀ a, evH c s (gens.getD a []) ∈ ⨆ i : Fin m, (spanL d K).map (φ i) := by
    intro a
    by_cases ha : a < gens.length
    · obtain ⟨i, hi, j, hj, rfl⟩ := hdec a ha
      exact (le_iSup (fun i : Fin m => (spanL d K).map (φ i)) ⟨i, hi⟩) (hinV i hi j hj)
    · rw [List.getD_eq_default _ _ (not_lt.1 ha), evH_nil]; exact zero_mem _
  have hspan : (⨆ i : Fin m, (spanL d K).map (φ i)) ≤ Submodule.span F (Set.range fun a : Fin gens.length => evH c s (gens.getD a [])) := by
    refine iSup_le fun i => ?_
    rw [spanL, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    have hj : (j : ℕ) < r := j.2
    have hidx : (i : ℕ) * r + j < gens.length := by
      rw [hlen]
      calc (i : ℕ) * r + j < i * r + r := by omega
        _ = (i + 1) * r := by ring
        _ ≤ m * r := Nat.mul_le_mul_right _ i.2
    apply Submodule.subset_span
    refine ⟨⟨_, hidx⟩, ?_⟩
    simp only
    rw [hget i j i.2 hj, hg i i.2 j hj, List.getD_eq_getElem _ _ hj]
    rfl
  refine jac_sound _ h hmem hspan α halt hjac ?_
  intro grp hgrp a ha b hb
  obtain ⟨i, hi, hall⟩ := mem_grpsOf hgrp
  obtain ⟨j, hj, rfl⟩ := hall a ha
  obtain ⟨j', hj', rfl⟩ := hall b hb
  exact hiso ⟨i, hi⟩ _ _ (hinV i hi j hj) (hinV i hi j' hj')

/-- precomposition `M ↦ M ∘ θ` -/
def precompL {s c : ℕ} (θ : Module.End F (Fin s → F)) :
    ((Fin s → F) →ₗ[F] (Fin c → F)) →ₗ[F] ((Fin s → F) →ₗ[F] (Fin c → F)) where
  toFun M := M ∘ₗ θ
  map_add' _ _ := LinearMap.add_comp _ _ _
  map_smul' _ _ := LinearMap.smul_comp _ _ _

/-- **Configuration lemma, twisted by `θ`** (generators `φ_i(k) ∘ θ`). `𝒱 = Σ_{i<m} φ_i(span K)`, generators `g i k` realising `φ_i k`,
isotropic groups `φ_i(span K)`. If the checker accepts, `α` takes values in `span W`. -/
theorem jac_config_tw {s c d m : ℕ} (K : List (List ℕ)) (g : ℕ → List ℕ → List ℕ)
    (φ : ℕ → (Fin d → F) →ₗ[F] ((Fin s → F) →ₗ[F] (Fin c → F)))
    (hg : ∀ i < m, ∀ j < K.length, evH c s (g i (K.getD j [])) = φ i (ev d (K.getD j [])))
    (θ : Module.End F (Fin s → F)) {cert : JacCert}
    (h : jacCheck s c ((List.range m).flatMap fun i => K.map (g i)) (grpsOf m K.length) cert = true)
    (V : Fin m → Submodule F ((Fin s → F) →ₗ[F] (Fin c → F)))
    (hV : ∀ i : Fin m, V i = (spanL d K).map (precompL θ ∘ₗ φ i))
    (α : ↥(⨆ i, V i) →ₗ[F] ↥(⨆ i, V i) →ₗ[F] (Fin s → F))
    (halt : ∀ x, α x x = 0)
    (hjac : ∀ x y z : ↥(⨆ i, V i),
      (x : (Fin s → F) →ₗ[F] (Fin c → F)) (α y z) + (y : (Fin s → F) →ₗ[F] (Fin c → F)) (α z x) +
        (z : (Fin s → F) →ₗ[F] (Fin c → F)) (α x y) = 0)
    (hiso : ∀ i : Fin m, ∀ x y : ↥(⨆ i, V i),
      (x : (Fin s → F) →ₗ[F] (Fin c → F)) ∈ V i →
      (y : (Fin s → F) →ₗ[F] (Fin c → F)) ∈ V i → α x y = 0) :
    ∀ x y, θ (α x y) ∈ spanL s cert.W := by
  obtain rfl : V = fun i : Fin m => (spanL d K).map (precompL θ ∘ₗ φ i) := funext hV
  classical
  set r := K.length
  set gens := (List.range m).flatMap fun i => K.map (g i)
  have hlen : gens.length = m * r := length_flatMap_range _ r (by simp [r]) m
  have hget : ∀ i j, i < m → j < r → gens.getD (i * r + j) [] = g i (K.getD j []) := by
    intro i j hi hj
    rw [getD_flatMap_range _ r (by simp [r]) [] m i j hi hj]
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
      List.getD_eq_getElem _ _ hj]
  have hKmem : ∀ j < r, ev d (K.getD j []) ∈ spanL d K := by
    intro j hj
    rw [List.getD_eq_getElem _ _ hj]
    exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
  have hdec : ∀ a, a < gens.length → ∃ i < m, ∃ j < r, a = i * r + j := by
    intro a ha
    rw [hlen] at ha
    have hr : 0 < r := by
      rcases Nat.eq_zero_or_pos r with h0 | h0
      · rw [h0, mul_zero] at ha; omega
      · exact h0
    refine ⟨a / r, ?_, a % r, Nat.mod_lt _ hr, (Nat.div_add_mod' a r).symm⟩
    exact (Nat.div_lt_iff_lt_mul hr).2 ha
  have hinV : ∀ i (hi : i < m), ∀ j < r,
      evH c s (gens.getD (i * r + j) []) ∘ₗ θ ∈ (spanL d K).map (precompL θ ∘ₗ φ i) := by
    intro i hi j hj
    rw [hget i j hi hj, hg i hi j hj]
    exact Submodule.mem_map_of_mem (f := precompL θ ∘ₗ φ i) (hKmem j hj)
  have hmem : ∀ a, evH c s (gens.getD a []) ∘ₗ θ ∈
      ⨆ i : Fin m, (spanL d K).map (precompL θ ∘ₗ φ i) := by
    intro a
    by_cases ha : a < gens.length
    · obtain ⟨i, hi, j, hj, rfl⟩ := hdec a ha
      exact (le_iSup (fun i : Fin m => (spanL d K).map (precompL θ ∘ₗ φ i)) ⟨i, hi⟩) (hinV i hi j hj)
    · rw [List.getD_eq_default _ _ (not_lt.1 ha), evH_nil, LinearMap.zero_comp]; exact zero_mem _
  have hspan : (⨆ i : Fin m, (spanL d K).map (precompL θ ∘ₗ φ i)) ≤
      Submodule.span F (Set.range fun a : Fin gens.length => evH c s (gens.getD a []) ∘ₗ θ) := by
    refine iSup_le fun i => ?_
    rw [spanL, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    have hj : (j : ℕ) < r := j.2
    have hidx : (i : ℕ) * r + j < gens.length := by
      rw [hlen]
      calc (i : ℕ) * r + j < i * r + r := by omega
        _ = (i + 1) * r := by ring
        _ ≤ m * r := Nat.mul_le_mul_right _ i.2
    apply Submodule.subset_span
    refine ⟨⟨_, hidx⟩, ?_⟩
    simp only
    rw [hget i j i.2 hj, hg i i.2 j hj, List.getD_eq_getElem _ _ hj]
    rfl
  refine jac_sound_tw _ θ h hmem hspan α halt hjac ?_
  intro grp hgrp a ha b hb
  obtain ⟨i, hi, hall⟩ := mem_grpsOf hgrp
  obtain ⟨j, hj, rfl⟩ := hall a ha
  obtain ⟨j', hj', rfl⟩ := hall b hb
  exact hiso ⟨i, hi⟩ _ _ (hinV i hi j hj) (hinV i hi j' hj')

/-- **Lemma X1** (Lemma `X12`(i)), given the finite check. `u_C ∈ {J₃, J₂ ⊕ J₁, I₃}`,
`Γ₀ ⊆ C = F^3` a plane, `ℓ_i = (1, i, binom(i,2))`, `𝒱_i = u_C^i Γ₀ ⊗ ℓ_i`. -/
theorem lemma_X1_of (hx : x1Check () = true) (lamC : List ℕ) (hl : lamC ∈ [[3], [2, 1], [1, 1, 1]])
    (Γ₀ : Submodule F (Fin 3 → F)) (hΓ : finrank F Γ₀ = 2)
    (α : ↥(⨆ i : Fin 7, Γ₀.map (tensL (bin 3 i) ∘ₗ junip (starts lamC) 3 ^ (i : ℕ))) →ₗ[F]
      ↥(⨆ i : Fin 7, Γ₀.map (tensL (bin 3 i) ∘ₗ junip (starts lamC) 3 ^ (i : ℕ))) →ₗ[F] (Fin 3 → F))
    (halt : ∀ x, α x x = 0)
    (hjac : ∀ x y z : ↥(⨆ i : Fin 7, Γ₀.map (tensL (bin 3 i) ∘ₗ junip (starts lamC) 3 ^ (i : ℕ))),
      (x : (Fin 3 → F) →ₗ[F] (Fin 3 → F)) (α y z) + (y : (Fin 3 → F) →ₗ[F] (Fin 3 → F)) (α z x) +
        (z : (Fin 3 → F) →ₗ[F] (Fin 3 → F)) (α x y) = 0)
    (hiso : ∀ i : Fin 7, ∀ x y : ↥(⨆ i : Fin 7, Γ₀.map (tensL (bin 3 i) ∘ₗ junip (starts lamC) 3 ^ (i : ℕ))),
      (x : (Fin 3 → F) →ₗ[F] (Fin 3 → F)) ∈ Γ₀.map (tensL (bin 3 i) ∘ₗ junip (starts lamC) 3 ^ (i : ℕ)) →
      (y : (Fin 3 → F) →ₗ[F] (Fin 3 → F)) ∈ Γ₀.map (tensL (bin 3 i) ∘ₗ junip (starts lamC) 3 ^ (i : ℕ)) →
      α x y = 0) :
    α = 0 := by
  obtain ⟨fl, hfl, hnorm, hW⟩ := hyper_list Γ₀ (by omega)
  have hQ := List.all_eq_true.1 (List.all_eq_true.1 hx lamC hl) fl hfl
  rw [hnorm] at hQ
  simp only [Bool.not_true, Bool.false_or] at hQ
  have hQ' : (kerCheck 3 [fl] (kernelGen 3 [fl]) &&
      (jacCheck 3 3 (x1Gens lamC (kernelGen 3 [fl]).K) (grpsOf 7 (kernelGen 3 [fl]).K.length)
        (jacGen 3 3 (x1Gens lamC (kernelGen 3 [fl]).K) (grpsOf 7 (kernelGen 3 [fl]).K.length)) &&
       (jacGen 3 3 (x1Gens lamC (kernelGen 3 [fl]).K)
        (grpsOf 7 (kernelGen 3 [fl]).K.length)).W.isEmpty)) = true := hQ
  rw [Bool.and_eq_true, Bool.and_eq_true] at hQ'
  obtain ⟨hker, hjc, hWe⟩ := hQ'
  have hΓK : Γ₀ = spanL 3 (kernelGen 3 [fl]).K := by
    ext x
    rw [hW, ← ker_span_iff hker]
    simp
  subst hΓK
  have hsol := jac_config (s := 3) (c := 3) (d := 3) (m := 7) (kernelGen 3 [fl]).K
    (fun i k => outer 3 3 (iter (hL (starts lamC) 3) i k) (binomVec 3 i))
    (fun i => tensL (bin 3 i) ∘ₗ junip (starts lamC) 3 ^ i)
    (fun i _ j _ => by
      rw [evH_outer, ev_iter, ev_binomVec]; rfl)
    hjc α halt hjac hiso
  rw [List.isEmpty_iff] at hWe
  rw [hWe, spanL_nil] at hsol
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  simpa using hsol x y

/-- **Lemma X2** (Lemma `X12`(ii)), given the finite check. `S = F^4`, `C = F^2`,
`m_i = (1, i, binom(i,2), binom(i,3))`, `𝒱_i = C ⊗ m_i`. -/
theorem lemma_X2_of (hx : x2Check () = true)
    (α : ↥(⨆ i : Fin 7, LinearMap.range (tensL (c := 2) (bin 4 i))) →ₗ[F]
      ↥(⨆ i : Fin 7, LinearMap.range (tensL (c := 2) (bin 4 i))) →ₗ[F] (Fin 4 → F))
    (halt : ∀ x, α x x = 0)
    (hjac : ∀ x y z : ↥(⨆ i : Fin 7, LinearMap.range (tensL (c := 2) (bin 4 i))),
      (x : (Fin 4 → F) →ₗ[F] (Fin 2 → F)) (α y z) + (y : (Fin 4 → F) →ₗ[F] (Fin 2 → F)) (α z x) +
        (z : (Fin 4 → F) →ₗ[F] (Fin 2 → F)) (α x y) = 0)
    (hiso : ∀ i : Fin 7, ∀ x y : ↥(⨆ i : Fin 7, LinearMap.range (tensL (c := 2) (bin 4 i))),
      (x : (Fin 4 → F) →ₗ[F] (Fin 2 → F)) ∈ LinearMap.range (tensL (c := 2) (bin 4 i)) →
      (y : (Fin 4 → F) →ₗ[F] (Fin 2 → F)) ∈ LinearMap.range (tensL (c := 2) (bin 4 i)) →
      α x y = 0) :
    α = 0 := by
  have he2 : spanL 2 e2 = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have h0 : ev 2 [1, 0] ∈ spanL 2 e2 := Submodule.subset_span ⟨⟨0, by decide⟩, rfl⟩
    have h1 : ev 2 [0, 1] ∈ spanL 2 e2 := Submodule.subset_span ⟨⟨1, by decide⟩, rfl⟩
    have hv : v = v 0 • ev 2 [1, 0] + v 1 • ev 2 [0, 1] := by
      funext a; fin_cases a <;> simp [ev, vget]
    rw [hv]; exact add_mem (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1)
  have hrange : ∀ i : ℕ, LinearMap.range (tensL (c := 2) (bin 4 i)) =
      (spanL 2 e2).map (tensL (bin 4 i)) := by
    intro i; rw [he2, Submodule.map_top]
  have hx' : (jacCheck 4 2 x2Gens (grpsOf 7 2) (jacGen 4 2 x2Gens (grpsOf 7 2)) &&
      (jacGen 4 2 x2Gens (grpsOf 7 2)).W.isEmpty) = true := hx
  rw [Bool.and_eq_true] at hx'
  obtain ⟨hjc, hWe⟩ := hx'
  have key : ∀ (V : Fin 7 → Submodule F ((Fin 4 → F) →ₗ[F] (Fin 2 → F)))
      (hV : ∀ i, V i = (spanL 2 e2).map (tensL (bin 4 i)))
      (α : ↥(⨆ i, V i) →ₗ[F] ↥(⨆ i, V i) →ₗ[F] (Fin 4 → F)), (∀ x, α x x = 0) →
      (∀ x y z : ↥(⨆ i, V i), (x : (Fin 4 → F) →ₗ[F] (Fin 2 → F)) (α y z) +
        (y : (Fin 4 → F) →ₗ[F] (Fin 2 → F)) (α z x) + (z : (Fin 4 → F) →ₗ[F] (Fin 2 → F)) (α x y) = 0) →
      (∀ i, ∀ x y : ↥(⨆ i, V i), (x : (Fin 4 → F) →ₗ[F] (Fin 2 → F)) ∈ V i →
        (y : (Fin 4 → F) →ₗ[F] (Fin 2 → F)) ∈ V i → α x y = 0) → α = 0 := by
    intro V hV α halt hjac hiso
    obtain rfl : V = fun i : Fin 7 => (spanL 2 e2).map (tensL (bin 4 (i : ℕ))) := funext hV
    have hsol := jac_config (s := 4) (c := 2) (d := 2) (m := 7) e2
      (fun i k => outer 2 4 k (binomVec 4 i)) (fun i => tensL (bin 4 i))
      (fun i _ j _ => by rw [evH_outer, ev_binomVec]; rfl) hjc α halt hjac hiso
    rw [List.isEmpty_iff] at hWe
    rw [hWe, spanL_nil] at hsol
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    simpa using hsol x y
  exact key _ (fun i => hrange i) α halt hjac hiso

end K7
