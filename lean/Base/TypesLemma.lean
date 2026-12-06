import Base.LemmaN40
import KChk.Types
/-!
# The Jordan-types lemma (paper, Lemma `types` in Section 9): every joint type is (I), (K), (E) or (L)
-/
open KChk

namespace K7

/-- `l` is a partition: non-increasing positive parts -/
def IsPart (l : List ℕ) : Prop := l.Pairwise (· ≥ ·) ∧ ∀ a ∈ l, 0 < a

/-- the Jordan basis vector `x^c_s` (zero if `s` is beyond the block, as in the paper) -/
def bvec (lam : List ℕ) (c s : ℕ) : Fin lam.sum → F :=
  if s < lam.getD c 0 then fun k => if (k : ℕ) = bidx lam c s then 1 else 0 else 0

/-- `β` is alternating and `h`-equivariant for the joint type `(lam, mu)` -/
def EquivAlt (lam mu : List ℕ)
    (β : (Fin lam.sum → F) →ₗ[F] (Fin lam.sum → F) →ₗ[F] (Fin mu.sum → F)) : Prop :=
  (∀ x, β x x = 0) ∧ ∀ x y, β (jordanUnip lam x) (jordanUnip lam y) = jordanUnip mu (β x y)

/-- type (I): blocks of length `≤ 7` and condition (ii) of the interpolation lemma for every `β` -/
def TypeI (lam mu : List ℕ) : Prop :=
  (∀ a ∈ lam, a ≤ 7) ∧ ∀ β, EquivAlt lam mu β → ∀ c c' i j u w : ℕ, (c, i) ≠ (c', j) → 7 ≤ u + w →
    β (bvec lam c (i + u)) (bvec lam c' (j + w)) = 0

/-- type (K): `ker (h-1)^r` is isotropic for every `β` -/
def TypeK (lam mu : List ℕ) (r : ℕ) : Prop :=
  ∀ β, EquivAlt lam mu β → ∀ x ∈ LinearMap.ker ((jordanUnip lam - 1) ^ r),
    ∀ y ∈ LinearMap.ker ((jordanUnip lam - 1) ^ r), β x y = 0

/-- type (E): exactly one block of length 8, all others of length `≤ 7` -/
def TypeE (lam : List ℕ) : Prop := lam.count 8 = 1 ∧ ∀ a ∈ lam, a = 8 ∨ a ≤ 7

/-! ### partitions -/

lemma mem_partsAux : ∀ (l : List ℕ) (f n mx : ℕ), l.Pairwise (· ≥ ·) → (∀ a ∈ l, 0 < a ∧ a ≤ mx) →
    l.sum = n → n ≤ f → l ∈ partsAux f n mx
  | [], f, n, mx, _, _, hs, _ => by
    simp at hs; subst hs; cases f <;> simp [partsAux]
  | a :: rest, f, n, mx, hp, ha, hs, hf => by
    obtain ⟨ha0, hamx⟩ := ha a (by simp)
    simp only [List.sum_cons] at hs
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [partsAux, List.mem_flatMap, List.mem_range, List.mem_map]
    refine ⟨a - 1, by omega, rest, ?_, by congr 1; omega⟩
    rw [List.pairwise_cons] at hp
    apply mem_partsAux rest f' _ _ hp.2
    · intro b hb
      exact ⟨(ha b (by simp [hb])).1, by have := hp.1 b hb; omega⟩
    · omega
    · omega

lemma mem_parts {l : List ℕ} (hl : IsPart l) : l ∈ parts l.sum :=
  mem_partsAux l _ _ _ hl.1 (fun a ha => ⟨hl.2 a ha, List.le_sum_of_mem ha⟩) rfl le_rfl

/-! ### block positions -/

lemma startsAux_getD : ∀ (l : List ℕ) (off c : ℕ), c < l.length →
    (startsAux off l).getD c 0 = off + (l.take c).sum
  | [], _, _, h => by simp at h
  | a :: l, off, 0, _ => by simp [startsAux]
  | a :: l, off, c + 1, h => by
    simp only [startsAux, List.getD_cons_succ, List.take_succ_cons, List.sum_cons]
    rw [startsAux_getD l (off + a) c (by simpa using h)]; ring

lemma bidx_lt {lam : List ℕ} {c s : ℕ} (hs : s < lam.getD c 0) : bidx lam c s < lam.sum := by
  have hc : c < lam.length := by
    by_contra h; rw [List.getD_eq_default _ _ (by omega)] at hs; simp at hs
  rw [List.getD_eq_getElem _ _ hc] at hs
  unfold bidx starts
  rw [startsAux_getD lam 0 c hc, zero_add]
  have h1 : (lam.take (c + 1)).sum = (lam.take c).sum + lam[c] := by
    rw [List.sum_take_succ _ _ hc]
  have h2 : (lam.take (c + 1)).sum ≤ lam.sum := (List.take_sublist _ _).sum_le_sum (fun _ _ => Nat.zero_le _)
  omega

lemma bvec_eq_single {lam : List ℕ} {c s : ℕ} (hs : s < lam.getD c 0) :
    bvec lam c s = Pi.single ⟨bidx lam c s, bidx_lt hs⟩ 1 := by
  funext k; unfold bvec; rw [if_pos hs]; simp [Pi.single_apply, Fin.ext_iff]

/-! ### linear functionals on coefficient vectors -/

def bcLin (d m : ℕ) (a b : Fin d) (w : Fin m) : (Fin (d * d * m) → F) →ₗ[F] F where
  toFun c := bcM d m c a b w
  map_add' c c' := bcM_add d m c c' a b w
  map_smul' x c := bcM_smul d m x c a b w

lemma ev_iter_Dl (st : List ℕ) (d r : ℕ) (v : List ℕ) :
    ev d ((List.range r).foldl (fun v _ => Dl st d v) v) = (jnil st d ^ r) (ev d v) := by
  induction r generalizing v with
  | zero => simp
  | succ r ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ev_Dl, ih, pow_succ',
      Module.End.mul_apply]

lemma fnl_powMat (st : List ℕ) (d r c : ℕ) (hc : c < d) (x : Fin d → F) :
    fnl d ((powMat st d r).getD c []) x = (jnil st d ^ r) x ⟨c, hc⟩ := by
  have key : ∀ j : Fin d, (vget ((powMat st d r).getD c []) j : F) =
      (jnil st d ^ r) (Pi.single j 1) ⟨c, hc⟩ := by
    intro j
    rw [List.getD_eq_getElem _ _ (by simp [powMat, hc]), vget_of_length (by simp [powMat])]
    simp only [powMat, List.getElem_map, List.getElem_range]
    rw [← ev_unit d j j.2, ← ev_iter_Dl]
    rfl
  simp only [fnl, key]
  conv_rhs => rw [show x = ∑ j, x j • Pi.single j 1 from by
    funext i; simp [Finset.sum_apply, Pi.single_apply]]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

/-! ### the check implies the lemma -/

theorem typeCheck_sound {m z : ℕ} {lam mu : List ℕ} (hm : mu.sum = m)
    (h : typeCheck m z lam mu = true) :
    TypeI lam mu ∨ TypeK lam mu (7 - z) ∨ TypeE lam ∨ (m = z ∧ (lam, mu) ∈ types40) := by
  subst hm
  simp only [typeCheck, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem]
    at h
  obtain ⟨hker, hcase⟩ := h
  generalize kernelGen (lam.sum * lam.sum * mu.sum) (eqSystem (starts lam) lam.sum (starts mu) mu.sum)
    = kc at hker hcase
  -- expansion of the coefficient vector of any admissible β
  have hexp : ∀ β, EquivAlt lam mu β → ∀ (Φ : (Fin (lam.sum * lam.sum * mu.sum) → F) →ₗ[F] F),
      Φ (coef β) = ∑ s : Fin kc.K.length, xe (coef β) (kc.fs.getD s 0) * Φ (ev _ (kc.K.get s)) := by
    intro β hβ Φ
    have hk := ker_sound hker _ (coef_mem_ker _ _ β hβ.1 hβ.2)
    conv_lhs => rw [hk]
    rw [map_sum]; simp
  rcases hcase with ((hI | hK) | hE) | hL
  · -- type (I)
    left
    simp only [condI, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true,
      Bool.not_eq_eq_eq_not, Bool.not_true, beq_iff_eq] at hI
    refine ⟨hI.1, fun β hβ c c' i j u w hne huw => ?_⟩
    by_cases h1 : i + u < lam.getD c 0
    swap; · have h0 : bvec lam c (i + u) = 0 := by unfold bvec; rw [if_neg h1]
            rw [h0]; simp
    by_cases h2 : j + w < lam.getD c' 0
    swap; · have h0 : bvec lam c' (j + w) = 0 := by unfold bvec; rw [if_neg h2]
            rw [h0]; simp
    rw [bvec_eq_single h1, bvec_eq_single h2]
    funext w'
    have hc : c < lam.length := by
      by_contra hh; rw [List.getD_eq_default _ _ (by omega)] at h1; simp at h1
    have hc' : c' < lam.length := by
      by_contra hh; rw [List.getD_eq_default _ _ (by omega)] at h2; simp at h2
    have hb1 : (c, i + u) ∈ blocks lam := by
      simp only [blocks, List.mem_flatMap, List.mem_map, List.mem_range]; exact ⟨c, hc, _, h1, rfl⟩
    have hb2 : (c', j + w) ∈ blocks lam := by
      simp only [blocks, List.mem_flatMap, List.mem_map, List.mem_range]; exact ⟨c', hc', _, h2, rfl⟩
    have hcov : covered c (i + u) c' (j + w) = true := by
      simp only [covered, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
        Bool.or_eq_true, bne_iff_ne, ne_eq]
      refine ⟨u, by omega, w, by omega, huw, ?_⟩
      by_cases hcc : c = c'
      · right; subst hcc; intro hh; apply hne; simp; omega
      · left; exact hcc
    have hv := hI.2 _ hb1 _ hb2
    rw [← bcM_coef β hβ.1]
    have := hexp β hβ (bcLin _ _ ⟨bidx lam c (i + u), bidx_lt h1⟩ ⟨bidx lam c' (j + w), bidx_lt h2⟩ w')
    simp only [bcLin, LinearMap.coe_mk, AddHom.coe_mk] at this
    rw [this]
    refine Finset.sum_eq_zero fun s _ => ?_
    rcases hv with hv | hv
    · simp [hcov] at hv
    · have := hv w' (List.mem_range.2 w'.2) (kc.K.get s).toArray (List.mem_map.2 ⟨_, List.get_mem _ _, rfl⟩)
      rw [← bcA_cast, (cast_eq_zero_iff _).2 (by simpa [bcv] using this)]; simp
  · -- type (K)
    right; left
    simp only [condK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hK
    obtain ⟨hk2, hiso⟩ := hK
    intro β hβ
    have hsub : ∀ x ∈ LinearMap.ker ((jordanUnip lam - 1) ^ (7 - z)),
        x ∈ spanL lam.sum (kernelGen lam.sum (powMat (starts lam) lam.sum (7 - z))).K := by
      intro x hx
      apply ker_mem_span hk2
      intro a ha
      obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem ha
      have hcd : c < lam.sum := by simpa [powMat] using hc
      rw [← List.getD_eq_getElem _ [] hc, fnl_powMat _ _ _ c hcd]
      have : jordanUnip lam - 1 = jnil (starts lam) lam.sum := by
        simp [jordanUnip, junip]
      rw [LinearMap.mem_ker, this] at hx
      rw [hx]; rfl
    intro x hx y hy
    refine iso_of_gen β _ ?_ x (hsub x hx) y (hsub y hy)
    intro a b; funext w
    rw [← phiM_coef β hβ.1, hexp β hβ]
    refine Finset.sum_eq_zero fun s _ => ?_
    have := hiso _ (List.get_mem _ a) _ (List.get_mem _ b) w (List.mem_range.2 w.2) (kc.K.get s).toArray
      (List.mem_map.2 ⟨_, List.get_mem _ _, rfl⟩)
    rw [← phiA_cast, (cast_eq_zero_iff _).2 this]; simp
  · right; right; left
    simp only [condE, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at hE
    exact ⟨hE.1, hE.2⟩
  · right; right; right; exact hL

/-- the finite computation over all joint types (native code) -/
theorem allTypesCheck_true : allTypesCheck () = true := by native_decide

/-- **Jordan-types lemma** (paper, Lemma `types`). -/
theorem jordan_types (m z : ℕ) (hm2 : 2 ≤ m) (hmz : m ≤ z) (hz : z ≤ 5) (lam mu : List ℕ)
    (hlam : IsPart lam) (hmu : IsPart mu) (hmsum : mu.sum = m) (hd1 : 1 ≤ lam.sum)
    (hd : lam.sum ≤ (m + 1) * (6 - z)) :
    TypeI lam mu ∨ TypeK lam mu (7 - z) ∨ TypeE lam ∨ (m = z ∧ (lam, mu) ∈ types40) := by
  apply typeCheck_sound hmsum
  have h := allTypesCheck_true
  simp only [allTypesCheck, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_eq_eq_not,
    Bool.not_true, decide_eq_false_iff_not, beq_iff_eq] at h
  have hd' : lam.sum < (m + 1) * (6 - m) + 1 := by
    have : (m + 1) * (6 - z) ≤ (m + 1) * (6 - m) := Nat.mul_le_mul_left _ (by omega)
    omega
  rcases h m (by omega) with h | h
  · simp at h; omega
  · rcases h lam.sum hd' with h | h
    · omega
    · have hmu' := mem_parts hmu; rw [hmsum] at hmu'
      refine typeCheckZ_spec (h lam (mem_parts hlam) mu hmu') ?_
      simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, hmz, hd⟩

end K7
