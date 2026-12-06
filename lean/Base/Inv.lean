import Base.LinAlg
import KChk.Inv
/-!
# Soundness of the invariant-subspace enumeration
-/
open KChk

namespace K7

/-- the nilpotent Jordan operator with block starts `st` on `F^d` -/
def jnil (st : List ℕ) (d : ℕ) : Module.End F (Fin d → F) where
  toFun x i := if (i : ℕ) ∈ st then 0 else x ⟨(i : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩
  map_add' x y := by funext i; by_cases h : (i : ℕ) ∈ st <;> simp [h]
  map_smul' c x := by funext i; by_cases h : (i : ℕ) ∈ st <;> simp [h]

lemma jnil_apply (st : List ℕ) (d : ℕ) (x : Fin d → F) (i : Fin d) :
    jnil st d x i = if (i : ℕ) ∈ st then 0 else x ⟨(i : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ :=
  rfl

/-- lift a vector to a list -/
def toL {d : ℕ} (x : Fin d → F) : List ℕ := List.ofFn fun i => (x i).val

@[simp] lemma ev_toL {d : ℕ} (x : Fin d → F) : ev d (toL x) = x := by
  funext i; simp only [ev, toL, vget]; rw [List.getD_eq_getElem _ _ (by simp)]; simp

lemma vget_of_length {v : List ℕ} {i : ℕ} (h : i < v.length) : vget v i = v[i] := by
  unfold vget; exact List.getD_eq_getElem _ _ h

lemma ev_Dl (st : List ℕ) (d : ℕ) (v : List ℕ) : ev d (Dl st d v) = jnil st d (ev d v) := by
  funext i
  rw [jnil_apply]
  simp only [ev, Dl]
  rw [vget_of_length (by simp)]
  simp only [List.getElem_map, List.getElem_range, List.contains_iff_mem]
  split_ifs <;> simp

lemma ev_unit (n j : ℕ) (hj : j < n) : ev n (unit n j) = Pi.single ⟨j, hj⟩ 1 := by
  funext i
  simp only [ev, unit]
  rw [vget_of_length (by simp)]
  simp only [List.getElem_map, List.getElem_range, Pi.single_apply, Fin.ext_iff]
  split_ifs <;> simp_all

/-! ### nilpotency -/

lemma jnil_pow_apply (st : List ℕ) (d : ℕ) (h0 : 0 ∈ st) :
    ∀ k (x : Fin d → F) (i : Fin d), (i : ℕ) < k → ((jnil st d) ^ k) x i = 0 := by
  intro k
  induction k with
  | zero => intro x i h; omega
  | succ k ih =>
    intro x i hi
    rw [pow_succ', Module.End.mul_apply, jnil_apply]
    split_ifs with h
    · rfl
    · have : (i : ℕ) ≠ 0 := fun h' => h (h' ▸ h0)
      exact ih x _ (by simp; omega)

lemma jnil_pow_d (st : List ℕ) (d : ℕ) (h0 : 0 ∈ st) : (jnil st d) ^ d = 0 := by
  ext x i; simpa using jnil_pow_apply st d h0 d (Pi.single x 1) i i.2

lemma map_ne_self {d : ℕ} (D : Module.End F (Fin d → F)) (hD : D ^ d = 0)
    (U : Submodule F (Fin d → F)) (hU : U ≠ ⊥) : U.map D ≠ U := by
  intro h
  have : ∀ j, U.map (D ^ j) = U := by
    intro j; induction j with
    | zero => rw [pow_zero, Module.End.one_eq_id, Submodule.map_id]
    | succ j ih =>
      rw [pow_succ, Module.End.mul_eq_comp, Submodule.map_comp, h, ih]
  apply hU; rw [← this d, hD]; simp

/-- hyperplane step: an invariant subspace of dimension `k+1` is `U' ⊔ ⟨x⟩` with `U'` invariant
of dimension `k`, `D x ∈ U'`, `x ∉ U'`. -/
lemma hyperplane {d : ℕ} (D : Module.End F (Fin d → F)) (hD : D ^ d = 0)
    (U : Submodule F (Fin d → F)) (hinv : ∀ x ∈ U, D x ∈ U) (k : ℕ)
    (hk : Module.finrank F U = k + 1) :
    ∃ U' : Submodule F (Fin d → F), (∀ x ∈ U', D x ∈ U') ∧ Module.finrank F U' = k ∧
      ∃ x ∈ U, D x ∈ U' ∧ x ∉ U' ∧ U = U' ⊔ Submodule.span F {x} := by
  have hU : U ≠ ⊥ := by intro h; rw [h] at hk; simp at hk
  have hle : U.map D ≤ U := by rintro _ ⟨y, hy, rfl⟩; exact hinv y hy
  have hlt : U.map D < U := lt_of_le_of_ne hle (map_ne_self D hD U hU)
  obtain ⟨x, hxU, hxn⟩ := SetLike.exists_of_lt hlt
  set S : Submodule F U := (U.map D).comap U.subtype
  have hxS : (⟨x, hxU⟩ : U) ∉ S := by simpa [S] using hxn
  obtain ⟨f, hfx, hfS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hxS inferInstance
  have hDS : ∀ y (hy : y ∈ U), f ⟨D y, hinv y hy⟩ = 0 := by
    intro y hy
    have : (⟨D y, hinv y hy⟩ : U) ∈ S := by simp [S]; exact ⟨y, hy, rfl⟩
    have h2 : f ⟨D y, hinv y hy⟩ ∈ S.map f := ⟨_, this, rfl⟩
    rw [hfS] at h2; simpa using h2
  refine ⟨(LinearMap.ker f).map U.subtype, ?_, ?_, x, hxU, ?_, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    refine ⟨⟨D y, hinv y y.2⟩, ?_, rfl⟩
    simpa using hDS y y.2
  · rw [Submodule.finrank_map_subtype_eq]
    have hr := LinearMap.finrank_range_add_finrank_ker f
    have htop : LinearMap.range f = ⊤ := by
      rw [LinearMap.range_eq_top]; intro c
      refine ⟨(c / f ⟨x, hxU⟩) • ⟨x, hxU⟩, ?_⟩
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hfx]
    rw [htop, finrank_top, Module.finrank_self, hk] at hr
    omega
  · exact ⟨⟨D x, hinv x hxU⟩, by simpa using hDS x hxU, rfl⟩
  · rintro ⟨y, hy, hyx⟩
    have : y = ⟨x, hxU⟩ := Subtype.ext hyx
    exact hfx (this ▸ hy)
  · apply le_antisymm
    · intro w hw
      set c := f ⟨w, hw⟩ / f ⟨x, hxU⟩
      have hw' : w = (w - c • x) + c • x := by abel
      rw [hw']
      refine Submodule.add_mem_sup ⟨⟨w - c • x, U.sub_mem hw (U.smul_mem _ hxU)⟩, ?_, rfl⟩
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x))
      have : (⟨w - c • x, U.sub_mem hw (U.smul_mem _ hxU)⟩ : U) = ⟨w, hw⟩ - c • ⟨x, hxU⟩ := rfl
      have hmem : (⟨w, hw⟩ - c • ⟨x, hxU⟩ : U) ∈ LinearMap.ker f := by
        rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hfx, sub_self]
      rw [this]; exact hmem
    · refine sup_le ?_ ?_
      · rintro _ ⟨y, _, rfl⟩; exact y.2
      · rw [Submodule.span_le]; simpa using hxU

/-! ### the reduction map as a linear map -/

lemma xe_add {n : ℕ} (x y : Fin n → F) (c : ℕ) : xe (x + y) c = xe x c + xe y c := by
  unfold xe; split_ifs <;> simp
lemma xe_smul {n : ℕ} (a : F) (x : Fin n → F) (c : ℕ) : xe (a • x) c = a * xe x c := by
  unfold xe; split_ifs <;> simp

/-- `y ↦ y - Σ_j y(ps_j) • L_j` -/
def redLin (d : ℕ) (L : List (List ℕ)) (ps : List ℕ) : Module.End F (Fin d → F) where
  toFun y := y - ∑ j : Fin L.length, xe y (ps.getD j 0) • ev d (L.get j)
  map_add' x y := by
    simp only [xe_add, add_smul, Finset.sum_add_distrib]; abel
  map_smul' a x := by
    simp only [xe_smul, mul_smul, ← Finset.smul_sum, RingHom.id_apply, smul_sub]

lemma redLin_apply (d : ℕ) (L : List (List ℕ)) (ps : List ℕ) (y : Fin d → F) :
    redLin d L ps y = y - ∑ j : Fin L.length, xe y (ps.getD j 0) • ev d (L.get j) := rfl

lemma ev_red_lin {d : ℕ} {L : List (List ℕ)} {ps : List ℕ} (hP : Piv d L ps) (y : List ℕ) :
    ev d (red L ps y) = redLin d L ps (ev d y) := by
  rw [ev_red, ev_lincomb, redLin_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : (j : ℕ) < ps.length := hP.len ▸ j.2
  congr 1
  rw [vget_of_length (by simpa using hj), List.getElem_map, List.getD_eq_getElem _ _ hj, xe,
    dif_pos (hP.lt _ hj)]
  rfl

lemma sub_redLin_mem (d : ℕ) (L : List (List ℕ)) (ps : List ℕ) (y : Fin d → F) :
    y - redLin d L ps y ∈ spanL d L := by
  rw [redLin_apply, sub_sub_cancel]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

lemma redLin_eq_zero_of_mem {d : ℕ} {L : List (List ℕ)} {ps : List ℕ} (hP : Piv d L ps)
    {y : Fin d → F} (hy : y ∈ spanL d L) : redLin d L ps y = 0 := by
  rw [← ev_toL y] at hy ⊢
  rw [← ev_red_lin hP]; exact red_eq_zero_of_mem hP hy

/-! ### the preimage matrix -/

lemma fnl_preMat {st : List ℕ} {d : ℕ} {e : Elem} (hP : Piv d e.1 e.2) (c : ℕ) (hc : c < d)
    (x : Fin d → F) :
    fnl d ((preMat st d e).getD c []) x = redLin d e.1 e.2 (jnil st d x) ⟨c, hc⟩ := by
  have key : ∀ j : Fin d, (vget ((preMat st d e).getD c []) j : F) =
      redLin d e.1 e.2 (jnil st d (Pi.single j 1)) ⟨c, hc⟩ := by
    intro j
    rw [List.getD_eq_getElem _ _ (by simp [preMat, hc]), vget_of_length (by simp [preMat])]
    simp only [preMat, List.getElem_map, List.getElem_range]
    rw [← ev_unit d j j.2, ← ev_Dl, ← ev_red_lin hP]
    rfl
  simp only [fnl, key]
  conv_rhs => rw [show x = ∑ j, x j • Pi.single j 1 from by
    funext i; simp [Finset.sum_apply, Pi.single_apply]]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

/-! ### extracting the checker's content -/

lemma levelsOk_get {st : List ℕ} {d : ℕ} :
    ∀ (levels : List (List Elem)), levelsOk st d levels = true →
      ∀ k, k + 1 < levels.length → checkStep st d (levels.getD k []) (levels.getD (k + 1) []) = true
  | [], _, k, hk => by simp at hk
  | [_], _, k, hk => by simp at hk
  | a :: b :: rest, h, k, hk => by
    simp only [levelsOk, Bool.and_eq_true] at h
    cases k with
    | zero => simpa using h.1
    | succ k =>
      have := levelsOk_get (b :: rest) h.2 k (by simp at hk ⊢; omega)
      simpa using this

lemma allPivAux_get {d : ℕ} : ∀ (levels : List (List Elem)) (k0 : ℕ), allPivAux d k0 levels = true →
    ∀ k, ∀ e ∈ levels.getD k [], Piv d e.1 e.2 ∧ e.1.length = k0 + k
  | [], _, _, k, e, he => by simp at he
  | l :: ls, k0, h, k, e, he => by
    simp only [allPivAux, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
    cases k with
    | zero =>
      simp at he
      have := h.1 e he
      exact ⟨pivoted_sound this.1, by simpa using this.2⟩
    | succ k =>
      have := allPivAux_get ls (k0 + 1) h.2 k e (by simpa using he)
      exact ⟨this.1, by rw [this.2]; omega⟩

lemma allVecs_length_mem : ∀ l : List ℕ, (∀ a ∈ l, a < 7) → l ∈ allVecs l.length
  | [], _ => by simp [allVecs]
  | a :: l, h => by
    simp only [allVecs, List.length_cons, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨l, allVecs_length_mem l (fun b hb => h b (by simp [hb])), a, h a (by simp), rfl⟩

lemma spanL_append_single (d : ℕ) (L : List (List ℕ)) (y : List ℕ) :
    spanL d (L ++ [y]) = spanL d L ⊔ Submodule.span F {ev d y} := by
  apply le_antisymm
  · rw [spanL, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    by_cases hj : (j : ℕ) < L.length
    · apply Submodule.mem_sup_left; apply Submodule.subset_span
      exact ⟨⟨j, hj⟩, by simp [List.getElem_append_left hj]⟩
    · apply Submodule.mem_sup_right; apply Submodule.subset_span
      have : (j : ℕ) = L.length := by
        have := j.2; simp only [List.length_append, List.length_singleton] at this; omega
      simp [this]
  · refine sup_le ?_ ?_
    · rw [spanL, Submodule.span_le]; rintro _ ⟨j, rfl⟩
      apply Submodule.subset_span
      exact ⟨⟨j, by simp⟩, by simp [List.getElem_append_left j.2]⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]; apply Submodule.subset_span
      exact ⟨⟨L.length, by simp⟩, by simp⟩

lemma spanL_nil (d : ℕ) : spanL d [] = ⊥ := by
  simp [spanL]

/-! ### the completeness theorem -/

theorem levels_complete {st : List ℕ} {d r : ℕ} {levels : List (List Elem)}
    (h : checkLevels st d r levels = true) :
    ∀ k ≤ r, ∀ U : Submodule F (Fin d → F), (∀ x ∈ U, jnil st d x ∈ U) →
      Module.finrank F U = k → ∃ e ∈ levels.getD k [], U = spanL d e.1 := by
  simp only [checkLevels, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h0, hlen⟩, hhead⟩, hpiv⟩, hok⟩, -⟩, -⟩ := h
  have hD := jnil_pow_d st d h0
  have PIV := allPivAux_get levels 0 hpiv
  intro k
  induction k with
  | zero =>
    intro _ U _ hU
    refine ⟨([], []), ?_, ?_⟩
    · cases levels with
      | nil => simp at hhead
      | cons a l => simp at hhead; simp [hhead]
    · rw [spanL_nil]; exact Submodule.finrank_eq_zero.1 hU
  | succ k ih =>
    intro hkr U hinv hU
    obtain ⟨U', hinv', hU', x, hxU, hDx, hxn, hUeq⟩ := hyperplane _ hD U hinv k hU
    obtain ⟨e, he, rfl⟩ := ih (by omega) U' hinv' hU'
    have hPe := (PIV k e he).1
    have hstep := levelsOk_get levels hok k (by omega)
    simp only [checkStep, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true] at hstep
    obtain ⟨⟨hker, hKr⟩, hcand⟩ := hstep e he
    set sd := stepGen st d e
    -- x lies in the kernel of preMat
    have hx0 : redLin d e.1 e.2 (jnil st d x) = 0 := redLin_eq_zero_of_mem hPe hDx
    have hxK := ker_sound hker x (by
      intro a ha
      obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem ha
      have hcd : c < d := by simpa [preMat] using hc
      rw [← List.getD_eq_getElem _ [] hc, fnl_preMat hPe c hcd, hx0]; rfl)
    -- xbar := reduction of x lies in span Q
    set xb := redLin d e.1 e.2 x
    have hxbQ : xb ∈ spanL d sd.Q := by
      rw [show xb = redLin d e.1 e.2 x from rfl, hxK, map_sum]
      refine Submodule.sum_mem _ fun s _ => ?_
      rw [map_smul]; refine Submodule.smul_mem _ _ ?_
      rw [← ev_red_lin hPe]
      exact inSpan_sound (hKr _ (List.mem_map.2 ⟨_, List.get_mem _ _, rfl⟩))
    have hxxb : x - xb ∈ spanL d e.1 := sub_redLin_mem d e.1 e.2 x
    have hxb0 : xb ≠ 0 := by intro h0'; rw [h0', sub_zero] at hxxb; exact hxn hxxb
    obtain ⟨b, hb⟩ := mem_spanL_iff.1 hxbQ
    set nb : List ℕ := List.ofFn fun i => (b i).val
    have hnb : nb ∈ allVecs sd.Q.length := by
      have := allVecs_length_mem nb (by simp [nb, List.mem_ofFn]; intro i; exact ZMod.val_lt _)
      simpa [nb] using this
    set y := lincomb nb sd.Q
    have hy : ev d y = xb := by
      rw [ev_lincomb, ← hb]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      rw [vget_of_length (by simp [nb])]; simp [nb]
    have hcy := hcand y (List.mem_map.2 ⟨nb, hnb, rfl⟩)
    rcases hcy with hz | hz
    · exact absurd ((isZero_iff d y).1 hz ▸ hy.symm) hxb0
    · -- the lookup succeeded
      have : ∃ e'' ∈ levels.getD (k + 1) [], ∀ row ∈ e.1 ++ [y], inSpan d e''.1 e''.2 row = true := by
        revert hz
        split
        · simp
        · rename_i i _
          split
          · simp
          · rename_i e'' he''
            intro hz
            simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true,
              Bool.and_eq_true, List.all_eq_true] at hz
            refine ⟨e'', List.mem_of_getElem? he'', fun row hrow => ?_⟩
            simp only [List.mem_append, List.mem_singleton] at hrow
            rcases hrow with h | rfl
            · exact hz.1 _ h
            · exact hz.2
      obtain ⟨e'', he'', hrows⟩ := this
      refine ⟨e'', he'', ?_⟩
      have hle : spanL d (e.1 ++ [y]) ≤ spanL d e''.1 := by
        rw [spanL, Submodule.span_le]; rintro _ ⟨j, rfl⟩
        exact inSpan_sound (hrows _ (List.get_mem _ _))
      have hspan : U = spanL d (e.1 ++ [y]) := by
        rw [hUeq, spanL_append_single, hy]
        apply le_antisymm
        · refine sup_le le_sup_left ?_
          rw [Submodule.span_le, Set.singleton_subset_iff]
          have : x = (x - xb) + xb := by abel
          rw [this]
          exact Submodule.add_mem _ (Submodule.mem_sup_left hxxb)
            (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
        · refine sup_le le_sup_left ?_
          rw [Submodule.span_le, Set.singleton_subset_iff]
          have : xb = x - (x - xb) := by abel
          rw [this]
          exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
            (Submodule.mem_sup_left hxxb)
      rw [← hspan] at hle
      have P'' := PIV (k + 1) e'' he''
      apply Submodule.eq_of_le_of_finrank_eq hle
      rw [hU, P''.1.finrank, P''.2]; omega

lemma mem_spanL_of_mem {d : ℕ} {L : List (List ℕ)} {row : List ℕ} (h : row ∈ L) :
    ev d row ∈ spanL d L := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩

lemma pairwiseDistinct_sound {d : ℕ} : ∀ (l : List Elem), (∀ e ∈ l, Piv d e.1 e.2) →
    pairwiseDistinct d l = true → l.Pairwise (fun a b => spanL d a.1 ≠ spanL d b.1)
  | [], _, _ => List.Pairwise.nil
  | x :: xs, hP, h => by
    simp only [pairwiseDistinct, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true] at h
    refine List.Pairwise.cons (fun y hy heq => ?_) (pairwiseDistinct_sound xs
      (fun e he => hP e (List.mem_cons_of_mem _ he)) h.2)
    have hyP := hP y (List.mem_cons_of_mem _ hy)
    have : x.1.all (inSpan d y.1 y.2) = true := by
      rw [List.all_eq_true]; intro row hrow
      rw [← mem_iff_inSpan hyP, ← heq]
      exact mem_spanL_of_mem hrow
    rw [h.1 y hy] at this; exact absurd this (by simp)

lemma spanL_invariant {st : List ℕ} {d : ℕ} {e : Elem}
    (h : ∀ row ∈ e.1, inSpan d e.1 e.2 (Dl st d row) = true) :
    ∀ x ∈ spanL d e.1, jnil st d x ∈ spanL d e.1 := by
  have : spanL d e.1 ≤ (spanL d e.1).comap (jnil st d) := by
    rw [spanL, Submodule.span_le]; rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, ← ev_Dl]
    exact inSpan_sound (h _ (List.get_mem _ _))
  exact fun x hx => this hx

/-- **Enumeration theorem.** If the checker accepts, the `r`-dimensional `D`-invariant subspaces
satisfying any predicate `Q` are counted by the corresponding entries of the top level. -/
theorem card_invariant {st : List ℕ} {d r : ℕ} {levels : List (List Elem)}
    (h : checkLevels st d r levels = true) (Q : Submodule F (Fin d → F) → Prop) [DecidablePred Q] :
    Nat.card {U : Submodule F (Fin d → F) //
        (∀ x ∈ U, jnil st d x ∈ U) ∧ Module.finrank F U = r ∧ Q U} =
      ((levels.getD r []).filter fun e => decide (Q (spanL d e.1))).length := by
  have hc := levels_complete h
  simp only [checkLevels, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hpiv⟩, -⟩, htop⟩, hdist⟩ := h
  have PIV := allPivAux_get levels 0 hpiv
  set top := levels.getD r []
  have hpw := pairwiseDistinct_sound top (fun e he => (PIV r e he).1) hdist
  set l' := (top.filter fun e => decide (Q (spanL d e.1))).map fun e => spanL d e.1
  have hnd : l'.Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact hpw.sublist List.filter_sublist
  have hset : {U : Submodule F (Fin d → F) |
      (∀ x ∈ U, jnil st d x ∈ U) ∧ Module.finrank F U = r ∧ Q U} = {U | U ∈ l'} := by
    ext U
    simp only [Set.mem_setOf_eq, l', List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨hinv, hr, hQ⟩
      obtain ⟨e, he, rfl⟩ := hc r le_rfl U hinv hr
      exact ⟨e, ⟨he, hQ⟩, rfl⟩
    · rintro ⟨e, ⟨he, hQ⟩, rfl⟩
      simp only [topInvariant, List.all_eq_true] at htop
      refine ⟨spanL_invariant (htop e he), ?_, hQ⟩
      rw [(PIV r e he).1.finrank, (PIV r e he).2]; simp
  rw [← Set.coe_setOf, hset, ← List.length_map (f := fun e => spanL d e.1)]
  rw [Nat.card_eq_fintype_card, ← List.toFinset_card_of_nodup hnd]
  exact Fintype.card_of_subtype l'.toFinset (by simp)

end K7
