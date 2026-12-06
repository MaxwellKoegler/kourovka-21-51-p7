import Mathlib
import KChk.Core
/-!
# Soundness of the F_7 linear-algebra checker `KChk.Core`

Semantics: a list `v : List ℕ` denotes the vector `ev d v : Fin d → ZMod 7`, `i ↦ (v.getD i 0 : ZMod 7)`.
-/
open KChk

namespace K7

abbrev F := ZMod 7

instance fact7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩

def ev (d : ℕ) (v : List ℕ) : Fin d → F := fun i => (vget v i : F)

/-- span of the rows of `L` -/
def spanL (d : ℕ) (L : List (List ℕ)) : Submodule F (Fin d → F) :=
  Submodule.span F (Set.range fun j : Fin L.length => ev d (L.get j))

/-- linear functional with coefficient list `a` -/
def fnl (n : ℕ) (a : List ℕ) (x : Fin n → F) : F := ∑ j : Fin n, (vget a j : F) * x j

lemma cast_mod7 (a : ℕ) : ((a % 7 : ℕ) : F) = a := ZMod.natCast_mod a 7

lemma cast_eq_zero_iff (a : ℕ) : (a : F) = 0 ↔ a % 7 = 0 := by
  rw [ZMod.natCast_eq_zero_iff]; exact Nat.dvd_iff_mod_eq_zero

lemma cast_eq_one_of (a : ℕ) (h : a % 7 = 1) : (a : F) = 1 := by
  rw [← cast_mod7, h]; simp

@[simp] lemma vget_nil (i : ℕ) : vget [] i = 0 := by simp [vget]
@[simp] lemma vget_cons_zero (a : ℕ) (v : List ℕ) : vget (a :: v) 0 = a := by simp [vget]
@[simp] lemma vget_cons_succ (a : ℕ) (v : List ℕ) (i : ℕ) : vget (a :: v) (i + 1) = vget v i := by
  simp [vget]

lemma vget_vadd (u v : List ℕ) (i : ℕ) : (vget (vadd u v) i : F) = vget u i + vget v i := by
  induction u generalizing v i with
  | nil => simp [vadd]
  | cons a u ih =>
    cases v with
    | nil => simp [vadd]
    | cons b v =>
      cases i with
      | zero => simp [vadd]
      | succ i => simp [vadd, ih]

lemma vget_vsmul (c : ℕ) (v : List ℕ) (i : ℕ) : (vget (vsmul c v) i : F) = c * vget v i := by
  induction v generalizing i with
  | nil => simp [vsmul]
  | cons a v ih =>
    cases i with
    | zero => simp [vsmul]
    | succ i => simpa [vsmul] using ih i

lemma vget_lincomb (cs : List ℕ) (vs : List (List ℕ)) (i : ℕ) :
    (vget (lincomb cs vs) i : F) = ∑ j : Fin vs.length, (vget cs j : F) * vget (vs.get j) i := by
  induction vs generalizing cs with
  | nil => cases cs <;> simp [lincomb]
  | cons v vs ih =>
    cases cs with
    | nil => simp [lincomb]
    | cons c cs =>
      simp only [lincomb, List.length_cons, Fin.sum_univ_succ]
      split_ifs with h
      · have h0 : (c : F) = 0 := by
          rw [← ZMod.natCast_mod, Nat.eq_of_beq_eq_true h]; rfl
        rw [ih]; simp [h0]
      · simp only [vget_vadd, vget_vsmul, ih]; push_cast; simp

lemma ev_vadd (d : ℕ) (u v : List ℕ) : ev d (vadd u v) = ev d u + ev d v := by
  funext i; simp [ev, vget_vadd]

lemma ev_vsmul (d : ℕ) (c : ℕ) (v : List ℕ) : ev d (vsmul c v) = (c : F) • ev d v := by
  funext i; simp [ev, vget_vsmul]

lemma ev_lincomb (d : ℕ) (cs : List ℕ) (vs : List (List ℕ)) :
    ev d (lincomb cs vs) = ∑ j : Fin vs.length, (vget cs j : F) • ev d (vs.get j) := by
  funext i; simp [ev, vget_lincomb, Finset.sum_apply]

lemma lincomb_mem (d : ℕ) (cs : List ℕ) (L : List (List ℕ)) : ev d (lincomb cs L) ∈ spanL d L := by
  rw [ev_lincomb]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

lemma six_eq : ((6 : ℕ) : F) = -1 := by decide

lemma ev_red (d : ℕ) (L : List (List ℕ)) (ps y : List ℕ) :
    ev d (red L ps y) = ev d y - ev d (lincomb (ps.map (vget y)) L) := by
  rw [red, ev_vadd, ev_vsmul, six_eq, neg_one_smul, sub_eq_add_neg]

lemma isZero_iff (d : ℕ) (v : List ℕ) : isZero d v = true ↔ ev d v = 0 := by
  simp only [isZero, List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · intro h; funext i; simp [ev, cast_eq_zero_iff, h i i.2]
  · intro h i hi
    have := congrFun h ⟨i, hi⟩
    simpa [ev, cast_eq_zero_iff] using this

lemma inSpan_sound {d : ℕ} {L : List (List ℕ)} {ps y : List ℕ} (h : inSpan d L ps y = true) :
    ev d y ∈ spanL d L := by
  rw [inSpan, isZero_iff, ev_red, sub_eq_zero] at h
  rw [h]; exact lincomb_mem d _ L

/-- the semantic content of `pivoted` -/
structure Piv (d : ℕ) (L : List (List ℕ)) (ps : List ℕ) : Prop where
  len : L.length = ps.length
  lt : ∀ j (hj : j < ps.length), ps[j] < d
  delta : ∀ i j (hi : i < L.length) (hj : j < ps.length), (vget L[i] ps[j] : F) = if i = j then 1 else 0

lemma pivoted_sound {d : ℕ} {L : List (List ℕ)} {ps : List ℕ} (h : pivoted d L ps = true) :
    Piv d L ps := by
  simp only [pivoted, arr_getD_map_toArray, arr_getD_toArray, vgetA_toArray, Bool.and_eq_true,
    beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨hl, hlt⟩, hd⟩ := h
  refine ⟨hl, fun j hj => hlt _ (List.getElem_mem hj), fun i j hi hj => ?_⟩
  have := hd i hi j hj
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at this
  split_ifs at this ⊢ with hij
  · exact cast_eq_one_of _ this
  · exact (cast_eq_zero_iff _).2 this


lemma mem_spanL_iff {d : ℕ} {L : List (List ℕ)} {x : Fin d → F} :
    x ∈ spanL d L ↔ ∃ c : Fin L.length → F, ∑ j, c j • ev d (L.get j) = x :=
  Submodule.mem_span_range_iff_exists_fun F

/-- pivot evaluation: for `x = Σ c_j L_j`, `x(ps_k) = c_k`. -/
lemma Piv.eval {d : ℕ} {L : List (List ℕ)} {ps : List ℕ} (hP : Piv d L ps) (c : Fin L.length → F)
    (k : ℕ) (hk : k < L.length) :
    (∑ j, c j • ev d (L.get j)) ⟨ps[k]'(hP.len ▸ hk), hP.lt k _⟩ = c ⟨k, hk⟩ := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ev, List.get_eq_getElem]
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · rw [hP.delta k k hk]; simp
  · intro j _ hj
    rw [hP.delta j k j.2, if_neg]; · simp
    intro h; exact hj (Fin.ext h)
  · simp

/-- converse of `inSpan_sound` for pivoted lists -/
lemma red_eq_zero_of_mem {d : ℕ} {L : List (List ℕ)} {ps : List ℕ} (hP : Piv d L ps) {y : List ℕ}
    (hy : ev d y ∈ spanL d L) : ev d (red L ps y) = 0 := by
  obtain ⟨c, hc⟩ := mem_spanL_iff.1 hy
  rw [ev_red, sub_eq_zero, ev_lincomb, ← hc]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have hj : (j : ℕ) < ps.length := hP.len ▸ j.2
  have h1 : vget (ps.map (vget y)) j = vget y ps[j] := by
    unfold vget; rw [List.getD_eq_getElem _ _ (by simpa using hj)]; simp [vget]
  rw [h1]
  have := hP.eval c j j.2
  rw [hc] at this
  simpa [ev] using this.symm

lemma mem_iff_inSpan {d : ℕ} {L : List (List ℕ)} {ps : List ℕ} (hP : Piv d L ps) (y : List ℕ) :
    ev d y ∈ spanL d L ↔ inSpan d L ps y = true :=
  ⟨fun h => by rw [inSpan, isZero_iff]; exact red_eq_zero_of_mem hP h, inSpan_sound⟩

lemma Piv.linearIndependent {d : ℕ} {L : List (List ℕ)} {ps : List ℕ} (hP : Piv d L ps) :
    LinearIndependent F (fun j : Fin L.length => ev d (L.get j)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have := hP.eval c k k.2
  rw [hc] at this
  simpa using this.symm

lemma Piv.finrank {d : ℕ} {L : List (List ℕ)} {ps : List ℕ} (hP : Piv d L ps) :
    Module.finrank F (spanL d L) = L.length := by
  rw [spanL, finrank_span_eq_card hP.linearIndependent]; simp

lemma finrank_spanL_le (d : ℕ) (L : List (List ℕ)) : Module.finrank F (spanL d L) ≤ L.length := by
  have := finrank_range_le_card (R := F) (fun j : Fin L.length => ev d (L.get j))
  exact this.trans (by simp)

/-! ### functionals -/

lemma fnl_add (n : ℕ) (a : List ℕ) (x y : Fin n → F) : fnl n a (x + y) = fnl n a x + fnl n a y := by
  simp [fnl, mul_add, Finset.sum_add_distrib]

lemma fnl_smul (n : ℕ) (a : List ℕ) (c : F) (x : Fin n → F) : fnl n a (c • x) = c * fnl n a x := by
  simp [fnl, Finset.mul_sum, mul_left_comm]

lemma fnl_sub (n : ℕ) (a : List ℕ) (x y : Fin n → F) : fnl n a (x - y) = fnl n a x - fnl n a y := by
  simp [fnl, mul_sub, Finset.sum_sub_distrib]

lemma fnl_sum (n : ℕ) (a : List ℕ) {ι : Type*} (s : Finset ι) (f : ι → Fin n → F) :
    fnl n a (∑ i ∈ s, f i) = ∑ i ∈ s, fnl n a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fnl]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, fnl_add, ih]

lemma fnl_lincomb (n : ℕ) (cs : List ℕ) (vs : List (List ℕ)) (x : Fin n → F) :
    fnl n (lincomb cs vs) x = ∑ j : Fin vs.length, (vget cs j : F) * fnl n (vs.get j) x := by
  simp only [fnl, vget_lincomb, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

lemma cast_sum_range (n : ℕ) (f : ℕ → ℕ) :
    ((((List.range n).map f).sum : ℕ) : F) = ∑ i : Fin n, (f i : F) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Nat.cast_add, ih, Fin.sum_univ_castSucc]
    simp

lemma dot_cast (n : ℕ) (a x : List ℕ) : (dot n a x : F) = fnl n a (ev n x) := by
  simp only [dot, vgetA_toArray, fnl, ev]; rw [cast_sum_range]; push_cast; rfl

/-! ### Kernel certificates -/

/-- extension of a vector by zero -/
def xe {n : ℕ} (x : Fin n → F) (c : ℕ) : F := if h : c < n then x ⟨c, h⟩ else 0

theorem ker_sound {n : ℕ} {A : List (List ℕ)} {kc : KerCert} (h : kerCheck n A kc = true)
    (x : Fin n → F) (hx : ∀ a ∈ A, fnl n a x = 0) :
    x = ∑ s : Fin kc.K.length, xe x (kc.fs.getD s 0) • ev n (kc.K.get s) := by
  simp only [kerCheck, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.mem_range,
    Bool.or_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨⟨hR, hK⟩, hKA⟩, hcov⟩ := h
  have PR := pivoted_sound hR
  have PK := pivoted_sound hK
  set z := x - ∑ s : Fin kc.K.length, xe x (kc.fs.getD s 0) • ev n (kc.K.get s) with hz
  rw [← sub_eq_zero, ← hz]
  -- (1) z is in the kernel
  have h1 : ∀ a ∈ A, fnl n a z = 0 := by
    intro a ha
    rw [hz, fnl_sub, fnl_sum, hx a ha]
    simp only [fnl_smul, ← dot_cast]
    rw [Finset.sum_eq_zero]; · simp
    intro s _
    rw [(cast_eq_zero_iff _).2 (hKA _ (by simp) a ha)]; simp
  -- (2) z vanishes on free coordinates
  have h2 : ∀ t (ht : t < kc.fs.length), z ⟨kc.fs[t], PK.lt t ht⟩ = 0 := by
    intro t ht
    have htK : t < kc.K.length := PK.len ▸ ht
    have := PK.eval (fun s => xe x (kc.fs.getD s 0)) t htK
    rw [hz, Pi.sub_apply, this]
    simp [xe, List.getElem?_eq_getElem ht, PK.lt t ht]
  -- (3) z vanishes on pivot coordinates
  have h3 : ∀ i (hi : i < kc.ps.length), z ⟨kc.ps[i], PR.lt i hi⟩ = 0 := by
    intro i hi
    have hiR : i < (mulRows kc.Y A).length := PR.len ▸ hi
    have hRi : fnl n (mulRows kc.Y A)[i] z = 0 := by
      simp only [mulRows.eq_1, List.getElem_map, fnl_lincomb]
      exact Finset.sum_eq_zero fun j _ => by rw [h1 _ (by simp)]; simp
    rw [← hRi, fnl]
    symm
    rw [Finset.sum_eq_single ⟨kc.ps[i], PR.lt i hi⟩]
    · have := PR.delta i i hiR hi; simp at this; simp [this]
    · intro c _ hc
      rcases hcov c c.2 with hp | hf
      · obtain ⟨j, hj, hjc⟩ := List.getElem_of_mem hp
        have := PR.delta i j hiR hj
        rw [hjc] at this
        rw [this, if_neg]; · simp
        rintro rfl; exact hc (Fin.ext hjc.symm)
      · obtain ⟨t, ht, htc⟩ := List.getElem_of_mem hf
        have := h2 t ht
        have hc' : c = ⟨kc.fs[t], PK.lt t ht⟩ := Fin.ext htc.symm
        rw [hc', this]; simp
    · simp
  funext c
  rcases hcov c c.2 with hp | hf
  · obtain ⟨j, hj, hjc⟩ := List.getElem_of_mem hp
    have := h3 j hj; rw [show c = ⟨kc.ps[j], PR.lt j hj⟩ from Fin.ext hjc.symm, this]; rfl
  · obtain ⟨t, ht, htc⟩ := List.getElem_of_mem hf
    have := h2 t ht; rw [show c = ⟨kc.fs[t], PK.lt t ht⟩ from Fin.ext htc.symm, this]; rfl

lemma ker_mem_span {n : ℕ} {A : List (List ℕ)} {kc : KerCert} (h : kerCheck n A kc = true)
    (x : Fin n → F) (hx : ∀ a ∈ A, fnl n a x = 0) : x ∈ spanL n kc.K := by
  rw [ker_sound h x hx]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

end K7
