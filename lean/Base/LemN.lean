import Base.Inv
import KChk.LemN
/-!
# Soundness of the Lemma N checker
-/
open KChk

namespace K7

lemma list_sum_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]; simp

lemma cast_sumRange (n : ℕ) (f : ℕ → ℕ) : ((sumRange n f : ℕ) : F) = ∑ i : Fin n, (f i : F) := by
  rw [sumRange, Nat.cast_list_sum, List.map_map, list_sum_range]; rfl

lemma list_sum_flatMap_range {M : Type*} [AddCommMonoid M] (d e : ℕ) (f : ℕ → ℕ → M) :
    ((List.range d).flatMap fun a => (List.range e).map fun b => f a b).sum =
      ∑ a : Fin d, ∑ b : Fin e, f a b := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.range_succ, List.flatMap_append, List.sum_append, ih, Fin.sum_univ_castSucc]
    simp [list_sum_range]

lemma aget_toArray (l : List ℕ) (i : ℕ) : aget l.toArray i = vget l i := by
  rw [aget, vget, Array.getD]
  split_ifs with h
  · simp at h; simp [List.getElem?_eq_getElem h]
  · simp at h; rw [List.getD_eq_default _ _ h]

/-! ### coefficients -/

lemma uidx_lt {d m i j w : ℕ} (hi : i < d) (hj : j < d) (hw : w < m) : uidx d m i j w < d * d * m := by
  unfold uidx
  have h1 : i * d + j < d * d := by nlinarith
  have h2 : (i * d + j) * m + w < (i * d + j + 1) * m := by nlinarith
  have h3 : (i * d + j + 1) * m ≤ d * d * m := Nat.mul_le_mul_right _ h1
  omega

/-- `β(e_i,e_j)_w` read off from a coefficient vector -/
def bcM (d m : ℕ) (c : Fin (d * d * m) → F) (i j : Fin d) (w : Fin m) : F :=
  if i < j then xe c (uidx d m i j w) else if j < i then -xe c (uidx d m j i w) else 0

lemma bcM_add (d m : ℕ) (c c' : Fin (d * d * m) → F) (i j : Fin d) (w : Fin m) :
    bcM d m (c + c') i j w = bcM d m c i j w + bcM d m c' i j w := by
  unfold bcM; split_ifs <;> simp [xe_add] <;> ring
lemma bcM_smul (d m : ℕ) (a : F) (c : Fin (d * d * m) → F) (i j : Fin d) (w : Fin m) :
    bcM d m (a • c) i j w = a * bcM d m c i j w := by
  unfold bcM; split_ifs <;> simp [xe_smul]

/-- the functional `c ↦ β_c(X,Y)_w` -/
def phiM (d m : ℕ) (X Y : Fin d → F) (w : Fin m) : (Fin (d * d * m) → F) →ₗ[F] F where
  toFun c := ∑ i, ∑ j, X i * Y j * bcM d m c i j w
  map_add' c c' := by simp [bcM_add, mul_add, Finset.sum_add_distrib]
  map_smul' a c := by
    simp only [bcM_smul, Finset.mul_sum, RingHom.id_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma bcA_cast {d m : ℕ} (c : List ℕ) (i j : Fin d) (w : Fin m) :
    (bcA d m c.toArray i j w : F) = bcM d m (ev (d * d * m) c) i j w := by
  unfold bcA bcM
  simp only [Fin.lt_def, aget_toArray]
  split_ifs
  · simp [xe, ev, uidx_lt i.2 j.2 w.2]
  · have h6 : (6 : F) = -1 := by decide
    simp [xe, ev, uidx_lt j.2 i.2 w.2, h6]
  · simp

lemma phiA_cast {d m : ℕ} (X Y c : List ℕ) (w : Fin m) :
    (phiA d m X.toArray Y.toArray w c.toArray : F) = phiM d m (ev d X) (ev d Y) w (ev _ c) := by
  unfold phiA
  rw [cast_sumRange]
  simp only [phiM, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : ∀ (xi : ℕ) (S : ℕ), (if xi == 0 then 0 else xi * S) = xi * S := by
    intro xi S; split_ifs with h <;> simp_all
  simp only [this, Nat.cast_mul, cast_sumRange, Finset.mul_sum, aget_toArray, ev]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [bcA_cast]; ring

/-! ### the coefficient vector of an abstract alternating map -/

variable {d m : ℕ}

lemma coef_bounds (u : Fin (d * d * m)) :
    (u : ℕ) / (d * m) < d ∧ (u : ℕ) / m % d < d ∧ (u : ℕ) % m < m := by
  have hdm : 0 < d * d * m := lt_of_le_of_lt (Nat.zero_le _) u.2
  have hd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hdm)
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hdm)
  refine ⟨?_, Nat.mod_lt _ hd, Nat.mod_lt _ hm⟩
  rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos hd hm)]
  exact lt_of_lt_of_eq u.2 (by ring)

/-- coefficients of `β`: `c[(i*d+j)*m+w] = β(e_i,e_j)_w` for `i<j`, else `0` -/
def coef (β : (Fin d → F) →ₗ[F] (Fin d → F) →ₗ[F] (Fin m → F)) : Fin (d * d * m) → F := fun u =>
  if (u : ℕ) / (d * m) < (u : ℕ) / m % d then
    β (Pi.single ⟨(u : ℕ) / (d * m), (coef_bounds u).1⟩ 1)
      (Pi.single ⟨(u : ℕ) / m % d, (coef_bounds u).2.1⟩ 1) ⟨(u : ℕ) % m, (coef_bounds u).2.2⟩
  else 0

lemma uidx_decode {i j w : ℕ} (hj : j < d) (hw : w < m) :
    uidx d m i j w / (d * m) = i ∧ uidx d m i j w / m % d = j ∧ uidx d m i j w % m = w := by
  have hm : 0 < m := by omega
  have hd : 0 < d := by omega
  have e1 : uidx d m i j w / m = i * d + j := by
    unfold uidx; rw [add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hw]; simp
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_comm d m, ← Nat.div_div_eq_div_mul, e1, add_comm, Nat.add_mul_div_right _ _ hd,
      Nat.div_eq_of_lt hj]; simp
  · rw [e1, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  · unfold uidx; rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hw]

lemma xe_coef (β : (Fin d → F) →ₗ[F] (Fin d → F) →ₗ[F] (Fin m → F)) (i j : Fin d) (w : Fin m) :
    xe (coef β) (uidx d m i j w) = if i < j then β (Pi.single i 1) (Pi.single j 1) w else 0 := by
  obtain ⟨h1, h2, h3⟩ := uidx_decode (i := i) j.2 w.2
  unfold xe coef
  rw [dif_pos (uidx_lt i.2 j.2 w.2)]
  simp only [h1, h2, h3, Fin.lt_def]
  try (split_ifs <;> rfl)

lemma alt_antisymm (β : (Fin d → F) →ₗ[F] (Fin d → F) →ₗ[F] (Fin m → F)) (hβ : ∀ x, β x x = 0)
    (x y : Fin d → F) : β y x = -β x y := by
  have := hβ (x + y)
  simp only [map_add, LinearMap.add_apply, hβ, zero_add, add_zero] at this
  exact eq_neg_of_add_eq_zero_left this

lemma bcM_coef (β : (Fin d → F) →ₗ[F] (Fin d → F) →ₗ[F] (Fin m → F)) (hβ : ∀ x, β x x = 0)
    (i j : Fin d) (w : Fin m) : bcM d m (coef β) i j w = β (Pi.single i 1) (Pi.single j 1) w := by
  unfold bcM
  split_ifs with h1 h2
  · rw [xe_coef, if_pos h1]
  · rw [xe_coef, if_pos h2, alt_antisymm β hβ]; simp
  · have : i = j := le_antisymm (not_lt.1 h2) (not_lt.1 h1)
    subst this; simp [hβ]

lemma bilin_expand (β : (Fin d → F) →ₗ[F] (Fin d → F) →ₗ[F] (Fin m → F)) (X Y : Fin d → F) :
    β X Y = ∑ i, ∑ j, (X i * Y j) • β (Pi.single i 1) (Pi.single j 1) := by
  have hX : X = ∑ i, X i • (Pi.single i 1 : Fin d → F) := by ext k; simp [Pi.single_apply]
  have hY : Y = ∑ i, Y i • (Pi.single i 1 : Fin d → F) := by ext k; simp [Pi.single_apply]
  conv_lhs => rw [hX, hY]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]

lemma phiM_coef (β : (Fin d → F) →ₗ[F] (Fin d → F) →ₗ[F] (Fin m → F)) (hβ : ∀ x, β x x = 0)
    (X Y : Fin d → F) (w : Fin m) : phiM d m X Y w (coef β) = β X Y w := by
  rw [bilin_expand β X Y]
  simp [phiM, bcM_coef β hβ, Finset.sum_apply]

/-! ### the linear system -/

/-- the unipotent Jordan operator `1 + D` -/
def junip (st : List ℕ) (d : ℕ) : Module.End F (Fin d → F) := 1 + jnil st d

lemma ev_hL (st : List ℕ) (d : ℕ) (v : List ℕ) : ev d (hL st d v) = junip st d (ev d v) := by
  rw [hL, ev_vadd, ev_Dl]; rfl

lemma fnl_eq (n : ℕ) (a : List ℕ) (x : Fin n → F) : fnl n a x = ∑ j, ev n a j * x j := rfl

lemma fnl_unit {n u : ℕ} (hu : u < n) (c : Fin n → F) : fnl n (unit n u) c = c ⟨u, hu⟩ := by
  rw [fnl_eq, ev_unit n u hu]; simp [Pi.single_apply]

lemma fnl_vsmul (n k : ℕ) (v : List ℕ) (c : Fin n → F) : fnl n (vsmul k v) c = k * fnl n v c := by
  rw [fnl_eq, fnl_eq, ev_vsmul, Finset.mul_sum]; simp [mul_assoc]

lemma fnl_vadd (n : ℕ) (u v : List ℕ) (c : Fin n → F) :
    fnl n (vadd u v) c = fnl n u c + fnl n v c := by
  rw [fnl_eq, fnl_eq, fnl_eq, ev_vadd, ← Finset.sum_add_distrib]; simp [add_mul]

lemma fnl_nil (n : ℕ) (c : Fin n → F) : fnl n [] c = 0 := by simp [fnl]

lemma fnl_sgnUnit {d m : ℕ} (a b : Fin d) (w : Fin m) (c : Fin (d * d * m) → F) :
    fnl (d * d * m) (sgnUnit (d * d * m) d m a b w) c = bcM d m c a b w := by
  unfold sgnUnit bcM
  simp only [Fin.lt_def]
  split_ifs
  · rw [fnl_unit (uidx_lt a.2 b.2 w.2)]; simp [xe, uidx_lt a.2 b.2 w.2]
  · rw [fnl_vsmul, fnl_unit (uidx_lt b.2 a.2 w.2), six_eq]; simp [xe, uidx_lt b.2 a.2 w.2]
  · exact fnl_nil _ _

lemma fnl_accTerms (n : ℕ) (terms : List (ℕ × List ℕ)) (c : Fin n → F) :
    fnl n (accTerms terms) c = (terms.map fun t => (t.1 : F) * fnl n t.2 c).sum := by
  induction terms with
  | nil => simp [accTerms, fnl_nil]
  | cons t ts ih =>
    simp only [accTerms, List.foldr_cons, List.map_cons, List.sum_cons] at ih ⊢
    split_ifs with h
    · rw [ih, (cast_eq_zero_iff _).2 (by simpa using h)]; simp
    · rw [fnl_vadd, fnl_vsmul, ih]

lemma fnl_eqnRow (stV : List ℕ) (stW : List ℕ) (i j : Fin d) (w : Fin m) (c : Fin (d * d * m) → F) :
    fnl (d * d * m) (eqnRow stV d stW m i j w) c =
      phiM d m (junip stV d (Pi.single i 1)) (junip stV d (Pi.single j 1)) w c -
        ∑ l : Fin m, junip stW m (Pi.single l 1) w * bcM d m c i j l := by
  unfold eqnRow
  rw [fnl_accTerms, List.map_append, List.sum_append, List.map_flatMap]
  simp only [List.map_map, Function.comp_def]
  rw [list_sum_flatMap_range, list_sum_range, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · simp only [phiM, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [fnl_sgnUnit, ← ev_unit d i i.2, ← ev_unit d j j.2, ← ev_hL, ← ev_hL]
    simp [ev]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [fnl_sgnUnit, ← ev_unit m l l.2, ← ev_hL]
    have h6 : (6 : F) = -1 := by decide
    simp [ev, h6]

lemma mem_triples {t : ℕ × ℕ × ℕ} : t ∈ triples d m → t.1 < d ∧ t.2.1 < d ∧ t.2.2 < m := by
  intro h
  simp only [triples, List.mem_flatMap, List.mem_map, List.mem_range] at h
  obtain ⟨i, hi, j, hj, w, hw, rfl⟩ := h
  exact ⟨hi, hj, hw⟩

/-- the coefficient vector of an alternating equivariant `β` solves the linear system -/
lemma coef_mem_ker (stV stW : List ℕ)
    (β : (Fin d → F) →ₗ[F] (Fin d → F) →ₗ[F] (Fin m → F)) (halt : ∀ x, β x x = 0)
    (heq : ∀ x y, β (junip stV d x) (junip stV d y) = junip stW m (β x y)) :
    ∀ a ∈ eqSystem stV d stW m, fnl (d * d * m) a (coef β) = 0 := by
  intro a ha
  simp only [eqSystem, List.mem_append, List.mem_map, List.mem_filter, Bool.not_eq_eq_eq_not,
    Bool.not_true, decide_eq_false_iff_not] at ha
  rcases ha with ⟨t, ⟨ht, hnt⟩, rfl⟩ | ⟨t, ht, rfl⟩
  · obtain ⟨hi, hj, hw⟩ := mem_triples ht
    rw [fnl_unit (uidx_lt hi hj hw)]
    have := xe_coef β ⟨t.1, hi⟩ ⟨t.2.1, hj⟩ ⟨t.2.2, hw⟩
    simp only [Fin.lt_def, hnt, if_false] at this
    simpa [xe, uidx_lt hi hj hw] using this
  · obtain ⟨hi, hj, hw⟩ := mem_triples ht
    have := fnl_eqnRow stV stW (d := d) (m := m) ⟨t.1, hi⟩ ⟨t.2.1, hj⟩ ⟨t.2.2, hw⟩ (coef β)
    simp only at this
    rw [this, phiM_coef β halt, heq]
    simp only [bcM_coef β halt, sub_eq_zero]
    conv_lhs => rw [show β (Pi.single ⟨t.1, hi⟩ 1) (Pi.single ⟨t.2.1, hj⟩ 1) =
      ∑ l, β (Pi.single ⟨t.1, hi⟩ 1) (Pi.single ⟨t.2.1, hj⟩ 1) l • (Pi.single l 1 : Fin m → F) by
        ext k; simp [Pi.single_apply]]
    simp [map_sum, Finset.sum_apply, mul_comm]

/-! ### isotropy functionals -/

lemma fnl_gRow {ne : ℕ} (K : List (List ℕ)) (hK : K.length = ne) (X Y : List ℕ) (w : Fin m)
    (t : Fin ne → F) :
    fnl ne (K.map fun k => phiA d m X.toArray Y.toArray w k.toArray % 7) t =
      phiM d m (ev d X) (ev d Y) w (∑ s : Fin K.length, t ⟨s, hK ▸ s.2⟩ • ev _ (K.get s)) := by
  subst hK
  rw [fnl_eq, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  congr 1
  simp only [ev]
  rw [vget_of_length (by simpa using s.2), List.getElem_map, cast_mod7, phiA_cast]
  rfl

/-- isotropy of a span is checked on generators -/
lemma iso_of_gen (β : (Fin d → F) →ₗ[F] (Fin d → F) →ₗ[F] (Fin m → F)) (L : List (List ℕ))
    (h : ∀ a b : Fin L.length, β (ev d (L.get a)) (ev d (L.get b)) = 0) :
    ∀ x ∈ spanL d L, ∀ y ∈ spanL d L, β x y = 0 := by
  have h1 : ∀ a : Fin L.length, ∀ y ∈ spanL d L, β (ev d (L.get a)) y = 0 := by
    intro a y hy
    have : spanL d L ≤ LinearMap.ker (β (ev d (L.get a))) := by
      rw [spanL, Submodule.span_le]; rintro _ ⟨b, rfl⟩; exact h a b
    exact this hy
  intro x hx y hy
  induction hx using Submodule.span_induction with
  | mem z hz => obtain ⟨a, rfl⟩ := hz; exact h1 a y hy
  | zero => simp
  | add u v _ _ hu hv => simp [hu, hv]
  | smul c u _ hu => simp [hu]

/-- for `c = coef β = Σ t_s K_s`: the isotropy rows vanish at `t` iff `span L` is isotropic -/
lemma gRows_iff {ne : ℕ} (K : List (List ℕ)) (hK : K.length = ne) (L : List (List ℕ))
    (β : (Fin d → F) →ₗ[F] (Fin d → F) →ₗ[F] (Fin m → F)) (halt : ∀ x, β x x = 0)
    (t : Fin ne → F) (ht : coef β = ∑ s : Fin K.length, t ⟨s, hK ▸ s.2⟩ • ev _ (K.get s)) :
    (∀ g ∈ gRows d m K L, fnl ne g t = 0) ↔ ∀ x ∈ spanL d L, ∀ y ∈ spanL d L, β x y = 0 := by
  have key : ∀ (a b : ℕ) (w : Fin m),
      fnl ne ((K.map List.toArray).map fun k =>
          phiA d m (L.getD a []).toArray (L.getD b []).toArray w k % 7) t
        = β (ev d (L.getD a [])) (ev d (L.getD b [])) w := by
    intro a b w; rw [List.map_map]
    exact (fnl_gRow K hK _ _ w t).trans (by rw [← ht, phiM_coef β halt])
  constructor
  · intro h
    apply iso_of_gen β L
    intro a b; funext w
    have := h _ (by
      simp only [gRows, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨a, a.2, b, b.2, w, w.2, rfl⟩)
    rw [key] at this
    simpa [List.getD_eq_getElem _ _ a.2, List.getD_eq_getElem _ _ b.2] using this
  · intro h g hg
    simp only [gRows, List.mem_flatMap, List.mem_map, List.mem_range] at hg
    obtain ⟨a, ha, b, hb, w, hw, rfl⟩ := hg
    have := key a b ⟨w, hw⟩
    simp only at this
    rw [this, List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb,
      h _ (mem_spanL_of_mem (List.getElem_mem ha)) _ (mem_spanL_of_mem (List.getElem_mem hb))]
    rfl

lemma fnl_zero_of_mem_span {ne : ℕ} (R : List (List ℕ)) (t : Fin ne → F)
    (hR : ∀ row ∈ R, fnl ne row t = 0) (v : List ℕ) (hv : ev ne v ∈ spanL ne R) : fnl ne v t = 0 := by
  let φ : (Fin ne → F) →ₗ[F] F :=
    { toFun := fun v => ∑ j, v j * t j
      map_add' := by intros; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.mul_sum, mul_assoc] }
  have : spanL ne R ≤ LinearMap.ker φ := by
    rw [spanL, Submodule.span_le]; rintro _ ⟨j, rfl⟩
    exact hR _ (List.get_mem _ _)
  exact this hv

lemma keyOk_iff {ne : ℕ} {g : List (List ℕ)} (h : keyOk ne g = true) (t : Fin ne → F) :
    (∀ row ∈ g, fnl ne row t = 0) ↔ (∀ row ∈ keyOf ne g, fnl ne row t = 0) := by
  rcases hE : elim ne g with ⟨ps, Y⟩
  simp only [keyOk, keyOf, hE, List.all_eq_true] at h ⊢
  constructor
  · intro hg row hrow
    simp only [mulRows, List.mem_map] at hrow
    obtain ⟨y, _, rfl⟩ := hrow
    rw [fnl_lincomb]
    exact Finset.sum_eq_zero fun j _ => by rw [hg _ (List.get_mem _ _)]; simp
  · intro hR row hrow
    exact fnl_zero_of_mem_span _ t hR row (inSpan_sound (h row hrow))

/-! ### counting modulo 7 -/

lemma count_mod7 {κ : Type*} [DecidableEq κ] (keys : List κ) (z : κ) (p : κ → Bool) (hz : p z = true)
    (h1 : keys.count z % 7 = 1) (h0 : ∀ k ∈ keys, k ≠ z → keys.count k % 7 = 0) :
    (keys.filter p).length % 7 = 1 := by
  rw [← List.countP_eq_length_filter, ← List.sum_map_count_dedup_filter_eq_countP]
  have hzmem : z ∈ keys := by
    by_contra hn; rw [List.count_eq_zero_of_not_mem hn] at h1; simp at h1
  have hnd : (keys.dedup.filter p).Nodup := (List.nodup_dedup keys).filter _
  have hzD : z ∈ keys.dedup.filter p := by simp [List.mem_filter, hzmem, hz]
  suffices hc : ((((keys.dedup.filter p).map fun x => keys.count x).sum : ℕ) : F) = 1 by
    have := (ZMod.natCast_eq_natCast_iff' _ 1 7).1 (by rw [hc]; simp)
    simpa using this
  rw [Nat.cast_list_sum, List.map_map, ← List.sum_toFinset _ hnd]
  rw [Finset.sum_eq_single z]
  · simp only [Function.comp_apply]; rw [← cast_mod7, h1]; simp
  · intro k hk hkz
    simp only [Function.comp_apply]
    rw [(cast_eq_zero_iff _).2 (h0 k (List.mem_dedup.1 (List.mem_filter.1
      (List.mem_toFinset.1 hk)).1) hkz)]
  · intro hn; exact absurd (List.mem_toFinset.2 hzD) hn

lemma count_mod7' {κ : Type*} (inst : BEq κ) [hl : @LawfulBEq κ inst] (keys : List κ) (z : κ)
    (p : κ → Bool) (hz : p z = true) (h1 : (keys.filter (· == z)).length % 7 = 1)
    (h0 : ∀ k ∈ keys, k ≠ z → (keys.filter (· == k)).length % 7 = 0) :
    (keys.filter p).length % 7 = 1 := by
  letI : DecidableEq κ := Classical.decEq κ
  have hc : ∀ k, (keys.filter (· == k)).length = @List.count κ instBEqOfDecidableEq k keys := by
    intro k; unfold List.count; rw [List.countP_eq_length_filter]
    congr 1; apply List.filter_congr; intro x _
    by_cases hxk : x = k <;> simp [hxk]
  rw [hc] at h1
  exact count_mod7 keys z p hz h1 fun k hk hkz => by rw [← hc]; exact h0 k hk hkz

/-! ### Lemma N from the checker -/

lemma junip_inv_iff (st : List ℕ) (d : ℕ) (U : Submodule F (Fin d → F)) :
    (∀ x ∈ U, junip st d x ∈ U) ↔ (∀ x ∈ U, jnil st d x ∈ U) := by
  constructor
  · intro h x hx
    have := U.sub_mem (h x hx) hx
    simpa [junip] using this
  · intro h x hx
    simpa [junip] using U.add_mem hx (h x hx)

/-- **Lemma N, conditional on the checker.** -/
theorem lemmaN_of_check {stV stW : List ℕ} {d m r : ℕ} {levels : List (List Elem)}
    (hlev : checkLevels stV d r levels = true)
    (hN : lemNCheck stV d stW m (levels.getD r []) = true)
    (β : (Fin d → F) →ₗ[F] (Fin d → F) →ₗ[F] (Fin m → F)) (halt : ∀ x, β x x = 0)
    (heq : ∀ x y, β (junip stV d x) (junip stV d y) = junip stW m (β x y)) :
    Nat.card {U : Submodule F (Fin d → F) // (∀ x ∈ U, junip stV d x ∈ U) ∧
      Module.finrank F U = r ∧ ∀ x ∈ U, ∀ y ∈ U, β x y = 0} % 7 = 1 := by
  classical
  have hcard : Nat.card {U : Submodule F (Fin d → F) // (∀ x ∈ U, junip stV d x ∈ U) ∧
      Module.finrank F U = r ∧ ∀ x ∈ U, ∀ y ∈ U, β x y = 0} =
      Nat.card {U : Submodule F (Fin d → F) // (∀ x ∈ U, jnil stV d x ∈ U) ∧
      Module.finrank F U = r ∧ ∀ x ∈ U, ∀ y ∈ U, β x y = 0} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun U => by rw [junip_inv_iff])
  rw [hcard, card_invariant hlev (fun U => ∀ x ∈ U, ∀ y ∈ U, β x y = 0)]
  simp only [lemNCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true] at hN
  obtain ⟨⟨⟨hker, hkey⟩, hc1⟩, hc0⟩ := hN
  unfold cnt at hc1 hc0
  generalize kernelGen (d * d * m) (eqSystem stV d stW m) = kc at hker hkey hc1 hc0
  generalize levels.getD r [] = top at hkey hc1 hc0 ⊢
  generalize hne : kc.K.length = ne at hkey hc1 hc0
  let t : Fin ne → F := fun s => xe (coef β) (kc.fs.getD s 0)
  have ht : coef β = ∑ s : Fin kc.K.length, t ⟨s, hne ▸ s.2⟩ • ev _ (kc.K.get s) :=
    ker_sound hker _ (coef_mem_ker stV stW β halt heq)
  let p : List (List ℕ) → Bool := fun k => decide (∀ row ∈ k, fnl ne row t = 0)
  have hiso : ∀ e ∈ top, (∀ x ∈ spanL d e.1, ∀ y ∈ spanL d e.1, β x y = 0) ↔
      p (keyOf ne (gRows d m kc.K e.1)) = true := by
    intro e he
    rw [← gRows_iff kc.K hne e.1 β halt t ht, keyOk_iff (hkey _ (List.mem_map_of_mem he))]
    simp [p]
  have hfilt : (top.filter fun e => decide (∀ x ∈ spanL d e.1, ∀ y ∈ spanL d e.1, β x y = 0)) =
      top.filter fun e => p (keyOf ne (gRows d m kc.K e.1)) :=
    List.filter_congr fun e he => by rw [Bool.eq_iff_iff, decide_eq_true_iff, hiso e he]
  rw [hfilt]
  have hp0 : p [] = true := decide_eq_true (fun row h => absurd h List.not_mem_nil)
  have := count_mod7' _ _ [] p hp0
    hc1 (fun k hk hkz => by
      rcases hc0 k hk with h | h
      · exact absurd h hkz
      · exact h)
  rw [List.map_map, List.filter_map, List.length_map] at this
  exact this

end K7
