import Base.Planes
import Base.JordanStd
/-!
# Lemma `orbitplanes` (formal part used in the paper)

A plane `S₀ ⊆ F^4` is *good* for a unipotent `u` if the planes `u^i S₀` (`i < 7`) are pairwise
distinct and their pairwise intersections span `F^4`.
* `orbit_unipotent`: a unipotent `u` with a good plane is conjugate to `J₄`.
* `orbit_cover`: every good plane for `J₄` is `g R` for one of the computed representatives `R`
  and `g` in the centraliser of `J₄` (the paper's "3 orbits"; `planeReps ()` has 3 entries — the
  checker computes them; only the covering statement is used downstream).
-/
open KChk Module

namespace K7

def GoodPlane {V : Type*} [AddCommGroup V] [Module F V] (u : Module.End F V)
    (S₀ : Submodule F V) : Prop :=
  finrank F S₀ = 2 ∧ (∀ i j : ℕ, i < 7 → j < 7 → i ≠ j → S₀.map (u ^ i) ≠ S₀.map (u ^ j)) ∧
  (⨆ (i : Fin 7) (j : Fin 7) (_ : i ≠ j), S₀.map (u ^ (i : ℕ)) ⊓ S₀.map (u ^ (j : ℕ))) = ⊤

/-- the linear functional with coefficient list `a` -/
def fnlL (n : ℕ) (a : List ℕ) : (Fin n → F) →ₗ[F] F where
  toFun := fnl n a
  map_add' := fnl_add n a
  map_smul' := fnl_smul n a

lemma spanL_orb (st b0 b1 : List ℕ) (i : ℕ) :
    spanL 4 (orbPlane st b0 b1 i) = (spanL 4 [b0, b1]).map (junip st 4 ^ i) := by
  rw [orbPlane, spanL_pair, spanL_pair, Submodule.map_span, Set.image_pair, ev_iter, ev_iter]

lemma junip_isUnit (st : List ℕ) (h0 : 0 ∈ st) : IsUnit (junip st 4) := by
  have hn : IsNilpotent (jnil st 4) := ⟨4, jnil_pow_d st 4 h0⟩
  have := hn.isUnit_add_one
  rwa [add_comm] at this

lemma finrank_map_inj {V : Type*} [AddCommGroup V] [Module F V] (f : Module.End F V)
    (hf : Function.Injective f) (P : Submodule F V) : finrank F (P.map f) = finrank F P :=
  (Submodule.equivMapOfInjective f hf P).finrank_eq.symm

lemma pow_injective_of_isUnit {V : Type*} [AddCommGroup V] [Module F V] {f : Module.End F V}
    (hf : IsUnit f) (i : ℕ) : Function.Injective (f ^ i) :=
  ((Module.End.isUnit_iff _).1 (hf.pow i)).1

lemma spanL_le_of_inSpan {d : ℕ} {L ps : List ℕ} {M : List (List ℕ)} {L' : List (List ℕ)}
    (h : L'.all (inSpan d M ps) = true) : spanL d L' ≤ spanL d M := by
  rw [spanL, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  exact inSpan_sound (List.all_eq_true.1 h _ (List.get_mem _ _))

lemma spanL_mulRows_le (d : ℕ) (Y A : List (List ℕ)) : spanL d (mulRows Y A) ≤ spanL d A := by
  rw [spanL, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  have hm := List.get_mem (mulRows Y A) j
  simp only [mulRows, List.mem_map] at hm
  obtain ⟨y, _, hy⟩ := hm
  show ev d ((mulRows Y A).get j) ∈ spanL d A
  rw [show (mulRows Y A).get j = lincomb y A from hy.symm]; exact lincomb_mem d y A

lemma fnl_zero_of_dot {n : ℕ} {g : List ℕ} {L : List (List ℕ)}
    (h : ∀ v ∈ L, dot n g v % 7 = 0) : ∀ x ∈ spanL n L, fnl n g x = 0 := by
  intro x hx
  have : spanL n L ≤ LinearMap.ker (fnlL n g) := by
    rw [spanL, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    show fnl n g _ = 0
    rw [← dot_cast, ← cast_mod7, h _ (List.get_mem _ _)]; rfl
  exact this hx

lemma ext_units {L1 L2 : Module.End F (Fin 4 → F)}
    (h : ∀ j : Fin 4, L1 (ev 4 (unit 4 j)) = L2 (ev 4 (unit 4 j))) : L1 = L2 := by
  apply (Pi.basisFun F (Fin 4)).ext
  intro j
  have := h j
  rw [ev_unit 4 j j.2] at this
  simpa [Pi.basisFun_apply] using this

/-- soundness of one plane certificate -/
theorem plane_cert_sound {st : List ℕ} (h0 : 0 ∈ st) {isJ4 : Bool} {reps : List Rep}
    {b0 b1 : List ℕ} {p0 p1 : ℕ} {c : PlaneCert}
    (hc : planeCertOk st isJ4 reps b0 b1 p0 p1 c = true) (hpv : pivoted 4 [b0, b1] [p0, p1] = true) :
    ¬ GoodPlane (junip st 4) (spanL 4 [b0, b1]) ∨
    (isJ4 = true ∧ ∃ k < reps.length, ∃ g g' : Module.End F (Fin 4 → F),
      g ∘ₗ junip (starts [4]) 4 = junip (starts [4]) 4 ∘ₗ g ∧ g' ∘ₗ g = 1 ∧ g ∘ₗ g' = 1 ∧
      spanL 4 [b0, b1] = (spanL 4 (reps.getD k ([], [])).1).map g) := by
  have hinj := pow_injective_of_isUnit (junip_isUnit st h0)
  cases c with
  | eq i j Y ps =>
    left
    simp only [planeCertOk, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hij, hj7⟩, hL, hin⟩ := hc
    intro hg
    apply hg.2.1 i j (hij.trans hj7) hj7 hij.ne
    rw [← spanL_orb, ← spanL_orb]
    have hle : spanL 4 (orbPlane st b0 b1 j) ≤ spanL 4 (orbPlane st b0 b1 i) :=
      (spanL_le_of_inSpan (L := []) hin).trans (spanL_mulRows_le 4 Y _)
    symm
    apply Submodule.eq_of_le_of_finrank_eq hle
    rw [spanL_orb, spanL_orb, finrank_map_inj _ (hinj i), finrank_map_inj _ (hinj j)]
  | perp f gh =>
    left
    simp only [planeCertOk, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.all_eq_true,
      decide_eq_true_eq] at hc
    obtain ⟨⟨hf0, hlen⟩, hall⟩ := hc
    intro hg
    have hf0' : ev 4 f ≠ 0 := by
      intro h; rw [← isZero_iff] at h; rw [h] at hf0; simp at hf0
    have hpair : ∀ i j, i < j → j < 7 →
        spanL 4 (orbPlane st b0 b1 i) ⊓ spanL 4 (orbPlane st b0 b1 j) ≤ LinearMap.ker (fnlL 4 f) := by
      intro i j hij hj
      have hmem : (i, j) ∈ pairs7 := by
        simp only [pairs7, pairsLt, List.mem_flatMap, List.mem_filterMap, List.mem_range,
          Option.ite_none_right_eq_some, Option.some.injEq]
        exact ⟨i, by omega, j, hj, hij, rfl⟩
      obtain ⟨t, ht, hteq⟩ := List.getElem_of_mem hmem
      have htz : t < (pairs7.zip gh).length := by simp [hlen, ht]; exact ht
      have hz := hall _ (List.getElem_mem htz)
      rw [List.getElem_zip] at hz
      simp only [hteq] at hz
      obtain ⟨⟨hg1, hh1⟩, heq⟩ := hz
      rintro x ⟨hxi, hxj⟩
      show fnl 4 f x = 0
      have hfe := eqv_sound heq
      rw [fnl_eq, ← hfe, ← fnl_eq, fnl_vadd', fnl_zero_of_dot hg1 x hxi,
        fnl_zero_of_dot hh1 x hxj, add_zero]
    have hsup : (⨆ (i : Fin 7) (j : Fin 7) (_ : i ≠ j),
        (spanL 4 [b0, b1]).map (junip st 4 ^ (i : ℕ)) ⊓ (spanL 4 [b0, b1]).map (junip st 4 ^ (j : ℕ)))
        ≤ LinearMap.ker (fnlL 4 f) := by
      refine iSup_le fun i => iSup_le fun j => iSup_le fun hne => ?_
      rw [← spanL_orb, ← spanL_orb]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
      · exact hpair i j h j.2
      · rw [inf_comm]; exact hpair j i h i.2
    rw [hg.2.2] at hsup
    apply hf0'
    funext a
    have := hsup (Submodule.mem_top (x := Pi.single a 1))
    rw [LinearMap.mem_ker] at this
    change fnl 4 f _ = 0 at this
    rw [fnl_eq] at this
    simpa [Pi.single_apply] using this
  | cover k g g' =>
    right
    simp only [planeCertOk, Bool.and_eq_true] at hc
    obtain ⟨hJ, hcov⟩ := hc
    refine ⟨hJ, ?_⟩
    simp only [coverOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
      List.mem_range] at hcov
    obtain ⟨hk, ⟨⟨hin, hR2⟩, hRp⟩, hunits⟩ := hcov
    refine ⟨k, hk, evH 4 4 g, evH 4 4 g', ?_, ?_, ?_, ?_⟩
    · apply ext_units; intro j
      have := (hunits j j.2).1.1
      have := eqv_sound this
      rw [ev_mvL, ev_hL, ev_hL, ev_mvL] at this
      simpa using this
    · apply ext_units; intro j
      have := eqv_sound (hunits j j.2).1.2
      rw [ev_mvL, ev_mvL] at this
      simpa using this
    · apply ext_units; intro j
      have := eqv_sound (hunits j j.2).2
      rw [ev_mvL, ev_mvL] at this
      simpa using this
    · have hG'G : evH 4 4 g' ∘ₗ evH 4 4 g = 1 := by
        apply ext_units; intro j
        have := eqv_sound (hunits j j.2).1.2
        rw [ev_mvL, ev_mvL] at this
        simpa using this
      have hGinj : Function.Injective (evH 4 4 g) := by
        intro x y hxy
        have := congrArg (evH 4 4 g') hxy
        rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, hG'G] at this
        simpa using this
      have hle : (spanL 4 (reps.getD k ([], [])).1).map (evH 4 4 g) ≤ spanL 4 [b0, b1] := by
        rw [spanL, Submodule.map_span, Submodule.span_le]
        rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
        have := inSpan_sound (hin _ (List.get_mem (reps.getD k ([], [])).1 j))
        rwa [ev_mvL] at this
      symm
      apply Submodule.eq_of_le_of_finrank_eq hle
      rw [finrank_map_inj _ hGinj, (pivoted_sound hRp).finrank, (pivoted_sound hpv).finrank, hR2]
      rfl
  | none => simp [planeCertOk] at hc

lemma parts4_complete (lam : List ℕ) (hp : IsPart lam) (hs : lam.sum = 4) : lam ∈ parts4 := by
  obtain ⟨hpw, hpos⟩ := hp
  rcases lam with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, t⟩⟩⟩⟩⟩
  · simp at hs
  · simp at hs; simp [parts4, hs]
  · simp at hs hpw hpos; simp [parts4]; omega
  · simp at hs hpw hpos; simp [parts4]; omega
  · simp at hs hpw hpos; simp [parts4]; omega
  · simp at hs hpos; omega

lemma zero_mem_starts {lam : List ℕ} (h : lam ≠ []) : 0 ∈ starts lam := by
  cases lam with
  | nil => exact absurd rfl h
  | cons a l => simp [starts, startsAux]

/-- soundness of `orbitCheck` -/
theorem orbit_sound (h : orbitCheck () = true) :
    (∀ lam ∈ parts4, lam ≠ [4] → ∀ P : Submodule F (Fin 4 → F), ¬ GoodPlane (junip (starts lam) 4) P) ∧
    (∀ P : Submodule F (Fin 4 → F), GoodPlane (junip (starts [4]) 4) P →
      ∃ k < (planeReps ()).length, ∃ g g' : Module.End F (Fin 4 → F),
        g ∘ₗ junip (starts [4]) 4 = junip (starts [4]) 4 ∘ₗ g ∧ g' ∘ₗ g = 1 ∧ g ∘ₗ g' = 1 ∧
        P = (spanL 4 ((planeReps ()).getD k ([], [])).1).map g) := by
  simp only [orbitCheck, List.all_eq_true] at h
  have key : ∀ lam ∈ parts4, ∀ P : Submodule F (Fin 4 → F), GoodPlane (junip (starts lam) 4) P →
      (lam == [4]) = true ∧ ∃ k < (planeReps ()).length, ∃ g g' : Module.End F (Fin 4 → F),
        g ∘ₗ junip (starts [4]) 4 = junip (starts [4]) 4 ∘ₗ g ∧ g' ∘ₗ g = 1 ∧ g ∘ₗ g' = 1 ∧
        P = (spanL 4 ((planeReps ()).getD k ([], [])).1).map g := by
    intro lam hlam P hP
    obtain ⟨b0, hb0, b1, hb1, ⟨pp, hpp, hcond⟩, hspan⟩ := plane_normal P hP.1
    have hne : lam ≠ [] := by intro h; subst h; simp [parts4] at hlam
    obtain ⟨pp', hpp'⟩ : ∃ pp', pivPair b0 b1 = some pp' := by
      rcases hfind : pivPair b0 b1 with _ | pp'
      · exfalso
        rw [pivPair, List.find?_eq_none] at hfind
        exact hfind pp hpp hcond
      · exact ⟨pp', rfl⟩
    have hx := h lam hlam b0 hb0 b1 hb1
    rw [hpp'] at hx
    simp only [Bool.and_eq_true] at hx
    obtain ⟨hpv, hc⟩ := hx
    rcases plane_cert_sound (zero_mem_starts hne) hc hpv with hbad | hgood
    · exact absurd (hspan ▸ hP) hbad
    · obtain ⟨hJ, k, hk, g, g', h1, h2, h3, h4⟩ := hgood
      exact ⟨hJ, k, hk, g, g', h1, h2, h3, hspan ▸ h4⟩
  refine ⟨fun lam hlam hne P hP => ?_, fun P hP => (key [4] (by simp [parts4]) P hP).2⟩
  have := (key lam hlam P hP).1
  simp only [beq_iff_eq] at this
  exact hne this

/-- transport of good planes along a conjugation -/
lemma good_map {V V' : Type*} [AddCommGroup V] [Module F V] [AddCommGroup V'] [Module F V']
    (u : Module.End F V) (u' : Module.End F V') (e : V ≃ₗ[F] V') (he : ∀ v, e (u v) = u' (e v))
    (S₀ : Submodule F V) (h : GoodPlane u S₀) : GoodPlane u' (S₀.map (e : V →ₗ[F] V')) := by
  have hpow : ∀ i v, e ((u ^ i) v) = (u' ^ i) (e v) := by
    intro i; induction i with
    | zero => simp
    | succ i ih => intro v; rw [pow_succ', Module.End.mul_apply, he, ih, pow_succ',
        Module.End.mul_apply]
  have hmap : ∀ i : ℕ, (S₀.map (e : V →ₗ[F] V')).map (u' ^ i) = (S₀.map (u ^ i)).map (e : V →ₗ[F] V') := by
    intro i
    rw [← Submodule.map_comp, ← Submodule.map_comp]
    congr 1
    exact LinearMap.ext fun v => (hpow i v).symm
  have hinj : Function.Injective (Submodule.map (e : V →ₗ[F] V')) :=
    Submodule.map_injective_of_injective e.injective
  refine ⟨?_, ?_, ?_⟩
  · rw [LinearEquiv.finrank_map_eq]; exact h.1
  · intro i j hi hj hij heq
    rw [hmap, hmap] at heq
    exact h.2.1 i j hi hj hij (hinj heq)
  · simp only [hmap, ← Submodule.map_inf _ e.injective, ← Submodule.map_iSup, h.2.2,
      Submodule.map_top, LinearEquiv.range]

/-- **Lemma `orbitplanes`** (formal part): a unipotent operator on a 4-dimensional space with a good
plane is conjugate to `J₄`. -/
theorem orbit_unipotent_of (ho : orbitCheck () = true) {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (hV : finrank F V = 4) (u : Module.End F V) (hu : IsNilpotent (u - 1))
    (S₀ : Submodule F V) (hS : GoodPlane u S₀) :
    ∃ e : V ≃ₗ[F] (Fin 4 → F), ∀ v, e (u v) = junip (starts [4]) 4 (e v) := by
  obtain ⟨lam, hp, hs, e, he⟩ := exists_jordan_unip u hu
  have hl := parts4_complete lam hp (hs.trans hV)
  have hg := good_map u (jordanUnip lam) e he S₀ hS
  have hno := (orbit_sound ho).1
  simp only [parts4, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl
  · exact ⟨e, he⟩
  · exact absurd hg (hno [3, 1] (by simp [parts4]) (by simp) _)
  · exact absurd hg (hno [2, 2] (by simp [parts4]) (by simp) _)
  · exact absurd hg (hno [2, 1, 1] (by simp [parts4]) (by simp) _)
  · exact absurd hg (hno [1, 1, 1, 1] (by simp [parts4]) (by simp) _)

end K7
