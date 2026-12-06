import Base.Inv
import Base.Interp.Step2
import KChk.Jac
/-!
# Soundness of the Jacobi-system checker (`KChk.jacCheck`)

If `jacCheck` accepts, then every alternating bilinear map `α : 𝒱 × 𝒱 → S` on the span `𝒱` of
the generators, satisfying the Jacobi identity and vanishing on each isotropic group, takes
values in the span of the certified list `W` (`W = []`: `α = 0`; `|W| = 1`: image on a line).
-/
open KChk Module

namespace K7

/-- flat list ↦ `c × s` matrix, linearly -/
lemma idx_lt {c s : ℕ} (a : Fin c) (b : Fin s) : (a : ℕ) * s + b < c * s :=
  calc (a : ℕ) * s + b < a * s + s := Nat.add_lt_add_left b.2 _
    _ = (a + 1) * s := by ring
    _ ≤ c * s := Nat.mul_le_mul_right _ a.2

def reshape (c s : ℕ) : (Fin (c * s) → F) →ₗ[F] Matrix (Fin c) (Fin s) F where
  toFun v := Matrix.of fun a b => v ⟨a * s + b, idx_lt a b⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def E (c s : ℕ) : (Fin (c * s) → F) →ₗ[F] ((Fin s → F) →ₗ[F] (Fin c → F)) :=
  (Matrix.toLin' : Matrix (Fin c) (Fin s) F ≃ₗ[F] _).toLinearMap ∘ₗ reshape c s

/-- the linear map `S → C` of a flat `c × s` list -/
noncomputable def evH (c s : ℕ) (M : List ℕ) : (Fin s → F) →ₗ[F] (Fin c → F) := E c s (ev (c * s) M)

lemma evH_apply (c s : ℕ) (M : List ℕ) (v : Fin s → F) (a : Fin c) :
    evH c s M v a = ∑ b : Fin s, (mget s M a b : F) * v b := by
  simp only [evH, E, LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.toLin'_apply,
    Matrix.mulVec, dotProduct]
  rfl

lemma eqv_sound {d : ℕ} {u v : List ℕ} (h : eqv d u v = true) : ev d u = ev d v := by
  simp only [eqv, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  funext i
  simp only [ev]
  rw [← cast_mod7 (vget u i), ← cast_mod7 (vget v i), h i i.2]

lemma fnl_vadd' (n : ℕ) (u v : List ℕ) (x : Fin n → F) :
    fnl n (vadd u v) x = fnl n u x + fnl n v x := by
  simp only [fnl_eq, ev_vadd, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma fnl_vsmul' (n c : ℕ) (v : List ℕ) (x : Fin n → F) :
    fnl n (vsmul c v) x = c * fnl n v x := by
  simp only [fnl_eq, ev_vsmul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

lemma tri_mono {q q' : ℕ} (h : q < q') : tri q + q ≤ tri q' := by
  induction q' with
  | zero => omega
  | succ q' ih =>
    simp only [tri]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h' | rfl
    · have := ih h'; omega
    · omega

lemma pidx_lt {k s p q t : ℕ} (hpq : p < q) (hq : q < k) (ht : t < s) :
    pidx k s p q t < nUnk k s := by
  unfold pidx nUnk
  have h1 : tri q + p + 1 ≤ tri k := by have := tri_mono hq; omega
  calc (tri q + p) * s + t < (tri q + p) * s + s := by omega
    _ = (tri q + p + 1) * s := by ring
    _ ≤ tri k * s := Nat.mul_le_mul_right _ h1

lemma pidx_inj {k s p q t p' q' t' : ℕ} (hpq : p < q) (hpq' : p' < q') (ht : t < s) (ht' : t' < s)
    (h : pidx k s p q t = pidx k s p' q' t') : p = p' ∧ q = q' ∧ t = t' := by
  unfold pidx at h
  have hs : 0 < s := by omega
  have k1 : ∀ m u, u < s → (m * s + u) / s = m := fun m u hu => by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt hu, zero_add]
  have k2 : ∀ m u, u < s → (m * s + u) % s = u := fun m u hu => by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu]
  have hm : tri q + p = tri q' + p' := by
    have := congrArg (· / s) h
    simpa only [k1 _ _ ht, k1 _ _ ht'] using this
  have htt : t = t' := by
    have := congrArg (· % s) h
    simpa only [k2 _ _ ht, k2 _ _ ht'] using this
  have hqq : q = q' := by
    rcases lt_trichotomy q q' with h1 | h1 | h1
    · have := tri_mono h1; omega
    · exact h1
    · have := tri_mono h1; omega
  subst hqq
  exact ⟨by omega, rfl, htt⟩

lemma xe_neg {n : ℕ} (v : Fin n → F) (t : ℕ) : xe (-v) t = - xe v t := by
  unfold xe; split_ifs <;> simp

lemma xe_zero' {n : ℕ} (t : ℕ) : xe (0 : Fin n → F) t = 0 := by
  unfold xe; split_ifs <;> simp

lemma cast_seven_sub (c : ℕ) : ((7 - c % 7 : ℕ) : F) = - (c : F) := by
  rw [Nat.cast_sub (Nat.mod_lt c (by norm_num)).le, cast_mod7, ZMod.natCast_self, zero_sub]

lemma sum_range_fin {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]
    simp

lemma sum_flatMap_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → List M) :
    ((List.range n).flatMap f).sum = ∑ i : Fin n, (f i).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.sum_append, ih, Fin.sum_univ_castSucc]
    simp

lemma vget_map_range (s : ℕ) (f : ℕ → ℕ) {t : ℕ} (ht : t < s) :
    vget ((List.range s).map f) t = f t := by
  simp [vget, List.getD_eq_getElem?_getD, ht]

section
variable {s c : ℕ} (𝒱 : Submodule F ((Fin s → F) →ₗ[F] (Fin c → F)))

theorem jac_sound {gens : List (List ℕ)} {groups : List (List ℕ)} {cert : JacCert}
    (h : jacCheck s c gens groups cert = true)
    (hmem : ∀ a, evH c s (gens.getD a []) ∈ 𝒱)
    (hspan : 𝒱 ≤ Submodule.span F (Set.range fun a : Fin gens.length => evH c s (gens.getD a [])))
    (α : 𝒱 →ₗ[F] 𝒱 →ₗ[F] (Fin s → F)) (halt : ∀ x, α x x = 0)
    (hjac : ∀ x y z : 𝒱, (x : (Fin s → F) →ₗ[F] (Fin c → F)) (α y z) +
      (y : (Fin s → F) →ₗ[F] (Fin c → F)) (α z x) + (z : (Fin s → F) →ₗ[F] (Fin c → F)) (α x y) = 0)
    (hiso : ∀ g ∈ groups, ∀ a ∈ g, ∀ b ∈ g, α ⟨_, hmem a⟩ ⟨_, hmem b⟩ = 0) :
    ∀ x y, α x y ∈ spanL s cert.W := by
  classical
  simp only [jacCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨hbidx, hgrp⟩, hcoef⟩, hker⟩, hW⟩, hblk⟩ := h
  set B := cert.bidx.map fun i => gens.getD i [] with hBdef
  set k := B.length with hk
  let gv : ℕ → 𝒱 := fun a => ⟨evH c s (gens.getD a []), hmem a⟩
  let bv : ℕ → 𝒱 := fun p => gv (cert.bidx.getD p 0)
  have hBget : ∀ j : Fin k, B.get j = gens.getD (cert.bidx.getD j 0) [] := by
    intro j
    have hj : (j : ℕ) < cert.bidx.length := by simpa [k, B] using j.2
    simp only [B, List.get_eq_getElem, List.getElem_map]
    rw [List.getD_eq_getElem cert.bidx 0 hj, List.getD_eq_getElem gens [] (hbidx _ (List.getElem_mem hj))]
  have hBgetD : ∀ p, p < k → B.getD p [] = gens.getD (cert.bidx.getD p 0) [] := by
    intro p hp
    rw [List.getD_eq_getElem _ _ hp]; exact hBget ⟨p, hp⟩
  -- every generator is a combination of the basis
  have hcomb : ∀ a, a < gens.length →
      gv a = ∑ p : Fin k, (vget (cert.coef.getD a []) p : F) • bv p := by
    intro a ha
    apply Subtype.ext
    have h1 := eqv_sound (hcoef a ha)
    rw [ev_lincomb] at h1
    simp only [gv, bv, evH, Submodule.coe_sum, Submodule.coe_smul]
    rw [← h1, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, hBget j]
  set n := nUnk k s
  let A : ℕ → ℕ → (Fin s → F) := fun p q => α (bv p) (bv q)
  let x : Fin n → F := fun j => ∑ p' : Fin k, ∑ q' : Fin k, ∑ t' : Fin s,
    if (p' : ℕ) < q' ∧ pidx k s p' q' t' = j then A p' q' t' else 0
  have hx : ∀ p q t (hq : q < k) (ht : t < s) (hpq : p < q),
      x ⟨pidx k s p q t, pidx_lt hpq hq ht⟩ = xe (A p q) t := by
    intro p q t hq ht hpq
    have hp : p < k := hpq.trans hq
    simp only [x]
    rw [Finset.sum_eq_single ⟨p, hp⟩, Finset.sum_eq_single ⟨q, hq⟩, Finset.sum_eq_single ⟨t, ht⟩]
    · simp [hpq, xe, ht]
    · intro t' _ ht'; rw [if_neg]; rintro ⟨_, h⟩
      exact ht' (Fin.ext (pidx_inj hpq hpq t'.2 ht h).2.2)
    · simp
    · intro q' _ hq'; refine Finset.sum_eq_zero fun t' _ => ?_; rw [if_neg]; rintro ⟨h1, h⟩
      exact hq' (Fin.ext (pidx_inj h1 hpq t'.2 ht h).2.1)
    · simp
    · intro p' _ hp'; refine Finset.sum_eq_zero fun q' _ => Finset.sum_eq_zero fun t' _ => ?_
      rw [if_neg]; rintro ⟨h1, h⟩
      exact hp' (Fin.ext (pidx_inj h1 hpq t'.2 ht h).1)
    · simp
  have hterm : ∀ cc p q t, p < k → q < k → t < s →
      fnl n (term k s cc p q t) x = (cc : F) * xe (A p q) t := by
    intro cc p q t hp hq ht
    unfold term
    rcases lt_trichotomy p q with hpq | rfl | hpq
    · rw [if_pos hpq, fnl_vsmul', fnl_unit (pidx_lt hpq hq ht), hx p q t hq ht hpq]
    · rw [if_neg (lt_irrefl _), if_neg (lt_irrefl _), fnl_nil]
      simp [A, halt, xe_zero']
    · rw [if_neg (not_lt.2 hpq.le), if_pos hpq, fnl_vsmul', fnl_unit (pidx_lt hpq hp ht),
        hx q p t hp ht hpq, cast_seven_sub]
      have : A q p = - A p q := alt_antisymm' α halt (bv q) (bv p)
      rw [this, xe_neg]; ring
  have hrow : ∀ L : List (ℕ × ℕ × ℕ × ℕ), (∀ e ∈ L, e.2.1 < k ∧ e.2.2.1 < k ∧ e.2.2.2 < s) →
      fnl n (rowOf k s L) x = (L.map fun e => (e.1 : F) * xe (A e.2.1 e.2.2.1) e.2.2.2).sum := by
    intro L hL
    induction L with
    | nil => simp [rowOf, fnl_nil]
    | cons e L ih =>
      obtain ⟨cc, p, q, t⟩ := e
      obtain ⟨hp, hq, ht⟩ := hL _ List.mem_cons_self
      rw [rowOf, fnl_vadd', hterm cc p q t hp hq ht, ih fun e he => hL e (List.mem_cons_of_mem _ he)]
      simp
  -- all rows vanish at `x`
  have hrows : ∀ a ∈ jacSystem s c B cert.coef groups, fnl n a x = 0 := by
    intro row hrowm
    simp only [jacSystem, List.mem_append, List.mem_flatMap] at hrowm
    rcases hrowm with ⟨yz, hyz, hr⟩ | ⟨pqr, hpqr, hr⟩
    · -- isotropy
      simp only [grpPairs, List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some,
        Option.some.injEq] at hyz
      obtain ⟨g, hg, a, ha, b', hb, -, rfl⟩ := hyz
      simp only [isoRows, List.mem_map, List.mem_range] at hr
      obtain ⟨t, ht, rfl⟩ := hr
      rw [hrow]
      swap
      · intro e he
        simp only [List.mem_flatMap, List.mem_map, List.mem_range] at he
        obtain ⟨p, hp, q, hq, rfl⟩ := he
        exact ⟨hp, hq, ht⟩
      rw [List.map_flatMap, sum_flatMap_range]
      simp only [List.map_map, Function.comp_def, sum_range_fin]
      have hga := hcomb a (hgrp g hg a ha)
      have hgb := hcomb b' (hgrp g hg b' hb)
      have h0 := hiso g hg a ha b' hb
      have h0' : α (gv a) (gv b') = 0 := h0
      rw [hga, hgb] at h0'
      have := congrArg (fun v => xe v t) h0'
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply] at this
      rw [← xe_zero' (n := s) t, ← this]
      simp only [Nat.cast_mul, cast_mod7]
      symm
      rw [show ∀ v : Fin k → (Fin s → F), xe (∑ i, v i) t = ∑ i, xe (v i) t from fun v => by
        unfold xe; split_ifs <;> simp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [xe_smul, show ∀ v : Fin k → (Fin s → F), xe (∑ i, v i) t = ∑ i, xe (v i) t from fun v => by
        unfold xe; split_ifs <;> simp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [xe_smul]; simp only [A]; ring
    · -- Jacobi
      obtain ⟨p, q, r⟩ := pqr
      simp only [triples3, List.mem_flatMap, List.mem_filterMap, List.mem_range,
        Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq] at hpqr
      obtain ⟨p', hp', q', hq', r', hr', ⟨hpq, hqr⟩, hh⟩ := hpqr
      simp only [Prod.mk.injEq] at hh
      obtain ⟨rfl, rfl, rfl⟩ := hh
      simp only [jacRowsT, List.mem_map, List.mem_range] at hr
      obtain ⟨a0, ha0, rfl⟩ := hr
      rw [hrow]
      swap
      · intro e he
        simp only [List.mem_append, List.mem_map, List.mem_range] at he
        rcases he with (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
        · exact ⟨hq', hr', ht⟩
        · exact ⟨hr', hp', ht⟩
        · exact ⟨hp', hq', ht⟩
      have hJ := congrFun (hjac (bv p') (bv q') (bv r')) ⟨a0, ha0⟩
      simp only [Pi.add_apply, Pi.zero_apply] at hJ
      rw [← hJ]
      simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def, sum_range_fin]
      simp only [bv, gv, evH_apply]
      rw [hBgetD _ hp', hBgetD _ hq', hBgetD _ hr']
      have hxe : ∀ (v : Fin s → F) (t : Fin s), xe v t = v t := fun v t => by
        simp [xe, t.2]
      simp only [hxe]
      rfl
  -- `x` lies in the certified kernel span
  have hxK := ker_mem_span hker x hrows
  obtain ⟨cf, hcf⟩ := mem_spanL_iff.1 hxK
  have hbas : ∀ p q, p < q → q < k → A p q ∈ spanL s cert.W := by
    intro p q hpq hq
    have hp : p < k := hpq.trans hq
    have hA : A p q = ∑ j, cf j • ev s (block k s p q (cert.kc.K.get j)) := by
      funext t
      have h1 := congrFun hcf ⟨pidx k s p q t, pidx_lt hpq hq t.2⟩
      rw [hx p q t hq t.2 hpq] at h1
      have hxe : xe (A p q) t = A p q t := by simp [xe, t.2]
      rw [← hxe, ← h1]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      simp only [ev, block, vget_map_range _ _ t.2]
    rw [hA]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (inSpan_sound (ps := cert.wps) ?_)
    refine hblk _ (List.get_mem _ _) (p, q) ?_
    simp only [pairsLt, List.mem_flatMap, List.mem_filterMap, List.mem_range,
      Option.ite_none_right_eq_some, Option.some.injEq]
    exact ⟨p, hp, q, hq, hpq, rfl⟩
  have hallb : ∀ p q : Fin k, α (bv p) (bv q) ∈ spanL s cert.W := by
    intro p q
    rcases lt_trichotomy (p : ℕ) q with hpq | hpq | hpq
    · exact hbas p q hpq q.2
    · rw [show p = q from Fin.ext hpq, halt]; exact zero_mem _
    · rw [alt_antisymm' α halt (bv p) (bv q)]; exact neg_mem (hbas q p hpq p.2)
  have hspanTop : Submodule.span F (Set.range fun p : Fin k => bv p) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 (hspan y.2)
    have hy : y = ∑ a : Fin gens.length, d a • gv a := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul, gv]
      exact hd.symm
    rw [hy]
    refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ?_
    rw [hcomb a a.2]
    exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  exact Interp.bilin_mem_of_span α (spanL s cert.W) (fun p : Fin k => bv p) hspanTop hallb


/-- `jac_sound` twisted by an endomorphism `θ` of `S`: the generators of `𝒱` are
`evH g ∘ θ`, and the conclusion is about `θ ∘ α`. -/
theorem jac_sound_tw (θ : Module.End F (Fin s → F)) {gens : List (List ℕ)} {groups : List (List ℕ)} {cert : JacCert}
    (h : jacCheck s c gens groups cert = true)
    (hmem : ∀ a, evH c s (gens.getD a []) ∘ₗ θ ∈ 𝒱)
    (hspan : 𝒱 ≤ Submodule.span F (Set.range fun a : Fin gens.length => evH c s (gens.getD a []) ∘ₗ θ))
    (α : 𝒱 →ₗ[F] 𝒱 →ₗ[F] (Fin s → F)) (halt : ∀ x, α x x = 0)
    (hjac : ∀ x y z : 𝒱, (x : (Fin s → F) →ₗ[F] (Fin c → F)) (α y z) +
      (y : (Fin s → F) →ₗ[F] (Fin c → F)) (α z x) + (z : (Fin s → F) →ₗ[F] (Fin c → F)) (α x y) = 0)
    (hiso : ∀ g ∈ groups, ∀ a ∈ g, ∀ b ∈ g, α ⟨_, hmem a⟩ ⟨_, hmem b⟩ = 0) :
    ∀ x y, θ (α x y) ∈ spanL s cert.W := by
  classical
  simp only [jacCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨hbidx, hgrp⟩, hcoef⟩, hker⟩, hW⟩, hblk⟩ := h
  set B := cert.bidx.map fun i => gens.getD i [] with hBdef
  set k := B.length with hk
  let gv : ℕ → 𝒱 := fun a => ⟨evH c s (gens.getD a []) ∘ₗ θ, hmem a⟩
  let bv : ℕ → 𝒱 := fun p => gv (cert.bidx.getD p 0)
  have hBget : ∀ j : Fin k, B.get j = gens.getD (cert.bidx.getD j 0) [] := by
    intro j
    have hj : (j : ℕ) < cert.bidx.length := by simpa [k, B] using j.2
    simp only [B, List.get_eq_getElem, List.getElem_map]
    rw [List.getD_eq_getElem cert.bidx 0 hj, List.getD_eq_getElem gens [] (hbidx _ (List.getElem_mem hj))]
  have hBgetD : ∀ p, p < k → B.getD p [] = gens.getD (cert.bidx.getD p 0) [] := by
    intro p hp
    rw [List.getD_eq_getElem _ _ hp]; exact hBget ⟨p, hp⟩
  -- every generator is a combination of the basis
  have hcomb : ∀ a, a < gens.length →
      gv a = ∑ p : Fin k, (vget (cert.coef.getD a []) p : F) • bv p := by
    intro a ha
    apply Subtype.ext
    have h1 := eqv_sound (hcoef a ha)
    rw [ev_lincomb] at h1
    simp only [gv, bv, evH, Submodule.coe_sum, Submodule.coe_smul]
    rw [← h1, map_sum]
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.comp_apply, hBget j]
  set n := nUnk k s
  let A : ℕ → ℕ → (Fin s → F) := fun p q => θ (α (bv p) (bv q))
  let x : Fin n → F := fun j => ∑ p' : Fin k, ∑ q' : Fin k, ∑ t' : Fin s,
    if (p' : ℕ) < q' ∧ pidx k s p' q' t' = j then A p' q' t' else 0
  have hx : ∀ p q t (hq : q < k) (ht : t < s) (hpq : p < q),
      x ⟨pidx k s p q t, pidx_lt hpq hq ht⟩ = xe (A p q) t := by
    intro p q t hq ht hpq
    have hp : p < k := hpq.trans hq
    simp only [x]
    rw [Finset.sum_eq_single ⟨p, hp⟩, Finset.sum_eq_single ⟨q, hq⟩, Finset.sum_eq_single ⟨t, ht⟩]
    · simp [hpq, xe, ht]
    · intro t' _ ht'; rw [if_neg]; rintro ⟨_, h⟩
      exact ht' (Fin.ext (pidx_inj hpq hpq t'.2 ht h).2.2)
    · simp
    · intro q' _ hq'; refine Finset.sum_eq_zero fun t' _ => ?_; rw [if_neg]; rintro ⟨h1, h⟩
      exact hq' (Fin.ext (pidx_inj h1 hpq t'.2 ht h).2.1)
    · simp
    · intro p' _ hp'; refine Finset.sum_eq_zero fun q' _ => Finset.sum_eq_zero fun t' _ => ?_
      rw [if_neg]; rintro ⟨h1, h⟩
      exact hp' (Fin.ext (pidx_inj h1 hpq t'.2 ht h).1)
    · simp
  have hterm : ∀ cc p q t, p < k → q < k → t < s →
      fnl n (term k s cc p q t) x = (cc : F) * xe (A p q) t := by
    intro cc p q t hp hq ht
    unfold term
    rcases lt_trichotomy p q with hpq | rfl | hpq
    · rw [if_pos hpq, fnl_vsmul', fnl_unit (pidx_lt hpq hq ht), hx p q t hq ht hpq]
    · rw [if_neg (lt_irrefl _), if_neg (lt_irrefl _), fnl_nil]
      simp [A, halt, xe_zero']
    · rw [if_neg (not_lt.2 hpq.le), if_pos hpq, fnl_vsmul', fnl_unit (pidx_lt hpq hp ht),
        hx q p t hp ht hpq, cast_seven_sub]
      have : A q p = - A p q := by
        simp only [A]; rw [alt_antisymm' α halt (bv q) (bv p), map_neg]
      rw [this, xe_neg]; ring
  have hrow : ∀ L : List (ℕ × ℕ × ℕ × ℕ), (∀ e ∈ L, e.2.1 < k ∧ e.2.2.1 < k ∧ e.2.2.2 < s) →
      fnl n (rowOf k s L) x = (L.map fun e => (e.1 : F) * xe (A e.2.1 e.2.2.1) e.2.2.2).sum := by
    intro L hL
    induction L with
    | nil => simp [rowOf, fnl_nil]
    | cons e L ih =>
      obtain ⟨cc, p, q, t⟩ := e
      obtain ⟨hp, hq, ht⟩ := hL _ List.mem_cons_self
      rw [rowOf, fnl_vadd', hterm cc p q t hp hq ht, ih fun e he => hL e (List.mem_cons_of_mem _ he)]
      simp
  -- all rows vanish at `x`
  have hrows : ∀ a ∈ jacSystem s c B cert.coef groups, fnl n a x = 0 := by
    intro row hrowm
    simp only [jacSystem, List.mem_append, List.mem_flatMap] at hrowm
    rcases hrowm with ⟨yz, hyz, hr⟩ | ⟨pqr, hpqr, hr⟩
    · -- isotropy
      simp only [grpPairs, List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some,
        Option.some.injEq] at hyz
      obtain ⟨g, hg, a, ha, b', hb, -, rfl⟩ := hyz
      simp only [isoRows, List.mem_map, List.mem_range] at hr
      obtain ⟨t, ht, rfl⟩ := hr
      rw [hrow]
      swap
      · intro e he
        simp only [List.mem_flatMap, List.mem_map, List.mem_range] at he
        obtain ⟨p, hp, q, hq, rfl⟩ := he
        exact ⟨hp, hq, ht⟩
      rw [List.map_flatMap, sum_flatMap_range]
      simp only [List.map_map, Function.comp_def, sum_range_fin]
      have hga := hcomb a (hgrp g hg a ha)
      have hgb := hcomb b' (hgrp g hg b' hb)
      have h0 := hiso g hg a ha b' hb
      have h0' : α (gv a) (gv b') = 0 := h0
      rw [hga, hgb] at h0'
      have := congrArg (fun v => xe (θ v) t) h0'
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, map_zero] at this
      rw [← xe_zero' (n := s) t, ← this]
      simp only [Nat.cast_mul, cast_mod7]
      symm
      rw [show ∀ v : Fin k → (Fin s → F), xe (∑ i, v i) t = ∑ i, xe (v i) t from fun v => by
        unfold xe; split_ifs <;> simp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [xe_smul, show ∀ v : Fin k → (Fin s → F), xe (∑ i, v i) t = ∑ i, xe (v i) t from fun v => by
        unfold xe; split_ifs <;> simp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [xe_smul]; simp only [A]; ring
    · -- Jacobi
      obtain ⟨p, q, r⟩ := pqr
      simp only [triples3, List.mem_flatMap, List.mem_filterMap, List.mem_range,
        Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq] at hpqr
      obtain ⟨p', hp', q', hq', r', hr', ⟨hpq, hqr⟩, hh⟩ := hpqr
      simp only [Prod.mk.injEq] at hh
      obtain ⟨rfl, rfl, rfl⟩ := hh
      simp only [jacRowsT, List.mem_map, List.mem_range] at hr
      obtain ⟨a0, ha0, rfl⟩ := hr
      rw [hrow]
      swap
      · intro e he
        simp only [List.mem_append, List.mem_map, List.mem_range] at he
        rcases he with (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
        · exact ⟨hq', hr', ht⟩
        · exact ⟨hr', hp', ht⟩
        · exact ⟨hp', hq', ht⟩
      have hJ := congrFun (hjac (bv p') (bv q') (bv r')) ⟨a0, ha0⟩
      simp only [Pi.add_apply, Pi.zero_apply] at hJ
      rw [← hJ]
      simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def, sum_range_fin]
      simp only [bv, gv, LinearMap.comp_apply, evH_apply]
      rw [hBgetD _ hp', hBgetD _ hq', hBgetD _ hr']
      have hxe : ∀ (v : Fin s → F) (t : Fin s), xe v t = v t := fun v t => by
        simp [xe, t.2]
      simp only [hxe]
      rfl
  -- `x` lies in the certified kernel span
  have hxK := ker_mem_span hker x hrows
  obtain ⟨cf, hcf⟩ := mem_spanL_iff.1 hxK
  have hbas : ∀ p q, p < q → q < k → A p q ∈ spanL s cert.W := by
    intro p q hpq hq
    have hp : p < k := hpq.trans hq
    have hA : A p q = ∑ j, cf j • ev s (block k s p q (cert.kc.K.get j)) := by
      funext t
      have h1 := congrFun hcf ⟨pidx k s p q t, pidx_lt hpq hq t.2⟩
      rw [hx p q t hq t.2 hpq] at h1
      have hxe : xe (A p q) t = A p q t := by simp [xe, t.2]
      rw [← hxe, ← h1]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      simp only [ev, block, vget_map_range _ _ t.2]
    rw [hA]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (inSpan_sound (ps := cert.wps) ?_)
    refine hblk _ (List.get_mem _ _) (p, q) ?_
    simp only [pairsLt, List.mem_flatMap, List.mem_filterMap, List.mem_range,
      Option.ite_none_right_eq_some, Option.some.injEq]
    exact ⟨p, hp, q, hq, hpq, rfl⟩
  have hallb : ∀ p q : Fin k, (α.compr₂ θ) (bv p) (bv q) ∈ spanL s cert.W := by
    intro p q
    rcases lt_trichotomy (p : ℕ) q with hpq | hpq | hpq
    · exact hbas p q hpq q.2
    · rw [show p = q from Fin.ext hpq, LinearMap.compr₂_apply, halt, map_zero]; exact zero_mem _
    · rw [LinearMap.compr₂_apply, alt_antisymm' α halt (bv p) (bv q), map_neg]
      exact neg_mem (hbas q p hpq p.2)
  have hspanTop : Submodule.span F (Set.range fun p : Fin k => bv p) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 (hspan y.2)
    have hy : y = ∑ a : Fin gens.length, d a • gv a := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul, gv]
      exact hd.symm
    rw [hy]
    refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ?_
    rw [hcomb a a.2]
    exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  intro x y
  exact Interp.bilin_mem_of_span (α.compr₂ θ) (spanL s cert.W) (fun p : Fin k => bv p) hspanTop hallb x y

end

end K7
