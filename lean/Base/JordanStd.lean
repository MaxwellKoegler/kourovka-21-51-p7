import Base.JordanForm
import Base.TypesLemma
/-!
# Nilpotent (unipotent) operators over F_7 are conjugate to `jnil (starts lam)` (`jordanUnip lam`)

`exists_jordan`: for a nilpotent endomorphism `f` of a finite-dimensional `F`-space `V` there is a
partition `lam` (non-increasing positive parts, `IsPart`) with `lam.sum = finrank V` and a linear
isomorphism `e : V ≃ F^{lam.sum}` with `e ∘ f = jnil (starts lam) ∘ e`.
-/
open Module Submodule KChk

namespace K7

/-! ### prefix sums and block starts -/

lemma startsAux_eq : ∀ (l : List ℕ) (off : ℕ),
    startsAux off l = (List.range l.length).map (fun c => off + (l.take c).sum)
  | [], _ => by simp [startsAux]
  | a :: l, off => by
    rw [startsAux, startsAux_eq l (off + a), List.length_cons, List.range_succ_eq_map]
    simp only [List.map_cons, List.take_zero, List.sum_nil, add_zero, List.map_map, List.cons.injEq,
      true_and]
    refine List.map_congr_left fun c _ => ?_
    simp only [Function.comp_apply, List.take_succ_cons, List.sum_cons]; ring

lemma mem_starts {lam : List ℕ} {m : ℕ} :
    m ∈ starts lam ↔ ∃ c < lam.length, m = (lam.take c).sum := by
  unfold starts; rw [startsAux_eq]; simp [eq_comm]

lemma psum_le {lam : List ℕ} {c c' : ℕ} (h : c ≤ c') : (lam.take c).sum ≤ (lam.take c').sum := by
  have : lam.take c = (lam.take c').take c := by rw [List.take_take, Nat.min_eq_left h]
  rw [this]
  have := List.sum_take_add_sum_drop (lam.take c') c
  omega

lemma psum_succ {lam : List ℕ} {c : ℕ} (hc : c < lam.length) :
    (lam.take (c + 1)).sum = (lam.take c).sum + lam[c] := List.sum_take_succ _ _ hc

/-- inside a block, `P c + s + 1` (with `s + 1 < lam[c]`) is not a block start -/
lemma not_start {lam : List ℕ} {c s : ℕ} (hc : c < lam.length) (hs : s + 1 < lam[c]) :
    (lam.take c).sum + s + 1 ∉ starts lam := by
  rw [mem_starts]
  rintro ⟨c', hc', he⟩
  rcases Nat.lt_or_ge c c' with h | h
  · have h1 := psum_le (lam := lam) (by omega : c + 1 ≤ c')
    have h2 := psum_succ hc
    generalize lam[c] = L at hs h2
    omega
  · have := psum_le (lam := lam) h
    omega

lemma bidx_eq {lam : List ℕ} {c s : ℕ} (hc : c < lam.length) :
    bidx lam c s = (lam.take c).sum + s := by
  unfold bidx starts; rw [startsAux_getD lam 0 c hc, zero_add]

lemma getD_pos {lam : List ℕ} {c s : ℕ} (hs : s < lam.getD c 0) : c < lam.length := by
  by_contra h; rw [List.getD_eq_default _ _ (by omega)] at hs; simp at hs

/-- `jnil` moves `x^c_s` to `x^c_{s+1}` (zero at the end of the block) -/
lemma jnil_bvec {lam : List ℕ} (hpos : ∀ a ∈ lam, 0 < a) {c s : ℕ} (hs : s < lam.getD c 0) :
    jnil (starts lam) lam.sum (bvec lam c s) = bvec lam c (s + 1) := by
  have hc := getD_pos hs
  rw [List.getD_eq_getElem _ _ hc] at hs
  have h0 : 0 ∈ starts lam := mem_starts.2 ⟨0, by omega, by simp⟩
  funext i
  rw [jnil_apply]
  simp only [bvec, List.getD_eq_getElem _ _ hc, bidx_eq hc, if_pos hs, ← Nat.add_assoc]
  by_cases hst : (i : ℕ) ∈ starts lam
  · rw [if_pos hst]
    by_cases h1 : s + 1 < lam[c]
    · rw [if_pos h1]
      have : (i : ℕ) ≠ (lam.take c).sum + s + 1 := fun h2 => not_start hc h1 (h2 ▸ hst)
      simp [this]
    · rw [if_neg h1]; rfl
  · rw [if_neg hst]
    by_cases hi : (i : ℕ) = (lam.take c).sum + s + 1
    · have hlt : s + 1 < lam[c] := by
        by_contra hge
        have he : s + 1 = lam[c] := by omega
        by_cases hc1 : c + 1 < lam.length
        · exact hst (mem_starts.2 ⟨c + 1, hc1, by rw [psum_succ hc]; omega⟩)
        · have : lam.take (c + 1) = lam := List.take_of_length_le (by omega)
          have h2 := psum_succ (lam := lam) hc
          rw [this] at h2
          have := i.2; omega
      have hne : (i : ℕ) - 1 = (lam.take c).sum + s := by omega
      simp [hlt, hi, hne]
    · have hne : ¬ ((i : ℕ) - 1 = (lam.take c).sum + s) := by
        intro he
        have : (i : ℕ) ≠ 0 := fun h => hst (h ▸ h0)
        omega
      rw [if_neg hne]
      split_ifs
      · simp [hi]
      · rfl

/-! ### the block indexing -/

/-- `(c, s) ↦ bidx lam c s` is a bijection from the blocks of `lam = ofFn a` onto `Fin lam.sum` -/
noncomputable def blockEquiv {k : ℕ} (a : Fin k → ℕ) :
    (Σ c : Fin k, Fin (a c)) ≃ Fin (List.ofFn a).sum := by
  have hmap : ∀ p : Σ c : Fin k, Fin (a c), bidx (List.ofFn a) p.1 p.2 < (List.ofFn a).sum := by
    intro p; apply bidx_lt
    rw [List.getD_eq_getElem _ _ (by simp)]; simpa using p.2.2
  refine Equiv.ofBijective (fun p => ⟨bidx (List.ofFn a) p.1 p.2, hmap p⟩) ?_
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨c, s⟩ ⟨c', s'⟩ h
    simp only [Fin.mk.injEq] at h
    have hc : (c : ℕ) < (List.ofFn a).length := by simp
    have hc' : (c' : ℕ) < (List.ofFn a).length := by simp
    rw [bidx_eq hc, bidx_eq hc'] at h
    have hs : (s : ℕ) < (List.ofFn a)[(c : ℕ)] := by simp
    have hs' : (s' : ℕ) < (List.ofFn a)[(c' : ℕ)] := by simp
    have hcc : c = c' := by
      rcases lt_trichotomy (c : ℕ) c' with h1 | h1 | h1
      · have := psum_le (lam := List.ofFn a) (by omega : (c : ℕ) + 1 ≤ c')
        have := psum_succ hc; omega
      · exact Fin.ext h1
      · have := psum_le (lam := List.ofFn a) (by omega : (c' : ℕ) + 1 ≤ c)
        have := psum_succ hc'; omega
    subst hcc
    have : (s : ℕ) = s' := by omega
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and]; exact Fin.ext this
  · simp [Fintype.card_sigma, List.sum_ofFn]

lemma blockEquiv_apply {k : ℕ} (a : Fin k → ℕ) (p : Σ c : Fin k, Fin (a c)) :
    ((blockEquiv a p : Fin _) : ℕ) = bidx (List.ofFn a) p.1 p.2 := rfl

/-! ### reindexing Jordan chains -/

lemma JChains.reindex {V : Type*} [AddCommGroup V] [Module F V] {f : Module.End F V} {ι κ : Type}
    [Fintype ι] [Fintype κ] {a : ι → ℕ} {x : ι → V} (h : JChains f ι a x) (τ : κ ≃ ι) :
    JChains f κ (a ∘ τ) (x ∘ τ) := by
  have hfam : (fun p : Σ k, Fin ((a ∘ τ) k) => (f ^ (p.2 : ℕ)) ((x ∘ τ) p.1)) =
      (fun p : Σ i, Fin (a i) => (f ^ (p.2 : ℕ)) (x p.1)) ∘ (Equiv.sigmaCongrLeft τ) := by
    funext p; rfl
  refine ⟨fun k => h.pos _, fun k => h.zero _, ?_, ?_⟩
  · rw [hfam]; exact h.li.comp _ (Equiv.injective _)
  · rw [hfam, EquivLike.range_comp]; exact h.sp

/-! ### the Jordan form -/

theorem exists_jordan {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (f : Module.End F V) (hf : IsNilpotent f) :
    ∃ lam : List ℕ, IsPart lam ∧ lam.sum = finrank F V ∧
      ∃ e : V ≃ₗ[F] (Fin lam.sum → F), ∀ v, e (f v) = jnil (starts lam) lam.sum (e v) := by
  obtain ⟨ι, _, a, x, hJ⟩ := exists_jchains (K := F) (finrank F V) V rfl f hf
  set k := Fintype.card ι
  let τ0 : Fin k ≃ ι := (Fintype.equivFin ι).symm
  let σ := Tuple.sortDesc (a ∘ τ0)
  let τ : Fin k ≃ ι := σ.trans τ0
  have hJ1 := hJ.reindex τ
  set a1 := a ∘ τ
  set x1 := x ∘ τ
  have hanti : Antitone a1 := Tuple.antitone_sortDesc (a ∘ τ0)
  set lam := List.ofFn a1
  have hpos : ∀ b ∈ lam, 0 < b := by
    intro b hb; obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hb; exact hJ1.pos i
  have hpart : IsPart lam :=
    ⟨List.pairwise_ofFn.2 fun i j hij => hanti hij.le, hpos⟩
  let bV := Basis.mk hJ1.li hJ1.sp
  let bS : Basis (Σ c : Fin k, Fin (a1 c)) F (Fin lam.sum → F) :=
    (Pi.basisFun F (Fin lam.sum)).reindex (blockEquiv a1).symm
  have hbS : ∀ p : Σ c : Fin k, Fin (a1 c), bS p = bvec lam p.1 p.2 := by
    intro p
    have hs : (p.2 : ℕ) < lam.getD p.1 0 := by
      rw [List.getD_eq_getElem _ _ (by simp [lam])]; simp [lam]
    simp only [bS, Basis.reindex_apply, Equiv.symm_symm, Pi.basisFun_apply]
    rw [bvec_eq_single hs]; congr 1
  let e : V ≃ₗ[F] (Fin lam.sum → F) := bV.equiv bS (Equiv.refl _)
  have he : ∀ p, e (bV p) = bvec lam p.1 p.2 := by
    intro p; simp only [e, Basis.equiv_apply, Equiv.refl_apply, hbS]
  refine ⟨lam, hpart, ?_, e, ?_⟩
  · rw [LinearEquiv.finrank_eq e]; simp
  · have hlin : (e.toLinearMap ∘ₗ f) = (jnil (starts lam) lam.sum ∘ₗ e.toLinearMap) := by
      apply bV.ext
      rintro ⟨c, s⟩
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
      have hs : (s : ℕ) < lam.getD c 0 := by
        rw [List.getD_eq_getElem _ _ (by simp [lam])]; simp [lam]
      rw [he, jnil_bvec hpos hs]
      have hb : bV ⟨c, s⟩ = (f ^ (s : ℕ)) (x1 c) := by simp [bV]
      rw [hb, ← Module.End.mul_apply, ← pow_succ']
      by_cases hs1 : (s : ℕ) + 1 < a1 c
      · have : (f ^ ((s : ℕ) + 1)) (x1 c) = bV ⟨c, ⟨(s : ℕ) + 1, hs1⟩⟩ := by simp [bV]
        rw [this, he]
      · have h1 : (s : ℕ) + 1 = a1 c := by have := s.2; omega
        have : ¬ ((s : ℕ) + 1 < lam.getD c 0) := by
          rw [List.getD_eq_getElem _ _ (by simp [lam])]; simp [lam]; omega
        unfold bvec; rw [if_neg this, h1, hJ1.zero, map_zero]
    intro v
    exact LinearMap.congr_fun hlin v

/-- unipotent version: `e ∘ g = jordanUnip lam ∘ e` -/
theorem exists_jordan_unip {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (g : Module.End F V) (hg : IsNilpotent (g - 1)) :
    ∃ lam : List ℕ, IsPart lam ∧ lam.sum = finrank F V ∧
      ∃ e : V ≃ₗ[F] (Fin lam.sum → F), ∀ v, e (g v) = jordanUnip lam (e v) := by
  obtain ⟨lam, hp, hs, e, he⟩ := exists_jordan (g - 1) hg
  refine ⟨lam, hp, hs, e, fun v => ?_⟩
  have := he v
  simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub] at this
  simp only [jordanUnip, junip, LinearMap.add_apply, Module.End.one_apply]
  rw [← this]; abel

end K7
