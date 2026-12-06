import Base.JordanStd
/-!
# Tools on the standard Jordan operator: iterates on `bvec`, spanning, type (E) ranks, transport
-/
open Module Submodule KChk

namespace K7

lemma bvec_zero_of_ge {lam : List ℕ} {c s : ℕ} (h : ¬ s < lam.getD c 0) : bvec lam c s = 0 := by
  unfold bvec; rw [if_neg h]

lemma bvec_ne_zero {lam : List ℕ} {c s : ℕ} (hs : s < lam.getD c 0) : bvec lam c s ≠ 0 := by
  rw [bvec_eq_single hs]; intro h
  have := congrFun h ⟨bidx lam c s, bidx_lt hs⟩
  simp at this

lemma jnil_bvec' {lam : List ℕ} (hp : IsPart lam) (c s : ℕ) :
    jnil (starts lam) lam.sum (bvec lam c s) = bvec lam c (s + 1) := by
  by_cases hs : s < lam.getD c 0
  · exact jnil_bvec hp.2 hs
  · rw [bvec_zero_of_ge hs, map_zero, bvec_zero_of_ge (by omega)]

lemma jnil_pow_bvec {lam : List ℕ} (hp : IsPart lam) (c s k : ℕ) :
    (jnil (starts lam) lam.sum ^ k) (bvec lam c s) = bvec lam c (s + k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, jnil_bvec' hp, Nat.add_assoc]

/-- every standard basis vector is some `bvec` -/
lemma exists_bvec (lam : List ℕ) (j : Fin lam.sum) :
    ∃ c s, s < lam.getD c 0 ∧ bvec lam c s = Pi.single j 1 := by
  obtain ⟨n, a, rfl⟩ : ∃ n, ∃ a : Fin n → ℕ, lam = List.ofFn a :=
    ⟨lam.length, lam.get, (List.ofFn_get lam).symm⟩
  set p := (blockEquiv a).symm j
  have hs : (p.2 : ℕ) < (List.ofFn a).getD p.1 0 := by
    rw [List.getD_eq_getElem _ _ (by simp)]; simp
  refine ⟨p.1, p.2, hs, ?_⟩
  rw [bvec_eq_single hs]
  congr 1
  apply Fin.ext
  show bidx (List.ofFn a) p.1 p.2 = (j : ℕ)
  rw [← blockEquiv_apply a p]
  simp [p]

lemma span_bvec (lam : List ℕ) :
    span F (Set.range fun p : ℕ × ℕ => bvec lam p.1 p.2) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hv : v = ∑ j, v j • (Pi.single j 1 : Fin lam.sum → F) := by
    funext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [hv]
  refine sum_mem fun j _ => smul_mem _ _ ?_
  obtain ⟨c, s, _, h⟩ := exists_bvec lam j
  exact h ▸ subset_span ⟨(c, s), rfl⟩

/-- linear maps agreeing on all `bvec` agree -/
lemma ext_bvec {lam : List ℕ} {M : Type*} [AddCommGroup M] [Module F M]
    {f g : (Fin lam.sum → F) →ₗ[F] M} (h : ∀ c s, f (bvec lam c s) = g (bvec lam c s)) : f = g :=
  LinearMap.ext_on_range (span_bvec lam) fun p => h p.1 p.2

/-- the parts are bounded iff `jnil ^ k = 0` -/
lemma jnil_pow_eq_zero {lam : List ℕ} (hp : IsPart lam) {k : ℕ} (hk : ∀ a ∈ lam, a ≤ k) :
    jnil (starts lam) lam.sum ^ k = 0 := by
  apply ext_bvec; intro c s
  rw [jnil_pow_bvec hp, LinearMap.zero_apply]
  apply bvec_zero_of_ge
  by_cases hc : c < lam.length
  · rw [List.getD_eq_getElem _ _ hc]; have := hk _ (List.getElem_mem hc); omega
  · rw [List.getD_eq_default _ _ (by omega)]; omega

lemma part_le_of_pow {lam : List ℕ} (hp : IsPart lam) {k : ℕ}
    (hk : jnil (starts lam) lam.sum ^ k = 0) : ∀ a ∈ lam, a ≤ k := by
  intro a ha
  obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem ha
  by_contra hlt
  have hs : k < lam.getD c 0 := by rw [List.getD_eq_getElem _ _ hc]; omega
  apply bvec_ne_zero hs
  have := jnil_pow_bvec hp c 0 k
  rw [hk, zero_add] at this
  exact this.symm

/-- type (E): `D^8 = 0` and `D^7` has rank one -/
lemma typeE_ranks {lam : List ℕ} (hp : IsPart lam) (hE : TypeE lam) :
    jnil (starts lam) lam.sum ^ 8 = 0 ∧
      finrank F (LinearMap.range (jnil (starts lam) lam.sum ^ 7)) = 1 := by
  obtain ⟨hc8, hle⟩ := hE
  refine ⟨jnil_pow_eq_zero hp fun a ha => by rcases hle a ha with h | h <;> omega, ?_⟩
  -- lam = 8 :: rest with rest ≤ 7
  have h8mem : 8 ∈ lam := List.count_pos_iff.1 (by omega)
  obtain ⟨a0, rest, rfl⟩ : ∃ a0 rest, lam = a0 :: rest := by
    cases lam with
    | nil => simp at h8mem
    | cons a0 rest => exact ⟨a0, rest, rfl⟩
  have ha0 : a0 = 8 := by
    rcases List.mem_cons.1 h8mem with h | h
    · exact h.symm
    · have := List.rel_of_pairwise_cons hp.1 h
      rcases hle a0 (List.mem_cons_self) with h' | h'
      · exact h'
      · omega
  subst ha0
  have hrest : ∀ a ∈ rest, a ≤ 7 := by
    intro a ha
    rcases hle a (List.mem_cons_of_mem _ ha) with h | h
    · exfalso
      rw [List.count_cons_self] at hc8
      have : 0 < rest.count 8 := List.count_pos_iff.2 (h ▸ ha)
      omega
    · exact h
  set D := jnil (starts (8 :: rest)) (8 :: rest).sum
  have hb : bvec (8 :: rest) 0 7 ≠ 0 := bvec_ne_zero (by simp)
  have hrange : LinearMap.range (D ^ 7) = F ∙ bvec (8 :: rest) 0 7 := by
    apply le_antisymm
    · rw [LinearMap.range_eq_map, ← span_bvec, Submodule.map_span, span_le]
      rintro _ ⟨_, ⟨⟨c, s⟩, rfl⟩, rfl⟩
      simp only [SetLike.mem_coe]
      rw [jnil_pow_bvec hp]
      by_cases h : s + 7 < (8 :: rest).getD c 0
      · have hc : c = 0 := by
          by_contra hc
          obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
          simp only [List.getD_cons_succ] at h
          by_cases hc' : c' < rest.length
          · rw [List.getD_eq_getElem _ _ hc'] at h
            have := hrest _ (List.getElem_mem hc'); omega
          · rw [List.getD_eq_default _ _ (by omega)] at h; omega
        subst hc
        have hs : s = 0 := by simp at h; omega
        subst hs
        exact Submodule.mem_span_singleton_self _
      · rw [bvec_zero_of_ge h]; exact zero_mem _
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact ⟨bvec (8 :: rest) 0 0, by rw [jnil_pow_bvec hp]⟩
  rw [hrange, finrank_span_singleton hb]

/-! ### transport along a Jordan basis -/

lemma transport_pow {V : Type*} [AddCommGroup V] [Module F V] {lam : List ℕ}
    (g : Module.End F V) (e : V ≃ₗ[F] (Fin lam.sum → F)) (he : ∀ v, e (g v) = jordanUnip lam (e v))
    (k : ℕ) (v : V) : e (((g - 1) ^ k) v) = (jnil (starts lam) lam.sum ^ k) (e v) := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply]
    congr 1
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, he]
    simp [jordanUnip, junip]

end K7
