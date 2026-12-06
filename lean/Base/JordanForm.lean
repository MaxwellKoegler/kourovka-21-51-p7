import Mathlib
/-!
# Jordan normal form of a nilpotent endomorphism (Jordan chains)

Mathlib has no Jordan normal form; we prove the nilpotent case needed to remove the hypothesis
`ρV h = jordanUnip lam` from the Lemma-N consumers.

`exists_jchains`: a nilpotent endomorphism of a finite-dimensional vector space has a basis of
Jordan chains `f^s (x i)`, `s < a i`, with `f^(a i) (x i) = 0`.
-/
open Module Submodule

namespace K7

universe u

variable {K : Type*} [Field K]

/-- Jordan chains for `f`: generators `x i`, lengths `a i > 0`, `f^(a i) (x i) = 0`, and the
vectors `f^s (x i)` (`s < a i`) form a basis. -/
structure JChains {V : Type u} [AddCommGroup V] [Module K V] (f : Module.End K V) (ι : Type)
    [Fintype ι] (a : ι → ℕ) (x : ι → V) : Prop where
  pos : ∀ i, 0 < a i
  zero : ∀ i, (f ^ a i) (x i) = 0
  li : LinearIndependent K (fun p : Σ i, Fin (a i) => (f ^ (p.2 : ℕ)) (x p.1))
  sp : ⊤ ≤ span K (Set.range (fun p : Σ i, Fin (a i) => (f ^ (p.2 : ℕ)) (x p.1)))

lemma restrict_pow_apply {V : Type u} [AddCommGroup V] [Module K V] (f : Module.End K V)
    {R : Submodule K V} (hR : ∀ v ∈ R, f v ∈ R) (s : ℕ) (v : R) :
    (((f.restrict hR) ^ s) v : V) = (f ^ s) v := by
  induction s with
  | zero => simp
  | succ s ih => rw [pow_succ', Module.End.mul_apply, LinearMap.restrict_coe_apply, ih, pow_succ',
      Module.End.mul_apply]

theorem exists_jchains : ∀ (n : ℕ) (V : Type u) [AddCommGroup V] [Module K V]
    [FiniteDimensional K V], finrank K V = n → ∀ f : Module.End K V, IsNilpotent f →
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → ℕ) (x : ι → V), JChains f ι a x := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ hn f hf
  by_cases h0 : n = 0
  · subst h0
    haveI : Subsingleton V := Module.finrank_zero_iff.1 hn
    refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, ⟨fun i => i.elim, fun i => i.elim,
      linearIndependent_empty_type, ?_⟩⟩
    intro v _; rw [Subsingleton.elim v 0]; exact zero_mem _
  set R := LinearMap.range f with hRdef
  have hR : ∀ v ∈ R, f v ∈ R := fun v _ => LinearMap.mem_range_self f v
  set g := f.restrict hR
  have hg : IsNilpotent g := by
    obtain ⟨N, hN⟩ := hf
    refine ⟨N, LinearMap.ext fun v => Subtype.ext ?_⟩
    rw [restrict_pow_apply, hN]; rfl
  -- the kernel is nonzero
  have hker : 0 < finrank K (LinearMap.ker f) := by
    rw [Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
    intro hk
    have hinj : Function.Injective f := LinearMap.ker_eq_bot.1 hk
    obtain ⟨N, hN⟩ := hf
    have : Function.Injective (f ^ N) := by
      rw [Module.End.coe_pow]; exact hinj.iterate N
    rw [hN] at this
    have hsub : Subsingleton V := ⟨fun a b => this (by simp)⟩
    exact h0 (hn ▸ Module.finrank_zero_of_subsingleton)
  have hrn : finrank K R + finrank K (LinearMap.ker f) = finrank K V :=
    LinearMap.finrank_range_add_finrank_ker f
  obtain ⟨ι, _, a, y, hJ⟩ := ih (finrank K R) (by omega) R rfl g hg
  -- lifts
  have hy : ∀ i, ∃ v, f v = (y i : V) := fun i => LinearMap.mem_range.1 (y i).2
  choose x0 hx0 using hy
  have key : ∀ i s, (f ^ (s + 1)) (x0 i) = (((g ^ s) (y i) : R) : V) := by
    intro i s
    rw [restrict_pow_apply, pow_succ, Module.End.mul_apply, hx0]
  -- chain ends, in ker f
  have hend : ∀ i, (f ^ a i) (x0 i) ∈ LinearMap.ker f := by
    intro i
    rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_succ', key, hJ.zero]; rfl
  set S' : Submodule K (LinearMap.ker f) :=
    span K (Set.range fun i => (⟨(f ^ a i) (x0 i), hend i⟩ : LinearMap.ker f))
  have hli_end : LinearIndependent K (fun i => (⟨(f ^ a i) (x0 i), hend i⟩ : LinearMap.ker f)) := by
    have h1 := hJ.li.comp (fun i => (⟨i, ⟨a i - 1, by have := hJ.pos i; omega⟩⟩ : Σ i, Fin (a i)))
      (fun i j h => by simpa using congrArg Sigma.fst h)
    have h2 := h1.map' R.subtype (Submodule.ker_subtype R)
    apply LinearIndependent.of_comp (LinearMap.ker f).subtype
    convert h2 using 1
    funext i
    simp only [Function.comp_apply, Submodule.subtype_apply]
    have := key i (a i - 1)
    rw [Nat.sub_add_cancel (hJ.pos i)] at this
    exact this
  obtain ⟨C, hC⟩ := S'.exists_isCompl
  set l := finrank K C
  set bC := Module.finBasis K C
  set z : Fin l → V := fun j => ((bC j : LinearMap.ker f) : V)
  have hz : ∀ j, f (z j) = 0 := fun j => (bC j : LinearMap.ker f).2
  -- the new chains
  let a' : ι ⊕ Fin l → ℕ := Sum.elim (fun i => a i + 1) (fun _ => 1)
  let x' : ι ⊕ Fin l → V := Sum.elim x0 z
  let F : (Σ i, Fin (a' i)) → V := fun p => (f ^ (p.2 : ℕ)) (x' p.1)
  have hT0 : ∀ i (s : ℕ), s < a i + 1 → (f ^ s) (x0 i) ∈ span K (Set.range F) := by
    intro i s hs
    exact subset_span ⟨⟨Sum.inl i, ⟨s, hs⟩⟩, rfl⟩
  have hTz : ∀ j, z j ∈ span K (Set.range F) := by
    intro j
    have : F ⟨Sum.inr j, ⟨0, Nat.one_pos⟩⟩ = z j := by simp [F, x']
    exact this ▸ subset_span ⟨_, rfl⟩
  have hTker : ∀ v ∈ LinearMap.ker f, v ∈ span K (Set.range F) := by
    intro v hv
    have : (⟨v, hv⟩ : LinearMap.ker f) ∈ S' ⊔ C := by rw [hC.sup_eq_top]; trivial
    obtain ⟨s, hs, c, hc, hsc⟩ := Submodule.mem_sup.1 this
    have hv' : v = (s : V) + (c : V) := by rw [← Submodule.coe_add, hsc]
    rw [hv']
    refine add_mem ?_ ?_
    · have : S'.map (LinearMap.ker f).subtype ≤ span K (Set.range F) := by
        rw [Submodule.map_span, span_le]
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        exact hT0 i (a i) (Nat.lt_succ_self _)
      exact this ⟨s, hs, rfl⟩
    · have hcC : (⟨c, hc⟩ : C) = ∑ j, (bC.repr ⟨c, hc⟩ j) • bC j := (bC.sum_repr _).symm
      have : (c : V) = ∑ j, (bC.repr ⟨c, hc⟩ j) • z j := by
        have := congrArg (fun w : C => ((w : LinearMap.ker f) : V)) hcC
        simp only [Submodule.coe_sum, Submodule.coe_smul] at this
        exact this
      rw [this]
      exact sum_mem fun j _ => smul_mem _ _ (hTz j)
  have hsp : ⊤ ≤ span K (Set.range F) := by
    intro v _
    have hfv : (⟨f v, LinearMap.mem_range_self f v⟩ : R) ∈
        span K (Set.range fun p : Σ i, Fin (a i) => (g ^ (p.2 : ℕ)) (y p.1)) := hJ.sp trivial
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hfv
    set w : V := ∑ p : Σ i, Fin (a i), c p • (f ^ (p.2 : ℕ)) (x0 p.1)
    have hw : w ∈ span K (Set.range F) :=
      sum_mem fun p _ => smul_mem _ _ (hT0 p.1 p.2 (by omega))
    have hfw : f w = f v := by
      have := congrArg (fun r : R => (r : V)) hc
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      rw [← this]
      simp only [w, map_sum, map_smul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← key, pow_succ', Module.End.mul_apply]
    have : v - w ∈ LinearMap.ker f := by rw [LinearMap.mem_ker, map_sub, hfw, sub_self]
    have := add_mem (hTker _ this) hw
    simpa using this
  -- counting
  have hcardR : finrank K R = ∑ i, a i := by
    rw [Module.finrank_eq_card_basis (Basis.mk hJ.li hJ.sp), Fintype.card_sigma]
    simp
  have hS' : Fintype.card ι ≤ finrank K S' := by
    have hli' : LinearIndependent K (fun i => (⟨⟨(f ^ a i) (x0 i), hend i⟩,
        subset_span ⟨i, rfl⟩⟩ : S')) :=
      LinearIndependent.of_comp S'.subtype hli_end
    exact hli'.fintype_card_le_finrank
  have hkerC := Submodule.finrank_add_eq_of_isCompl hC
  have hcard : Fintype.card (Σ i, Fin (a' i)) ≤ finrank K V := by
    rw [Fintype.card_sigma, Fintype.sum_sum_type]
    have e1 : ∑ i : ι, Fintype.card (Fin (a' (Sum.inl i))) = ∑ i, a i + Fintype.card ι := by
      rw [← Finset.card_univ, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Fintype.card_fin _
    have e2 : ∑ j : Fin l, Fintype.card (Fin (a' (Sum.inr j))) = l := by
      simp only [Fintype.card_fin]; simp [a']
    rw [e1, e2]
    omega
  refine ⟨ι ⊕ Fin l, inferInstance, a', x', ⟨?_, ?_,
    linearIndependent_of_top_le_span_of_card_le_finrank hsp hcard, hsp⟩⟩
  · rintro (i | j)
    · exact Nat.succ_pos _
    · exact Nat.one_pos
  · rintro (i | j)
    · show (f ^ (a i + 1)) (x0 i) = 0
      rw [key, hJ.zero]; rfl
    · show (f ^ 1) (z j) = 0
      rw [pow_one, hz]

end K7
