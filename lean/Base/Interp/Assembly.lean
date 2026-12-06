import Base.Interp.Pivots
import Base.Interp.Step2
import Base.Vanishing
/-!
# Interpolation lemma, part 6: assembly

Proof of `K7.InterpolationLemma` (Lemma `interp` of the paper) by degeneration:
a flag-adapted basis makes every `ρ g` unitriangular; among isotropic `r`-subspaces choose one
whose echelon pivots have minimal bitmask; for each generator `s` the polynomial family
`h(t)U` (Step 2) degenerates (`degenerate`) either to `sU ⊆ U` or to an isotropic subspace with
smaller bitmask (contradiction).  Invariance passes from `S` to `closure S = G`.
-/
open Polynomial Module Finset KChk

namespace K7.Interp

section tri

variable {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

theorem exists_tri_basis {G : Type*} [Group G] [Finite G] (hG : IsPGroup 7 G)
    (ρ : Representation F G V) :
    ∃ d, ∃ b : Basis (Fin d) F V,
      ∀ g k, ρ g (b k) - b k ∈ Submodule.span F (b '' Set.Iio k) := by
  have key : ∀ n ≤ finrank F V, ∃ v : Fin n → V, LinearIndependent F v ∧
      ∀ g k, ρ g (v k) - v k ∈ Submodule.span F (v '' Set.Iio k) := by
    intro n
    induction n with
    | zero => intro _; exact ⟨Fin.elim0, linearIndependent_empty_type, fun _ k => k.elim0⟩
    | succ n ih =>
      intro hn
      obtain ⟨v, hli, htri⟩ := ih (by omega)
      set U := Submodule.span F (Set.range v)
      have hU : finrank F U = n := by rw [finrank_span_eq_card hli, Fintype.card_fin]
      have hinv : ∀ g, ∀ x ∈ U, ρ g x ∈ U := by
        intro g x hx
        induction hx using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨k, rfl⟩ := hy
          have h1 := htri g k
          have h2 : Submodule.span F (v '' Set.Iio k) ≤ U :=
            Submodule.span_mono (Set.image_subset_range _ _)
          have := U.add_mem (h2 h1) (Submodule.subset_span ⟨k, rfl⟩)
          simpa using this
        | zero => simp
        | add x y _ _ hx hy => rw [map_add]; exact U.add_mem hx hy
        | smul c x _ hx => rw [map_smul]; exact U.smul_mem c hx
      obtain ⟨x, hxU, hx⟩ := exists_fixed_mod hG ρ U hinv (by omega)
      refine ⟨Fin.snoc v x, linearIndependent_finSnoc.2 ⟨hli, hxU⟩, ?_⟩
      intro g k
      induction k using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last]
        have : (Fin.snoc v x : Fin (n+1) → V) '' Set.Iio (Fin.last n) = Set.range v := by
          ext y; constructor
          · rintro ⟨i, hi, rfl⟩
            induction i using Fin.lastCases with
            | last => exact absurd (Set.mem_Iio.1 hi) (lt_irrefl _)
            | cast i => exact ⟨i, by simp⟩
          · rintro ⟨i, rfl⟩; exact ⟨i.castSucc, Fin.castSucc_lt_last i, by simp⟩
        rw [this]; exact hx g
      | cast k =>
        simp only [Fin.snoc_castSucc]
        refine Submodule.span_mono ?_ (htri g k)
        rintro _ ⟨i, hi, rfl⟩
        exact ⟨i.castSucc, Fin.castSucc_lt_castSucc_iff.2 hi, by simp⟩
  obtain ⟨v, hli, htri⟩ := key _ le_rfl
  refine ⟨_, basisOfLinearIndependentOfCardEqFinrank' v hli (Fintype.card_fin _), fun g k => ?_⟩
  simp only [coe_basisOfLinearIndependentOfCardEqFinrank']
  exact htri g k

lemma repr_span_Iio {d : ℕ} (b : Basis (Fin d) F V) {k : Fin d} {x : V}
    (hx : x ∈ Submodule.span F (b '' Set.Iio k)) {j : Fin d} (hj : k ≤ j) : b.repr x j = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, hi, rfl⟩ := hy
    rw [b.repr_self, Finsupp.single_apply, if_neg]
    intro h; subst h; exact absurd hi (not_lt.2 hj)
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]

lemma D_pow_mem {d : ℕ} (b : Basis (Fin d) F V) (D : Module.End F V)
    (hD : ∀ k, D (b k) ∈ Submodule.span F (b '' Set.Iio k)) :
    ∀ u, 1 ≤ u → ∀ k, (D ^ u) (b k) ∈ Submodule.span F (b '' Set.Iio k) := by
  have hst : ∀ k, ∀ x ∈ Submodule.span F (b '' Set.Iio k),
      D x ∈ Submodule.span F (b '' Set.Iio k) := by
    intro k x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, hi, rfl⟩ := hy
      exact Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio (le_of_lt hi))) (hD i)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  intro u hu k
  induction u with
  | zero => omega
  | succ u ih =>
    rw [pow_succ', Module.End.mul_apply]
    rcases Nat.eq_zero_or_pos u with h | h
    · subst h; simpa using hD k
    · exact hst k _ (ih h)

end tri

lemma iso_span {M N : Type*} [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    (β' : M →ₗ[F] M →ₗ[F] N) {ι : Type*} (v : ι → M) (h : ∀ i i', β' (v i) (v i') = 0)
    {x y : M} (hx : x ∈ Submodule.span F (Set.range v)) (hy : y ∈ Submodule.span F (Set.range v)) :
    β' x y = 0 := by
  have h1 : ∀ i, Submodule.span F (Set.range v) ≤ LinearMap.ker (β' (v i)) := fun i =>
    Submodule.span_le.2 (by rintro _ ⟨i', rfl⟩; exact LinearMap.mem_ker.2 (h i i'))
  have h2 : Submodule.span F (Set.range v) ≤ LinearMap.ker (β'.flip y) :=
    Submodule.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      exact LinearMap.mem_ker.2 (by rw [LinearMap.flip_apply]; exact LinearMap.mem_ker.1 (h1 i hy)))
  exact LinearMap.mem_ker.1 (h2 hx)

theorem exists_echelon' {d r : ℕ} (U : Submodule F (Fin d → F)) (hr : finrank F U = r) :
    ∃ (B : Fin r → Fin d → F) (p : Fin r → Fin d),
      StrictMono p ∧ (∀ i k, p i < k → B i k = 0) ∧ (∀ i, B i (p i) ≠ 0) ∧
      Submodule.span F (Set.range B) = U := by
  subst hr; exact exists_echelon U

lemma coord_bilin {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {d m : ℕ} (b : Basis (Fin d) F V) (bW : Basis (Fin m) F W) (β : V →ₗ[F] V →ₗ[F] W)
    (x y : V) (l : Fin m) :
    bW.repr (β x y) l = ∑ j, ∑ k, bW.repr (β (b j) (b k)) l * b.repr x j * b.repr y k := by
  conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.finsetSum_apply,
    Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  ring

lemma sum4 {α β γ δ M : Type*} [AddCommMonoid M] (s : Finset α) (t : Finset β) (s' : Finset γ)
    (t' : Finset δ) (f : α → β → γ → δ → M) :
    ∑ j ∈ s, ∑ k ∈ t, ∑ u ∈ s', ∑ w ∈ t', f j k u w =
      ∑ u ∈ s', ∑ w ∈ t', ∑ j ∈ s, ∑ k ∈ t, f j k u w :=
  calc _ = ∑ j ∈ s, ∑ u ∈ s', ∑ k ∈ t, ∑ w ∈ t', f j k u w := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ u ∈ s', ∑ j ∈ s, ∑ k ∈ t, ∑ w ∈ t', f j k u w := sum_comm
    _ = ∑ u ∈ s', ∑ j ∈ s, ∑ w ∈ t', ∑ k ∈ t, f j k u w :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_comm

lemma bext_Rv {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {d m : ℕ} (b : Basis (Fin d) F V) (bW : Basis (Fin m) F W) (β : V →ₗ[F] V →ₗ[F] W)
    (D : Module.End F V) (x y : V) (l : Fin m) :
    bext (fun j k l => bW.repr (β (b j) (b k)) l)
      (fun j => ∑ u ∈ range 7, bp u * C (b.repr ((D ^ u) x) j))
      (fun j => ∑ u ∈ range 7, bp u * C (b.repr ((D ^ u) y) j)) l =
    Qmap β D (bW.coord l) x y := by
  have hQ : Qmap β D (bW.coord l) x y = ∑ u ∈ range 7, ∑ w ∈ range 7, bp u * bp w *
      C (∑ j, ∑ k, bW.repr (β (b j) (b k)) l * b.repr ((D ^ u) x) j * b.repr ((D ^ w) y) k) := by
    rw [Qmap_apply]
    refine sum_congr rfl fun u _ => sum_congr rfl fun w _ => ?_
    rw [Basis.coord_apply, coord_bilin b bW β]
  rw [hQ, bext_apply]
  simp only [map_sum, C_mul, Finset.mul_sum, Finset.sum_mul]
  rw [sum4, Finset.sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun w _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun k _ => ?_
  ring

lemma rep_inv_apply {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module F V]
    (ρ : Representation F G V) (g : G) (x : V) : ρ g⁻¹ (ρ g x) = x := by
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl

/-- **Lemma `interp`** of the paper, proved. -/
theorem interpolation : InterpolationLemma := by
  intro G _ _ hG V W _ _ _ _ _ _ ρV ρW β halt hequiv r _ hex S hS hcond
  classical
  obtain ⟨d, b, htri⟩ := exists_tri_basis hG ρV
  set e := b.equivFun
  let bW := Module.finBasis F W
  let bb : Fin d → Fin d → Fin (finrank F W) → F := fun j k l => bW.repr (β (b j) (b k)) l
  have hrep : ∀ y j, b.repr (e.symm y) j = y j := fun y j => by
    show (b.equivFun (b.equivFun.symm y)) j = y j
    rw [LinearEquiv.apply_symm_apply]
  let Good : ℕ → Prop := fun n => ∃ (B : Fin r → Fin d → F) (p : Fin r → Fin d), StrictMono p ∧
    (∀ i k, p i < k → B i k = 0) ∧ (∀ i, B i (p i) ≠ 0) ∧ bm p = n ∧
    ∀ i i', β (e.symm (B i)) (e.symm (B i')) = 0
  obtain ⟨U0, hU0r, hU0iso⟩ := hex
  have hexG : ∃ n, Good n := by
    obtain ⟨B, p, hp, hE, hpiv, hsp⟩ := exists_echelon' (U0.map (e : V →ₗ[F] (Fin d → F)))
      (by rw [LinearEquiv.finrank_map_eq, hU0r])
    refine ⟨bm p, B, p, hp, hE, hpiv, rfl, fun i i' => ?_⟩
    have hmem : ∀ i, e.symm (B i) ∈ U0 := by
      intro i
      have : B i ∈ U0.map (e : V →ₗ[F] _) := hsp ▸ Submodule.subset_span ⟨i, rfl⟩
      obtain ⟨y, hy, hyx⟩ := this
      rw [← hyx]; simpa using hy
    exact hU0iso _ (hmem i) _ (hmem i')
  obtain ⟨B, p, hp, hE, hpiv, hbm, hiso⟩ := Nat.find_spec hexG
  have hmin : ∀ n, n < Nat.find hexG → ¬ Good n := fun n hn => Nat.find_min hexG hn
  set U : Submodule F V := (Submodule.span F (Set.range B)).map (e.symm : (Fin d → F) →ₗ[F] V)
  have hBli := echelon_li hp hE hpiv
  have hUr : finrank F U = r := by
    rw [LinearEquiv.finrank_map_eq, finrank_span_eq_card hBli, Fintype.card_fin]
  have hUiso : ∀ x ∈ U, ∀ y ∈ U, β x y = 0 := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact iso_span (β.compl₁₂ (e.symm : _ →ₗ[F] V) (e.symm : _ →ₗ[F] V)) B
      (fun i i' => by rw [LinearMap.compl₁₂_apply]; exact hiso i i') hx hy
  -- the key step: each generator maps `U` into itself
  have hkey : ∀ s ∈ S, ∀ i, e (ρV s (e.symm (B i))) ∈ Submodule.span F (Set.range B) := by
    intro s hs i
    set D := ρV s - 1 with hD
    have hDtri : ∀ k, D (b k) ∈ Submodule.span F (b '' Set.Iio k) := fun k => by
      simpa [hD] using htri s k
    have hDu := D_pow_mem b D hDtri
    have hcoef : ∀ u j k, k ≤ j → b.repr ((D ^ u) (b k)) j = if u = 0 ∧ j = k then 1 else 0 := by
      intro u j k hkj
      rcases Nat.eq_zero_or_pos u with h | h
      · subst h
        simp only [pow_zero, Module.End.one_apply, b.repr_self, Finsupp.single_apply, true_and]
        by_cases hjk : j = k
        · subst hjk; simp
        · rw [if_neg (Ne.symm hjk), if_neg hjk]
      · rw [repr_span_Iio b (hDu u h k) hkj, if_neg (by omega)]
    have hbp0 : bp 0 = 1 := by simp [bp]
    have hbpe : ∀ u, u < 7 → ∀ n : ℕ, (bp u).eval (n : F) = (n.choose u : F) :=
      fun u hu n => bp_eval_nat hu n
    let A : Fin d → Fin d → F[X] := fun j k => ∑ u ∈ range 7, bp u * C (b.repr ((D ^ u) (b k)) j)
    have hA1 : ∀ j k, k < j → A j k = 0 := by
      intro j k hkj
      refine sum_eq_zero fun u _ => ?_
      rw [hcoef u j k hkj.le, if_neg (by rintro ⟨_, rfl⟩; exact lt_irrefl _ hkj), C_0, mul_zero]
    have hA2 : ∀ k, A k k = 1 := by
      intro k
      simp only [A]
      rw [sum_eq_single 0]
      · rw [hcoef 0 k k le_rfl, if_pos ⟨rfl, rfl⟩, hbp0, C_1, mul_one]
      · intro u _ hu
        rw [hcoef u k k le_rfl, if_neg (by tauto), C_0, mul_zero]
      · simp
    have hA0 : ∀ j k, (A j k).eval 0 = if j = k then 1 else 0 := by
      intro j k
      simp only [A, eval_finsetSum, eval_mul, eval_C]
      rw [sum_eq_single 0]
      · rw [hbp0, eval_one, one_mul, pow_zero, Module.End.one_apply, b.repr_self,
          Finsupp.single_apply]
        by_cases hjk : j = k
        · subst hjk; simp
        · rw [if_neg (Ne.symm hjk), if_neg hjk]
      · intro u hu hu0
        have := hbpe u (mem_range.1 hu) 0
        rw [Nat.cast_zero, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero] at this
        rw [this, zero_mul]
      · simp
    have hR : ∀ x : V, ∀ j, ∑ k, A j k * C (b.repr x k) =
        ∑ u ∈ range 7, bp u * C (b.repr ((D ^ u) x) j) := by
      intro x j
      conv_rhs => rw [← b.sum_repr x]
      simp only [A, map_sum, map_smul, Finsupp.finsetSum_apply, Finset.sum_apply, Finsupp.coe_smul,
        Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun u _ => sum_congr rfl fun k _ => ?_
      rw [C_mul]; ring
    have hRB : ∀ i j, ∑ k, A j k * C (B i k) =
        ∑ u ∈ range 7, bp u * C (b.repr ((D ^ u) (e.symm (B i))) j) := by
      intro i j
      rw [← hR]
      simp only [hrep]
    have hisoR : ∀ i i', bext bb (fun j => ∑ k, A j k * C (B i k))
        (fun j => ∑ k, A j k * C (B i' k)) = 0 := by
      intro i i'
      funext l
      simp only [hRB]
      rw [bext_Rv b bW β D]
      refine step2 ρV β halt s (hcond s hs) _ _ _ fun c _ => ?_
      rw [← map_pow, hequiv, hiso i i', map_zero, map_zero]
    rcases degenerate B p hp hE hpiv A hA1 hA2 hA0 bb hisoR with hleft | ⟨L, hLli, hLiso, hLmin⟩
    · have h1 := hleft 1 i
      convert h1 using 1
      funext j
      rw [hRB, eval_finsetSum]
      have h1' : ∀ u ∈ range 7, (bp u * C (b.repr ((D ^ u) (e.symm (B i))) j)).eval 1 =
          ((Nat.choose 1 u : ℕ) : F) * b.repr ((D ^ u) (e.symm (B i))) j := by
        intro u hu
        rw [eval_mul, eval_C]
        have := hbpe u (mem_range.1 hu) 1
        rw [Nat.cast_one] at this
        rw [this]
      rw [sum_congr rfl h1']
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      generalize e.symm (B i) = x
      have hc : ∀ n, 2 ≤ n → Nat.choose 1 n = 0 := fun n hn => Nat.choose_eq_zero_of_lt (by omega)
      rw [hc 2 le_rfl, hc 3 (by norm_num), hc 4 (by norm_num), hc 5 (by norm_num),
        hc 6 (by norm_num)]
      simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_zero, Nat.cast_one,
        zero_mul, add_zero, one_mul]
      show b.repr (ρV s x) j = _
      rw [hD, LinearMap.sub_apply, map_sub, Finsupp.sub_apply, Module.End.one_apply]; ring
    · exfalso
      have hLr : finrank F (Submodule.span F (Set.range L)) = r := by
        rw [finrank_span_eq_card hLli, Fintype.card_fin]
      obtain ⟨B', p', hp', hE', hpiv', hsp'⟩ := exists_echelon' _ hLr
      have hLiso' : ∀ i i', β (e.symm (L i)) (e.symm (L i')) = 0 := by
        intro i i'
        apply bW.repr.injective
        ext l
        rw [coord_bilin b bW β]
        simp only [hrep, map_zero, Finsupp.coe_zero, Pi.zero_apply]
        exact hLiso i i' l
      have hB'iso : ∀ i i', β (e.symm (B' i)) (e.symm (B' i')) = 0 := by
        intro i i'
        have hm : ∀ i, B' i ∈ Submodule.span F (Set.range L) := fun i =>
          hsp' ▸ Submodule.subset_span ⟨i, rfl⟩
        exact iso_span (β.compl₁₂ (e.symm : _ →ₗ[F] V) (e.symm : _ →ₗ[F] V)) L
          (fun i i' => by rw [LinearMap.compl₁₂_apply]; exact hLiso' i i') (hm i) (hm i')
      have hlt : bm p' < Nat.find hexG := by
        rw [← hbm]
        by_contra hge
        push_neg at hge
        exact det_pivot_ne_zero hp' hE' hpiv' hLli hsp'.ge (hLmin p' hp' hge)
      exact hmin _ hlt ⟨B', p', hp', hE', hpiv', rfl, hB'iso⟩
  have hinvS : ∀ s ∈ S, ∀ x ∈ U, ρV s x ∈ U := by
    intro s hs x hx
    obtain ⟨y, hy, rfl⟩ := hx
    refine ⟨e (ρV s (e.symm y)), ?_, by simp⟩
    have hle : Submodule.span F (Set.range B) ≤ (Submodule.span F (Set.range B)).comap
        ((e : V →ₗ[F] _) ∘ₗ ρV s ∘ₗ (e.symm : _ →ₗ[F] V)) :=
      Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hkey s hs i)
    exact hle hy
  have hall : ∀ g, ∀ x ∈ U, ρV g x ∈ U := by
    intro g
    have hg : g ∈ Subgroup.closure S := hS ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem s hs => exact hinvS s hs
    | one => simp
    | mul g h _ _ hg hh =>
      intro x hx; rw [map_mul, Module.End.mul_apply]; exact hg _ (hh x hx)
    | inv g _ hg =>
      intro x hx
      have hinj : Function.Injective ((ρV g).restrict (p := U) (q := U) hg) := by
        intro a c hac
        apply Subtype.ext
        have := congrArg Subtype.val hac
        simp only [LinearMap.restrict_apply] at this
        rw [← rep_inv_apply ρV g a, this, rep_inv_apply]
      obtain ⟨y, hy⟩ := LinearMap.injective_iff_surjective.1 hinj ⟨x, hx⟩
      have hy' : ρV g y = x := congrArg Subtype.val hy
      rw [← hy', rep_inv_apply]; exact y.2
  exact ⟨U, hUr, hall, hUiso⟩

end K7.Interp

namespace K7

/-- **Milestone 2a, unconditional**: the §9 class-two linear-algebra theorem, with the
interpolation lemma discharged. -/
theorem class2_linear
    {G : Type} [Group G] [Finite G] (hG : IsPGroup 7 G)
    {V W : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (ρV : Representation F G V) (ρW : Representation F G W) (β : V →ₗ[F] V →ₗ[F] W)
    (halt : ∀ x, β x x = 0) (hβ : ∀ g x y, β (ρV g x) (ρV g y) = ρW g (β x y))
    (z : ℕ) (hm2 : 2 ≤ finrank F W) (hmz : finrank F W ≤ z) (hz6 : z ≤ 6)
    (M : Subgroup G) (hMn : M.Normal) (hMtop : M ≠ ⊤)
    (hgen : ∀ h ∉ M, Subgroup.closure (insert h (M : Set G)) = ⊤)
    (hpow7 : ∀ h : G, h ^ 7 ∈ M)
    (V₀ : Submodule F V) (hV₀dim : finrank F V₀ = 7 - z) (hV₀iso : ∀ x ∈ V₀, ∀ y ∈ V₀, β x y = 0)
    (hV₀M : ∀ h ∈ M, ∀ x ∈ V₀, ρV h x ∈ V₀)
    (hspan : ∀ h ∉ M, (⨆ i : Fin 7, V₀.map ((ρV h) ^ (i : ℕ))) = ⊤)
    (hcap : ∀ h ∉ M, (⨅ i : Fin 7, V₀.map ((ρV h) ^ (i : ℕ))) = ⊥)
    (hkey : ¬ ∃ U : Submodule F V, finrank F U = 7 - z ∧ (∀ g, ∀ x ∈ U, ρV g x ∈ U) ∧
      ∀ x ∈ U, ∀ y ∈ U, β x y = 0) : False :=
  class2_core Interp.interpolation hG ρV ρW β halt hβ z hm2 hmz hz6 M hMn hMtop hgen hpow7
    V₀ hV₀dim hV₀iso hV₀M hspan hcap hkey

end K7
