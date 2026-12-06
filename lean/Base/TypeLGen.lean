import Base.JordanStd
import Base.TypeL
/-!
# Type-(L) closing step without the Jordan-form hypothesis

`typeL_closes_gen`: for arbitrary finite-dimensional `V`, `W`, if `h` acts on `V` and `W` with
Jordan types `lam` and `mu` (in *some* bases), and `(lam, mu)` is one of the 40 types, then an
invariant isotropic `(7 - mu.sum)`-subspace exists.  `exists_jordan_unip` supplies such bases
for every unipotent `h` (e.g. any element of a finite 7-group).
-/
open Module KChk

namespace K7

variable {G : Type*} [Group G]

/-- transport of a representation along a linear isomorphism -/
def transRep {V V' : Type*} [AddCommGroup V] [Module F V] [AddCommGroup V'] [Module F V']
    (ρ : Representation F G V) (e : V ≃ₗ[F] V') : Representation F G V' where
  toFun g := e.toLinearMap ∘ₗ ρ g ∘ₗ e.symm.toLinearMap
  map_one' := by ext; simp
  map_mul' g g' := by ext; simp

@[simp] lemma transRep_apply {V V' : Type*} [AddCommGroup V] [Module F V] [AddCommGroup V']
    [Module F V'] (ρ : Representation F G V) (e : V ≃ₗ[F] V') (g : G) (v : V') :
    transRep ρ e g v = e (ρ g (e.symm v)) := rfl

theorem typeL_closes_gen [Finite G] (hG : IsPGroup 7 G)
    {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (ρV : Representation F G V) (ρW : Representation F G W)
    (β : V →ₗ[F] V →ₗ[F] W) (halt : ∀ x, β x x = 0) (hβ : ∀ g x y, β (ρV g x) (ρV g y) = ρW g (β x y))
    (h : G) (lam mu : List ℕ) (hmem : (lam, mu) ∈ types40)
    (eV : V ≃ₗ[F] (Fin lam.sum → F)) (heV : ∀ v, eV (ρV h v) = jordanUnip lam (eV v))
    (eW : W ≃ₗ[F] (Fin mu.sum → F)) (heW : ∀ w, eW (ρW h w) = jordanUnip mu (eW w)) :
    ∃ U : Submodule F V, finrank F U = 7 - mu.sum ∧
      (∀ g, ∀ x ∈ U, ρV g x ∈ U) ∧ ∀ x ∈ U, ∀ y ∈ U, β x y = 0 := by
  let β' : (Fin lam.sum → F) →ₗ[F] (Fin lam.sum → F) →ₗ[F] (Fin mu.sum → F) :=
    (β.compl₁₂ eV.symm.toLinearMap eV.symm.toLinearMap).compr₂ eW.toLinearMap
  have hβ' : ∀ x y, β' x y = eW (β (eV.symm x) (eV.symm y)) := fun x y => rfl
  obtain ⟨U', hdim, hinv, hiso⟩ := typeL_closes lam mu hmem hG (transRep ρV eV) (transRep ρW eW) β'
    (fun x => by rw [hβ', halt, map_zero])
    (fun g x y => by simp [hβ', hβ])
    h
    (LinearMap.ext fun x => by
      simp only [transRep_apply]; rw [heV]; simp)
    (LinearMap.ext fun x => by
      simp only [transRep_apply]; rw [heW]; simp)
  refine ⟨U'.map eV.symm.toLinearMap, ?_, ?_, ?_⟩
  · rw [← hdim]; exact (eV.symm.submoduleMap U').finrank_eq.symm
  · rintro g _ ⟨x, hx, rfl⟩
    refine ⟨eV (ρV g (eV.symm x)), ?_, by simp⟩
    have := hinv g x hx
    simpa using this
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have := hiso x hx y hy
    rw [hβ'] at this
    simpa using this

lemma isNilpotent_sub_one {V : Type*} [AddCommGroup V] [Module F V] (x : Module.End F V) (n : ℕ)
    (hx : x ^ (7 ^ n) = 1) : IsNilpotent (x - 1) := by
  refine ⟨7 ^ n, ?_⟩
  have hp : ((Polynomial.X - 1 : Polynomial F) ^ (7 ^ n)) = Polynomial.X ^ (7 ^ n) - 1 := by
    rw [sub_pow_expChar_pow, one_pow]
  have := congrArg (Polynomial.aeval x) hp
  simpa [hx] using this

/-- every element of a finite 7-group acts unipotently -/
lemma isNilpotent_rep_sub_one (hG : IsPGroup 7 G) {V : Type*} [AddCommGroup V] [Module F V]
    (ρ : Representation F G V) (g : G) : IsNilpotent (ρ g - 1) := by
  obtain ⟨n, hn⟩ := hG g
  exact isNilpotent_sub_one (ρ g) n (by rw [← map_pow, hn, map_one])

/-- **Type (L), unconditional form.** For any `h` in a finite 7-group: `h` has Jordan types
`(lam, mu)` on `V` and `W` (with `lam`, `mu` partitions of `dim V`, `dim W`), and if this joint
type is one of the 40 types, an invariant isotropic `(7 - dim W)`-subspace exists. -/
theorem typeL_unconditional [Finite G] (hG : IsPGroup 7 G)
    {V W : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (ρV : Representation F G V) (ρW : Representation F G W)
    (β : V →ₗ[F] V →ₗ[F] W) (halt : ∀ x, β x x = 0) (hβ : ∀ g x y, β (ρV g x) (ρV g y) = ρW g (β x y))
    (h : G) : ∃ lam mu : List ℕ, IsPart lam ∧ IsPart mu ∧ lam.sum = finrank F V ∧
      mu.sum = finrank F W ∧
      ((lam, mu) ∈ types40 → ∃ U : Submodule F V, finrank F U = 7 - finrank F W ∧
        (∀ g, ∀ x ∈ U, ρV g x ∈ U) ∧ ∀ x ∈ U, ∀ y ∈ U, β x y = 0) := by
  obtain ⟨lam, hl, hls, eV, heV⟩ := exists_jordan_unip (ρV h) (isNilpotent_rep_sub_one hG ρV h)
  obtain ⟨mu, hm, hms, eW, heW⟩ := exists_jordan_unip (ρW h) (isNilpotent_rep_sub_one hG ρW h)
  refine ⟨lam, mu, hl, hm, hls, hms, fun hmem => ?_⟩
  rw [← hms]
  exact typeL_closes_gen hG ρV ρW β halt hβ h lam mu hmem eV heV eW heW

end K7
