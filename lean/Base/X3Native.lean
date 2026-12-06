import Base.X3
/-!
# Lemmas `orbitplanes` and X3 (native)

The two finite checks are evaluated by compiled code (`native_decide`, disclosed; ≈ 10 min in all
with `lake build`). Statistics (`#eval`): 2850 planes of `F^4`, 1029 good planes for `J₄`,
3 centraliser-orbit representatives; in X3, 21 of the 2400 configurations (3 representatives ×
2 choices of `u_C` × 400 hyperplanes) have a nonzero solution, and in every one the image lies in a line.
-/
open KChk Module

namespace K7

theorem orbitCheck_true : orbitCheck () = true := by native_decide

theorem x3Check_true : x3Check () = true := by native_decide

theorem lemma_orbitplanes {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (hV : finrank F V = 4) (u : Module.End F V) (hu : IsNilpotent (u - 1))
    (S₀ : Submodule F V) (hS : GoodPlane u S₀) :
    ∃ e : V ≃ₗ[F] (Fin 4 → F), ∀ v, e (u v) = junip (starts [4]) 4 (e v) :=
  orbit_unipotent_of orbitCheck_true hV u hu S₀ hS

theorem lemma_X3
    (S₀ : Submodule F (Fin 4 → F)) (hS₀ : GoodPlane uS S₀)
    (lamC : List ℕ) (hl : lamC ∈ [[2], [1, 1]])
    (T₀ : Submodule F Hom42) (hT₀ : ∀ φ ∈ T₀, ∀ x ∈ S₀, φ x = 0) (hdim : finrank F T₀ = 3)
    (α : ↥(⨆ i : Fin 7, T₀.map (conjHom (junip (starts lamC) 2) i)) →ₗ[F]
      ↥(⨆ i : Fin 7, T₀.map (conjHom (junip (starts lamC) 2) i)) →ₗ[F] (Fin 4 → F))
    (halt : ∀ x, α x x = 0)
    (hjac : ∀ x y z : ↥(⨆ i : Fin 7, T₀.map (conjHom (junip (starts lamC) 2) i)),
      (x : Hom42) (α y z) + (y : Hom42) (α z x) + (z : Hom42) (α x y) = 0)
    (hiso : ∀ i : Fin 7, ∀ x y : ↥(⨆ i : Fin 7, T₀.map (conjHom (junip (starts lamC) 2) i)),
      (x : Hom42) ∈ T₀.map (conjHom (junip (starts lamC) 2) i) →
      (y : Hom42) ∈ T₀.map (conjHom (junip (starts lamC) 2) i) → α x y = 0) :
    ∃ w : Fin 4 → F, ∀ x y, α x y ∈ F ∙ w :=
  lemma_X3_of x3Check_true orbitCheck_true S₀ hS₀ lamC hl T₀ hT₀ hdim α halt hjac hiso

end K7
