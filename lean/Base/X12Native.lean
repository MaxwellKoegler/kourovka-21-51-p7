import Base.X12
/-!
# Lemmas X1, X2: the finite checks (native code, disclosed)
-/
open KChk Module

namespace K7

/-- X1 over all three `u_C` and all 57 planes (native code) -/
theorem x1Check_true : x1Check () = true := by native_decide

/-- X2 (native code) -/
theorem x2Check_true : x2Check () = true := by native_decide

/-- **Lemma X1** (paper, Lemma `X12`(i)). -/
theorem lemma_X1 (lamC : List ℕ) (hl : lamC ∈ [[3], [2, 1], [1, 1, 1]])
    (Γ₀ : Submodule F (Fin 3 → F)) (hΓ : finrank F Γ₀ = 2)
    (α : ↥(⨆ i : Fin 7, Γ₀.map (tensL (bin 3 i) ∘ₗ junip (starts lamC) 3 ^ (i : ℕ))) →ₗ[F]
      ↥(⨆ i : Fin 7, Γ₀.map (tensL (bin 3 i) ∘ₗ junip (starts lamC) 3 ^ (i : ℕ))) →ₗ[F] (Fin 3 → F))
    (halt : ∀ x, α x x = 0)
    (hjac : ∀ x y z : ↥(⨆ i : Fin 7, Γ₀.map (tensL (bin 3 i) ∘ₗ junip (starts lamC) 3 ^ (i : ℕ))),
      (x : (Fin 3 → F) →ₗ[F] (Fin 3 → F)) (α y z) + (y : (Fin 3 → F) →ₗ[F] (Fin 3 → F)) (α z x) +
        (z : (Fin 3 → F) →ₗ[F] (Fin 3 → F)) (α x y) = 0)
    (hiso : ∀ i : Fin 7, ∀ x y : ↥(⨆ i : Fin 7, Γ₀.map (tensL (bin 3 i) ∘ₗ junip (starts lamC) 3 ^ (i : ℕ))),
      (x : (Fin 3 → F) →ₗ[F] (Fin 3 → F)) ∈ Γ₀.map (tensL (bin 3 i) ∘ₗ junip (starts lamC) 3 ^ (i : ℕ)) →
      (y : (Fin 3 → F) →ₗ[F] (Fin 3 → F)) ∈ Γ₀.map (tensL (bin 3 i) ∘ₗ junip (starts lamC) 3 ^ (i : ℕ)) →
      α x y = 0) :
    α = 0 :=
  lemma_X1_of x1Check_true lamC hl Γ₀ hΓ α halt hjac hiso

/-- **Lemma X2** (paper, Lemma `X12`(ii)). -/
theorem lemma_X2
    (α : ↥(⨆ i : Fin 7, LinearMap.range (tensL (c := 2) (bin 4 i))) →ₗ[F]
      ↥(⨆ i : Fin 7, LinearMap.range (tensL (c := 2) (bin 4 i))) →ₗ[F] (Fin 4 → F))
    (halt : ∀ x, α x x = 0)
    (hjac : ∀ x y z : ↥(⨆ i : Fin 7, LinearMap.range (tensL (c := 2) (bin 4 i))),
      (x : (Fin 4 → F) →ₗ[F] (Fin 2 → F)) (α y z) + (y : (Fin 4 → F) →ₗ[F] (Fin 2 → F)) (α z x) +
        (z : (Fin 4 → F) →ₗ[F] (Fin 2 → F)) (α x y) = 0)
    (hiso : ∀ i : Fin 7, ∀ x y : ↥(⨆ i : Fin 7, LinearMap.range (tensL (c := 2) (bin 4 i))),
      (x : (Fin 4 → F) →ₗ[F] (Fin 2 → F)) ∈ LinearMap.range (tensL (c := 2) (bin 4 i)) →
      (y : (Fin 4 → F) →ₗ[F] (Fin 2 → F)) ∈ LinearMap.range (tensL (c := 2) (bin 4 i)) →
      α x y = 0) :
    α = 0 :=
  lemma_X2_of x2Check_true α halt hjac hiso

end K7
