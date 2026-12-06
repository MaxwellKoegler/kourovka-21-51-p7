import Base.LemN
import KChk.Types40
/-!
# Lemma N (paper, Section 9): the forty joint Jordan types

For each of the 40 joint types `(λ, μ)` of Lemma `types`(L), with `m = |μ|` and `r = 7 - m`:
for every `h`-equivariant alternating bilinear `β : V × V → W`, the number of `h`-invariant
isotropic `r`-subspaces of `V` is `≡ 1 (mod 7)`.

`h` acts on `V = F_7^{|λ|}` by the unipotent Jordan matrix `1 + D_λ` (blocks of sizes `λ` in order,
`D e_i = e_{i+1}` inside a block) and on `W = F_7^{|μ|}` by `1 + D_μ`.

Proof: verified computation.  The enumeration of invariant subspaces and the class computation are
done by the untrusted generators of `KChk`, and re-checked by checkers whose soundness is proved in
`Base.Inv` and `Base.LemN`.  The final Boolean check is evaluated with `native_decide`
(trusting the Lean compiler; axiom `Lean.ofReduceBool`).
-/
open KChk

namespace K7

/-- the unipotent Jordan operator of type `lam` -/
def jordanUnip (lam : List ℕ) : Module.End F (Fin lam.sum → F) := junip (starts lam) lam.sum

/-- the finite computation for all 40 types (native code, ~minutes) -/
theorem fullCheck_types40 : types40.all fullCheck = true := by native_decide

theorem lemma_N (lam mu : List ℕ) (hmem : (lam, mu) ∈ types40)
    (β : (Fin lam.sum → F) →ₗ[F] (Fin lam.sum → F) →ₗ[F] (Fin mu.sum → F))
    (halt : ∀ x, β x x = 0)
    (hequiv : ∀ x y, β (jordanUnip lam x) (jordanUnip lam y) = jordanUnip mu (β x y)) :
    Nat.card {U : Submodule F (Fin lam.sum → F) // (∀ x ∈ U, jordanUnip lam x ∈ U) ∧
      Module.finrank F U = 7 - mu.sum ∧ ∀ x ∈ U, ∀ y ∈ U, β x y = 0} % 7 = 1 := by
  have h := List.all_eq_true.1 fullCheck_types40 _ hmem
  simp only [fullCheck, Bool.and_eq_true] at h
  exact lemmaN_of_check h.1 h.2 β halt hequiv

end K7
