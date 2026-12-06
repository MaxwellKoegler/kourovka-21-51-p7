# Lean formalization: what is verified and how

This folder is a Lean 4 + Mathlib proof of the main theorem of *Normal abelian subgroups of order 7⁶ and 7⁷ in finite 7-groups* (Lean 4.37.0-rc2, Mathlib v4.37.0-rc2). Build it with `lake exe cache get && lake build`.

## The theorem

`Kourovka.mainTheorem : Kourovka.MainTheorem` (`Base/Group/N6/Main6.lean`; statement in `Base/Statement.lean`). For n ∈ {6, 7} and every finite 7-group P:

- (a) if P has an abelian subgroup of order 7ⁿ, it has a normal abelian subgroup of order 7ⁿ;
- (b) if P has an elementary abelian subgroup of order 7ⁿ (abelian, with x⁷ = 1 for all x), it has a normal elementary abelian subgroup of order 7ⁿ.

The statement quantifies over groups in Lean's lowest universe; since every finite group has an isomorphic copy there, nothing is lost. The corollary about all n is not formalized.

## What is trusted

`#print axioms Kourovka.mainTheorem` gives Lean's three standard axioms and six finite computations evaluated with `native_decide`, which relies on Lean's compiler:

| Check | Lemma of the paper |
|---|---|
| `K7.allTypesCheck_true` | the Jordan-types lemma |
| `K7.fullCheck_types40` | Lemma N, for all forty joint Jordan types |
| `K7.orbitCheck_true` | the orbit-plane lemma |
| `K7.x1Check_true`, `K7.x2Check_true` | Lemmas X1 and X2 |
| `K7.x3Check_true` | Lemma X3 |

The checkers live in `KChk/`, a small library of plain Lean without Mathlib, and each one is connected to its lemma by a soundness theorem proved in the kernel. `Base/Axioms.lean` prints the axioms of every headline result. Nothing uses `sorry`, and nothing adds an axiom.

## How the proof goes

For n = 7 the formal proof follows the paper: minimal configurations, the top layers of the filtration, the exclusion of classes five, four and three, and in class two the interpolation lemma, the Jordan-types lemma and the count of Lemma N. In a few places it takes a different route:

- the interpolation lemma is proved by a degeneration argument with polynomial matrices instead of Plücker coordinates;
- Jordan normal form for nilpotent maps over 𝔽₇, which Mathlib lacks, is proved from scratch;
- the regular-p-group fact is replaced by the one statement the proof needs (a product of normal subgroups of exponent 7, of class at most six, has exponent 7), proved directly;
- in class four, one lemma about unipotent maps u with (u − 1)³ = 0 replaces the orbit and conic case analysis;
- in class three, Lemmas X1 and X2 replace the cubic and secant-line arguments.

For n = 6 the formal proof doesn't follow the paper's n = 6 sections. It runs the same minimal-configuration argument with n = 6, which turns out to be enough. So the n = 6 theorem is verified, but Propositions A and B and the paper's n = 6 class arguments are not themselves machine-checked. No error was found anywhere in the paper.

## Modules

| Folder | Content |
|---|---|
| `KChk/` | the finite checkers (compiled) |
| `Base/` (top level) | linear algebra over 𝔽₇: Jordan form, interpolation, flags, Lemma N, the Jordan-types lemma, orbit planes, X1–X3 |
| `Base/Lin/` | decomposable bivectors |
| `Base/Interp/` | the interpolation lemma |
| `Base/Group/` | group theory: subgroup existence, commutators, exponent 7, the filtration, configurations, minimality, the case n = 7 |
| `Base/Group/N6/` | the case n = 6 and the main theorem |
