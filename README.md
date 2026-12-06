# Normal abelian subgroups of order 7^6 and 7^7 in finite 7-groups

Maxwell Koegler, Aaditya Sharma, Tyson Maddox · [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24819256.svg)](https://doi.org/10.5281/zenodo.24819256) · [PDF](Koegler_Sharma_Maddox_Kourovka_21-51_p7.pdf) · source: `main.tex`

Problem 21.51 of the Kourovka Notebook, posed by Glauberman, asks when a finite p-group with an abelian subgroup of order p^n must also have a *normal* one. For p = 7, the answer was known to be "yes" for n ≤ 5 and "no" for n ≥ 8, leaving n = 6 and n = 7 open. This paper settles both: the answer is "yes", so the prime 7 is now completely resolved. It builds on the framework Gong, Chen and Li introduced for p = 5; the n = 7 case closes with a count of invariant isotropic subspaces modulo 7.

## Formally verified

The main theorem is formally verified in Lean 4 with Mathlib (`lean/`): `Kourovka.mainTheorem` in `lean/Base/Group/N6/Main6.lean` proves both assertions for p = 7 and n = 6 and 7, with the statement in `lean/Base/Statement.lean`. The proof has no `sorry` and adds no axioms. `#print axioms` gives Lean's three standard axioms plus six finite checks evaluated with `native_decide`, which trusts Lean's compiler; each is tied to its lemma by a kernel-checked soundness theorem. For n = 6 the Lean proof reuses the n = 7 argument rather than the paper's n = 6 sections, so those sections themselves are not machine-checked. Section 12 of the paper and `lean/VERIFICATION.md` give the details.

To build:

```
cd lean
lake exe cache get
lake build
```

## Checking the work

The finite lemmas in both proofs were checked by exact computation over the field with 7 elements, each by at least two independently written programs. Everything they check is stated precisely in the paper's appendix.

- `scripts/`, `referee/`, `verify3/`: checks for n = 6 (standard library only, seconds each);
- `n7/`: checks for n = 7 — `count/` and `scripts/` for Lemma N and the class-two types, `indep/` and `indep2/` for separately written re-implementations. Some of these use `numpy` integer arrays (no floating point).

The `.out` files are the outputs of our runs, and the appendix gives the command for each.

An AI system was used in developing and checking the proof (see the paper's acknowledgements). It hasn't yet been read by an independent human expert, so corrections and questions are very welcome: open an issue or email the addresses in the paper.

## Citing and license

Please cite the Zenodo record: Maxwell Koegler, Aaditya Sharma and Tyson Maddox, *Normal abelian subgroups of order 7^6 and 7^7 in finite 7-groups*, preprint (2026), [doi:10.5281/zenodo.24819256](https://doi.org/10.5281/zenodo.24819256). The paper is licensed under CC BY 4.0 and the code, including the Lean formalization, under the MIT License; see `LICENSE`.
