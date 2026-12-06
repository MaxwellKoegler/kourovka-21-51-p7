# Kourovka 21.51 (p = 7, n ∈ {6,7}) — Lean 4 + Mathlib formalization: STATUS

Paper: Koegler–Sharma–Maddox, *Normal abelian subgroups of order 7^6 and 7^7 in finite 7-groups*,
doi:10.5281/zenodo.24819256 (source: ~/research/kourovka2151/paper/main.tex).
Toolchain: leanprover/lean4:v4.37.0-rc2, Mathlib v4.37.0-rc2. Build: `lake build`.

**Bottom line (2026-12-06): the Main Theorem is PROVED: `Kourovka.mainTheorem : Kourovka.MainTheorem`** (Base/Group/N6/Main6.lean), i.e. Assertions A and B of Kourovka 21.51 for p = 7 and n ∈ {6, 7}. Halves: `K7.Grp.n6 : AssertionA 7 6 ∧ AssertionB 7 6` (Base/Group/N6/Main6) and `K7.Grp.n7 : AssertionA 7 7 ∧ AssertionB 7 7` (Base/Group/Class3). No `sorry`, no user axioms; axioms = standard (propext, Classical.choice, Quot.sound) + the six disclosed `native_decide` checks (`allTypesCheck_true`, `fullCheck_types40`, `orbitCheck_true`, `x1Check_true`, `x2Check_true`, `x3Check_true`). `n6` itself uses four of them (`allTypesCheck_true`, `fullCheck_types40`, `x1Check_true`, `x2Check_true`); **no new native checks were added for n = 6**.

Earlier summary (n = 7): **The n = 7 half is PROVED (2026-12-06): `K7.Grp.n7 : AssertionA 7 7 ∧ AssertionB 7 7`** (Base/Group/Class3), with no remaining hypotheses; axioms: standard + the six disclosed `native_decide` checks (`allTypesCheck_true`, `fullCheck_types40` via `class2_linear`; `x1Check_true`, `x2Check_true`, `x3Check_true`, `orbitCheck_true` via Lemmas X1–X3/orbitplanes). Chain: `n7_of_class3 class3Step7`, where `class3Step7 : Class3Step7` (Prop n7class3) is `K7.Grp.class3_7`; Props n7class5/4 are `class5_7`/`class4_7`; `VelemStep7` is `velemStep7`. Proved
(layer 2, the computational core, plus the group-theoretic step that consumes it):
* `K7.lemma_N` — **Lemma N for all 40 joint Jordan types** (`N_h(β) ≡ 1 mod 7` for every
  alternating `h`-equivariant `β`), via proved-sound checkers + `native_decide`.
* `K7.typeL_closes` — the type-(L) closing step: for any finite 7-group `G` acting on `V`, `W`
  with `β` equivariant and some `h` of joint type in the 40, a `G`-invariant isotropic
  `(7 − m)`-subspace exists (`|X^G| ≡ |X| ≡ |X^⟨h⟩| = N_h(β) ≡ 1 mod 7`).
* `K7.jordan_types` — the Jordan-types lemma (Lemma `types`: every joint type with
  `2 ≤ m ≤ z ≤ 5`, `1 ≤ d ≤ (m+1)(6−z)` is (I), (K), (E) or one of the 40), via
  proved-sound checker + `native_decide` (~12 min native run).
* `Kourovka.label_lemma`, `Kourovka.conic_det` (finite facts, `decide`), `Kourovka.fixedpoints`
  (Mathlib alias); `assertionA_one`/`assertionB_one` (sanity check of the statement at n = 1).

Layer-1 group/linear-algebra results added 2026-12-05 (all PROVED, standard axioms only):
* `K7.exists_jchains` (Base/JordanForm): Jordan chains for any nilpotent endomorphism of a
  finite-dimensional vector space (Mathlib has no Jordan normal form).
* `K7.exists_jordan`, `K7.exists_jordan_unip` (Base/JordanStd): every nilpotent (unipotent)
  operator on a finite-dimensional F_7-space is conjugate to `jnil (starts lam)`
  (`jordanUnip lam`) for a partition `lam` (`IsPart`) of the dimension.
* `K7.typeL_closes_gen`, `K7.typeL_unconditional` (Base/TypeLGen): the type-(L) step for arbitrary
  finite-dimensional `V`, `W` and any `h` of a finite 7-group — **the Jordan-form hypothesis is
  removed**.
* `K7.exists_fixed_ne_zero` (F1, fixed vector) and `K7.greedy` (Lemma `greedy`) (Base/Greedy).
* `K7.exists_flag`, `K7.vanishing`, `K7.propagation` (Base/Vanishing): layer 1c.
* `K7.Interp.interpolation : K7.InterpolationLemma` (Base/Interp): Lemma `interp`, layer 1d.
* `K7.class2_linear` (Base/Interp/Assembly): **milestone 2a** — the §9 class-two linear-algebra
  theorem, unconditional (uses the two disclosed native_decide checks).
* Layer 1e (the three computer-verified finite lemmas of §8.3), each = proved-sound checker +
  disclosed `native_decide`:
  * `K7.lemma_X1`, `K7.lemma_X2` (Base/X12, Base/X12Native): every alternating Jacobi form with
    the isotropy conditions vanishes (`α = 0`).
  * `K7.lemma_orbitplanes` (Base/Orbit, Base/X3Native): a unipotent operator on a 4-dim space
    with a good plane (`GoodPlane`: 7 distinct translates whose pairwise intersections span) is
    conjugate to `J₄`; `K7.orbit_sound` also gives the covering of all good planes of `J₄` by
    `g·R_k` (`g` in the centraliser of `J₄`, `R_k` one of 3 computed representatives).
  * `K7.lemma_X3` (Base/X3, Base/X3Native): for every good plane `S₀`, both `u_C`, every 3-dim
    `T₀ ⊆ Hom(S/S₀, C)`, the image of `α` lies in a line (`∃ w, ∀ x y, α x y ∈ F ∙ w`).
    Reduction to the 3 representatives is formal (equivariance: `T₀ ↦ T₀ ∘ g`, `α ↦ g⁻¹ ∘ α`,
    the twisted checker `jac_sound_tw`/`jac_config_tw`).

## Roadmap to a sorry-free `Kourovka.MainTheorem` (layers as requested 2026-12-05)
| layer | content | state |
|---|---|---|
| 1a | Jordan form reduction | **done** |
| 1b | F1 fixed vector, greedy lemma | **done** |
| 1c | F1 complete invariant flag; vanishing lemma; propagation lemma | **done** (Base/Vanishing) |
| 1d | interpolation lemma | **done** — `K7.Interp.interpolation : K7.InterpolationLemma` (Base/Interp/*), Plücker-free (see below) |
| 1e | orbit-planes, X1–X3 (computer-verified finite lemmas) | **done** — `lemma_X1`, `lemma_X2`, `lemma_orbitplanes`, `lemma_X3` (see above). Generic Jacobi-system engine `KChk/Jac` + `Base/Jac` (`jac_sound`, twisted `jac_sound_tw`): the untrusted generator returns a basis of the solution space and a pivoted spanning list `W` of the image; the checker re-verifies "every solution is in span(kernel)" and "each basis solution's blocks lie in span W". X3 requires `W.length ≤ 1`. Plane certificates (`PlaneCert`): `eq` (two translates coincide), `perp` (a functional vanishing on all 21 pairwise intersections), `cover` (explicit `g = a₀+a₁N+a₂N²+a₃N³`, inverse, `g R_k ⊆ plane`). |
| 2a | class-two linear core of §9 | **done** — `K7.class2_linear` (unconditional; `class2_core` takes the interpolation lemma as a hypothesis, discharged in Base/Interp/Assembly) |
| 2b | group → linear translation (Q/Z, commutator form, minimal configuration set-up, Lemma `key`, `m2`, minimality lemma) | **partial** (2026-12-05), all standard axioms: (F1) `K7.Grp.exists_normal_between` (normal `K` with `H ≤ K ≤ N`, `|K| = p^k`, covers the relative uses `Z ≤ B' ≤ BZ`); `exists_normalIn_le` (same inside a subgroup `M`); Lemma `minimality` (`K7.Grp.minimality`, abstract form: hypotheses = exactly the facts the paper's proof uses, minimality of `(M,B)` as the hypothesis "no admissible abelian `B' ⊴ M` of order `|B|` lies in `E`"); Lemma `T1` (`K7.Grp.centralizer_eq_self`); (F2, second half) `K7.Grp.three_subgroup` (three-subgroup lemma mod a normal subgroup) and `K7.Grp.commutator_lcs_le` (`[γ_i(Q), γ_j(Q)] ≤ γ_{i+j}(Q)` for `Q ⊴ P`). Added later on 2026-12-05: **(F2) first half** `K7.Grp.lcs_le_closure_leftComm` (for `Q = ⟨X⟩ ⊴ G`, `γ_{n+1}(Q) ≤ ⟨left-normed commutators of length n+1 in X⟩ · γ_{n+2}(Q)`, via the generation step `commutator_closure_le`); **(F6)** `K7.Lin.decomp`/`range_eq_span`/`fix_range`/`kills_pair` (Base/Lin/F6, matrix form: nonzero skew `Z` with `pf Z = 0` is `x yᵀ − y xᵀ`, its plane is `range Z` hence invariant under every `g` with `g Z gᵀ = Z`, and an alternating form killing `z` kills `(x,y)`); **(F3′)** `K7.Grp.exponent_seven` (see below). Configuration infrastructure (Base/Group/Filtration, Chain, Top7): `B_I`, `L_r`, `commutator_BI_le`, `commutator_Lr_le` (`[L_r, L_s] ≤ L_{r+s}`), `lcs_le_Lr` (`γ_r(Q) ≤ L_r`), `card_chain` (strict chains in p-groups), and **Lemma `n7top`** `K7.Grp.top_layers` (abstract form: `L₅ = L₆ = L₇` and `L₇ ≤ Z(Q)`; hypotheses = `B_i` abelian, normalised by `Q = ⨆ B_i`, cyclically permuted by `g`, `|L₄| ≤ 7^6`, `Q, L₄ ⊴ P`, `|Q| ≥ 7^7`, no abelian normal `K ≤ Q` of order `7^7`). The paper's projection to `∏ L₅/(L₅∩B_i)` and support count is replaced by an equivalent strict-chain count (`card_chain`): no gap found. Downstream obligation for X3 discharged: `K7.uS_pow_seven` (`J₄^7 = 1`, so `u_S^6 = u_S^{-1}`). Also (Base/Group/HomCyclic, Cyclic, ZinB): `K7.Grp.card_hom_cyclic_le` (`|Hom(A, C)| ≤ |A|`, `A` finite abelian, `C` finite cyclic, via complex characters `AddChar.card_addChar_le`); `cyclic_count` (`|B : B∩C(A)| ≤ |A : A∩B|` when `[A,Q]` is central and cyclic, via `b ↦ (a ↦ ⁅a,b⁆)`); **Corollary `cyclic`** `cyclic_corollary` (the minimality hypotheses for `E = C_Q(A)` are then contradictory, i.e. `A ≤ Z(Q)`); relative (F1) inside `M` `exists_normalIn_between`; **Lemma `ZinB`** core `exists_config_above` (abelian `B' ⊴ M`, `Z ≤ B' ≤ BZ`, `|B'| = |B|`). **Configurations (Base/Group/Config, 2026-12-05, all standard axioms):** `K7.Grp.Adm e` (abelian; exponent 7 if `e = true`, case (b)); `K7.Grp.Config P e n` = `M ⊴ P` of index 7, `B ⊴ M` admissible of order `7^n`, `g ∉ M`; `B_i = g^{i.val} B g^{-i.val}` (`Config.Bi`; `mem_Bi_nat`: well defined mod 7 since `g^7 ∈ M`), `Q = ⨆ B_i`. Derived: `hg` (cyclic permutation), `Bi_le_M`, `Bi_normalIn`, `Bi_adm`, `normBy`, `exists_coset`/`conj_shift` (conjugation by any `p ∈ P` shifts indices), `Q_normal`, `Lr_normal` (all `L_r ⊴ P`), `meet4`/`L4_abelian`, `L4_adm`, `L4_card` (`|L₄| ≤ 7^6` from "no normal admissible subgroup of order `7^7`" via (F1), `card_le_of_no`), `Q_exp` ((F3′) once class ≤ 6). Headline wrappers (n = 7): **`top_layers7`** (`L₅ = L₆ = L₇ ≤ Z(Q)`, `γ₆(Q) = 1`, exponent 7 in case (b)), `adm_le_Q` (abelian subgroups of `Q` admissible), `IsMinimal` (`|Q|` least among all configurations), `hmin_of_minimal`, **`minimality7`**, **`cyclic7`**, **`T1_7`**, **`ZinB7`** (replace `B` keeping `M, g, Q`, minimality, with `Z(Q) ≤ B`), **`ZQ_eq_L7`** (`Z(Q) ≤ B_i` ∀i, `Z(Q) = L₇`). To make the case-(b) admissibility non-circular, `top_layers`' hypothesis `hno` now carries `Q.lowerCentralSeries 6 = ⊥` (proved inside at the one point of use, where `L₄ ≤ Z(Q)`); this matches the paper's proof order. Not yet formalized: "maximal subgroup of a p-group is normal of index p" (needed at assembly to build a `Config`); distinctness of the `B_i` (not used so far). **Class two (Base/Group/Class2Lin, Class2N7, 2026-12-05):** `K7.Grp.C2Data` (`Q ⊴ P`, `Z = Z(Q) ⊴ P`, `[Q,Q] ≤ Z`, `x^7 ∈ Z` on `Q`); `V = Additive (Q/Z)`, `W = Additive [Q,Q]` as `F_7`-spaces, the commutator form `β` (alternating, `F_7`-bilinear, `P`-equivariant), representations `ρV`, `ρW`, subgroup↔subspace transfer `sub`/`pull` with `|H/Z|·|Z| = |H|`. **`K7.Grp.class2_bridge`**: group-form hypotheses (`|Z| = 7^z`, `z ≤ 6`, `|[Q,Q]| ≥ 49`, `B/Z` as `V₀`, conjugates of `B` under `h ∉ M` span `Q` and meet in `Z`, Lemma `key` as "no normal abelian `K`, `Z ≤ K ≤ Q`, `|K| = 7^7`") ⇒ `False` via `class2_linear`. **`Config.m2_7`** (Lemma `m2`, group form `|[Q,Q]| ≥ 49`, via F1 + `minimality7` + `b ↦ [x,b]`), `withG` (any `h ∉ M` may replace `g`; `Q`, `Z(Q)` unchanged), **`Config.class2_n7`** (minimal configuration, `Z(Q) ≤ B`, class ≤ 2, `Q/Z` of exponent 7 ⇒ `False`), **`class2_n7_b`** (case (b): exponent hypothesis discharged by `top_layers7`). Axioms: standard + the two disclosed native checks (through `class2_linear`). **n = 7 reduction/assembly (Base/Group/Reduction7):** `coatom_normal_index` (maximal subgroups of finite p-groups are normal of index p, via Mathlib's nilpotent normalizer condition), `exists_minimal`, **`K7.Grp.n7_of_noMinConfig : NoMinConfig7 → AssertionA 7 7 ∧ AssertionB 7 7`** (least counterexample by strong induction on `|P|`; configuration from a maximal subgroup; minimal configuration; `ZinB7`) — standard axioms only; **`noMinConfig7_of : Class2Step7 → VelemStep7 → NoMinConfig7`** and **`n7_of_steps`**. So the n = 7 half of the Main Theorem is now reduced, formally, to exactly two named Props: `Class2Step7` (Props n7class5/4/3: a minimal configuration with `Z(Q) ≤ B` has `[Q,Q] ≤ Z(Q)`) and `VelemStep7` (Lemma `Velem`, case (a): then `x^7 ∈ Z(Q)` on `Q`). **Velem, first steps (Base/Group/Velem):** `Config.exists_A` (F1: normal abelian `A`, `Z < A ≤ Q`, `|A:Z| = 7`), **`card_ZQ_le5`** (`|Z(Q)| ≤ 7^5`, the paper's `z = 6 ⇒ r = 1` step), **`ZQ_not_cyclic`** (Step 1 of `Velem`: class ≤ 2 ⇒ `Z(Q)` not cyclic, via `cyclic7`). Plan for the exponent part (not formalized): in class 2 with p = 7 odd, `(xy)^n = x^n y^n [y,x]^{n(n-1)/2}`, so `x ↦ x^7 Z` is a hom `Q → Q/Z`; with `7^e = exp(Q/Z)`, `e ≥ 2`, the preimage `Ã` of `R = 7^{e-1}V` is normal, abelian (`[x^{7^{e-1}}, y^{7^{e-1}}] = [x,y]^{7^{2e-2}}`, `[x,y]^{7^e} = 1`), `⊄ Z`, and `[Ã,Q] ≤ Y := Z^{7^{e-1}}` is non-cyclic by `cyclic7`; then `|Z| = |Z[7^{e-1}]|·|Y| ≥ |Ω₁(Y)|² ≥ 7^4` needs "a non-cyclic finite abelian p-group has `|Ω₁| ≥ p²`" (not in Mathlib in this form); the remaining bullets (rank `R ≥ 2`, `z = 5`, the three `z = 4` subcases) follow the paper. **Todo (all done 2026-12-06):** ~~`VelemStep7`~~, ~~`Class2Step7`~~, ~~the n = 6 chain~~, ~~final assembly of `Kourovka.MainTheorem`~~. |
| 3 | classes 3–5 for n=7 (Props n7class5/4/3; uses 1e) | **done**: `class5_7`, `class4_7`, `class3_7`/`class3Step7` (2026-12-06); n = 7 assembled as `K7.Grp.n7` |
| 4 | n=6 chain: Prop A (class-two replacement), Prop B, classes ≤2/3/4 | **done** (2026-12-06), via minimal configurations with n = 6 — see "n = 6" below |
| 5 | assembly | **done**: `K7.Grp.n6`, `Kourovka.mainTheorem` |

## n = 6 — PROVED 2026-12-06 (roadmap as planned, all items done)
Result: `K7.Grp.n6 : AssertionA 7 6 ∧ AssertionB 7 6` and `Kourovka.mainTheorem`. Files
(`Base/Group/N6/`): `Config6` (`Q_card6`, `L4_card6`, `top_layers6`, `adm_le_Q6`, `minimality6`,
`cyclic6`, `T1_6`, `ZinB6`, `ZQ_eq_L6`, `card_ZQ6`, `exists_minimal_n`), `Class5_6` (`class5_6`,
class ≤ 4, minimality not needed), `Class4_6` (`class4_6`, minimality not needed), `Class3_6`
(`class3_6`), `Class2_6` (`m2_6`, `velem6`, `class2_n6`, `class2_n6_b`), `Main6` (`noMinConfig6`,
`S6_all`, `n6`, `Kourovka.mainTheorem`). Shared code changed: `class2_bridge` now takes `n ≤ 7`,
`z < n`, `|B| = 7^n` (n = 7 caller updated); `Config.Bi_eq_map/sub_Bi/sub_per/sub_pairs`
(Base/Group/Class3) generalised from `Config P e 7` to `Config P e n`.
**Paper check (n = 6):** no gap or error found, but note the formal proof does **not** follow the
paper's n = 6 sections: Proposition A, Proposition B in the form `L₄ ≤ Z(Q)`, Lemma `class2`, the
block-7 lemma, the GCL quadratic-form argument (F5/F6) and the class-three ternary-cubic argument
are not formalized; they are bypassed by running the n = 7 machinery (minimal configurations,
`ZinB`, Corollary `cyclic`, Lemma X1, §9 linear core with Lemma key) with n = 6. So the paper's
own n = 6 proofs are not machine-checked; the theorem they prove is.
Build note: `lakefile.toml` now sets `allowNonModules = true`. Without it, Lake (v4.37.0-rc2)
re-logged its "imports `Mathlib` … module system" warning along every import path and stored it
in the `.trace` files, which doubled per import level (Class3.trace 243 MB, the next N6 module
~1 GB, then a Lake stack overflow). The option only silences that warning; it does not change
elaboration. Old large traces in `.lake/` are harmless and disappear on rebuild.

Route: **the n = 7 machinery, run with n = 6** (minimal configurations), instead of the paper's
minimal-counterexample + Proposition A route. Everything the paper's n = 6 sections use is either
available in that machinery or becomes shorter there:
* Counterexample of least order (strong induction on `|P|`, as `S7_of_noMinConfig`); a maximal
  subgroup `M` gives a `Config P e 6`; pick a *minimal* configuration and apply `ZinB` (needs only
  `|Z(Q)| ≤ 7^6`, true as `|Z(Q)| ≤ 7^5`). Hypothesis `hno6`: no normal admissible subgroup of
  order `7^6` (paper's (eq 31)).
* **Top layers (§3.3, Lemma 33):** the abstract `top_layers` applies verbatim (its hypotheses
  `|L₄| ≤ 7^6`, `|Q| ≥ 7^7`, no abelian normal `K ≤ Q` of order `7^7` follow from `hno6`:
  `|L₄| ≤ 7^5`; `Q ≠ B` since `B` is not normal; (F1) inside `K`). Then `minimality`, Corollary
  `cyclic`, `T1` (with `k = 5`) and `ZinB` in configuration form, as for n = 7 (file
  `Base/Group/N6/Config6.lean`).
* **Prop B (class ≤ 4):** as `class5_7`: (F2) + `leftComm_mem` + `label_choice` + `chain4` give
  `7^4·|Z| ≤ |γ₄Z|`; `γ₃Z` abelian admissible normal, so `|γ₃Z| ≤ 7^5`, and `γ₃Z > γ₄Z` forces
  `|Z| = 1`, contradiction (no Corollary `cyclic` needed).
* **Class 4:** as `class4_7`: `|γ₃Z| ≤ 7^5`, `≠ 7^5` (Lemma 61 via `T1`), so `|γ₃Z : Z| ≤ 7^3`
  (`Z ≠ 1`); `le_of_triple` (Frattini quotient + `conic_mem`) gives `γ₃Z ≤ B`, so `≤ L₇ = Z`.
* **Class 3:** as `class3_7`: Frattini section gives `|D : Z| ≥ 7^3`, so `|Z| ≤ 49`; `C = γ₃`
  non-cyclic (Corollary `cyclic`), so `C = Z ≅ C₇²`, `D^7 ≤ Z`; numerics `z = 2, s = 3, s_B = 2,
  c = 2`, `t ≥ 2` from the minimality count; `C3.case_X12` (Lemma X1, codimension one, `(2,3)`)
  closes. This replaces the paper's ternary-cubic/secant argument (§5) by the already formalized
  uniform coordinates.
* **Class ≤ 2:** `class2_bridge` generalised to `|B| = 7^n` (n ≤ 7, `z < n`): it calls
  `class2_linear` with `z' = z + 7 − n`, so for n = 6 the type-(L) branch needs `m = z + 1`, which
  is still handled (`typeL_closes_gen`), and the Jordan-types lemma is used with `z' = z + 1`. Lemma
  `m2` (`|[Q,Q]| ≥ 49`) as `m2_7`. Case (a) needs `Q/Z` of exponent 7: as `velemStep7` up to
  `|Z| ≥ 7^4`, `|A : Z| ≥ 49`, so `|A| ≥ 7^6` — contradicting `|A| ≤ 7^5` directly.
  So **Proposition A is not formalized as such**; its role (class ≤ 2) is played by the §9 linear
  core with Lemma key. No new native checks expected.
* **Assembly:** `n6 : AssertionA 7 6 ∧ AssertionB 7 6`; `Kourovka.mainTheorem : MainTheorem`.

Mathlib inventory (checked): available — `lowerCentralSeries`, `nilpotencyClass`, commutator
subgroups, `IsPGroup` (center nontrivial, fixed-point congruence), Sylow, Chevalley–Warning
(`char_dvd_card_solutions`), `Representation.subrepresentation/quotient`, `Tuple.sortDesc`.
Missing — Jordan normal form (now proved here, nilpotent case), regular p-groups / Hall's
theory (F3: needed for "elements of order p form a subgroup" in class < 7), F2 (generation of
γ_c modulo γ_{c+1} by left-normed commutators of generators), decomposable bivectors (F6),
Plücker coordinates. Layers 2b–4 are a long-term project (est. many weeks); F3 alone is a
substantial formalization.

### How the interpolation lemma is proved without Plücker coordinates (Base/Interp)
The paper's Step 4 argues with Plücker coordinates over k(t). The formal proof replaces this with a
degeneration ("Borel fixed point") argument done with plain matrices over `F[X]`:
1. `exists_tri_basis`: a basis in which every `ρ g` is unitriangular (F1 iterated).
2. Among isotropic `r`-subspaces pick one, `U`, whose echelon basis (`exists_echelon`, rows vanishing
   after strictly increasing pivots `p`) has the least bitmask `bm p = Σ 2^(p i)`.
3. For a generator `s` with condition (ii), `A(t) = Σ_{u≤6} binom(t,u) (s-1)^u` (unitriangular over
   `F[X]`), `R = A·B`. Step 2 (`step2`): every row pair of `R` is isotropic (degree ≤ 6 by (ii), seven
   roots `t = 0..6`).
4. `degenerate` (Base/Interp/Degenerate): row-reduce `R` over `F[X]` until the leading-coefficient rows
   are independent (`exists_reduced`, preserving all `r×r` minors up to a unit). If all row degrees are
   0, `R(1) = sU ⊆ U`. Otherwise the leading-coefficient rows `L` span an isotropic `r`-subspace whose
   minors at pivot sets of bitmask ≥ `bm p` vanish (top-coefficient lemma `coeff_det_of_le` + echelon
   minors `det_eq_zero_of_bm_gt`); its own pivot minor is nonzero (`det_pivot_ne_zero`), so its pivots
   have smaller bitmask — contradicting minimality.
5. Invariance under `S` passes to `closure S = G` (inverses via injective ⇒ surjective on `U`).

## Lemma `Velem` (case (a)) — PROVED 2026-12-05 (Base/Group/AbP, Base/Group/Velem7)
`K7.Grp.velemStep7 : VelemStep7`, standard axioms only. Supporting results (Base/Group/AbP, finite
abelian `p`-groups, written from scratch since Mathlib lacks them in this form): `frattini_ab`
(`H·G^p = G ⇒ H = G`), `exists_gen` (`|Ω₁(G)| ≤ p^k ⇒ G` is `k`-generated, via
`|G : G^p| = |ker(x ↦ x^p)|`), `isCyclic_of_card_ker_le`, **`le_card_ker_of_not_cyclic`** (a
non-cyclic finite abelian `p`-group has `≥ p²` elements of order dividing `p`).
The proof follows the paper's set-up (`N = 7^{e-1}`, `e ≥ 2` least with `x^{7^e} ∈ Z` on `Q`;
`A = ⟨x^N : x ∈ Q⟩Z` abelian, normal, not central; `[A,Q] ≤ Z^N` non-cyclic by Corollary
`cyclic`), but closes the case analysis (paper's bullets on `ρ`, `z = 5`, `z = 4`) by a shorter
equivalent route: (1) `|Z| = |ker(z↦z^N)|·|Z^N| ≥ 49·49` (`Ω₁(Z^N) ≤ ker`); (2) `|A : Z| ≥ 49`
(if `A = ⟨x₀^N⟩Z` then every `x^N` commutes with `x₀`, so `[x, x₀^N] = [x^N, x₀] = 1`, `x₀^N ∈ Z`
— this is the paper's "rank `ρ ≥ 2`" bullet); (3) (eq n7) `|A| ≤ 7^6`, so `|A| = 7^6`, `|Z| = 7^4`;
(4) Lemma `T1`: `C_Q(A) = A`, and every `w` with `w^7 ∈ Z` centralises `A` (`[x^N,w] = [x,w^N]`),
so `Ω₁(Q/Z) ≤ A/Z` has order `49` and `Q/Z` is 2-generated (`exists_gen`); (5) then `[Q,Q]`,
hence `[A,Q]`, is cyclic (`comm_le_zpowers`): contradiction. No gap found in the paper's proof;
the formal route avoids `F1`-subgroup choices in the `z = 5`/`z = 4` bullets.
`K7.Grp.n7_of_class2 : Class2Step7 → AssertionA 7 7 ∧ AssertionB 7 7` (+ the two native axioms of
`class2_linear`).

## Proposition n7class5 — PROVED 2026-12-05 (Base/Group/Class5)
`K7.Grp.class5_7`: for a minimal configuration (n = 7, either case) with `Z(Q) ≤ B`,
`Q.lowerCentralSeries 4 = ⊥` (class `≤ 4`). Standard axioms only. Follows the paper: (F2)
(`lcs_le_closure_leftComm`) + `leftComm_mem` (a left-normed commutator of elements of
`B_{i_1},…,B_{i_n}` is `1` or lies in `B_J`, `|J| = n`); a `t ∈ B_J ∩ γ₄`, `|J| = 4`, not
centralising some `B_{j'}`; the label choice `label_choice` (Lemma `gamma` + midpoint argument,
one finite statement over all `𝒩 ⊆ ZMod 7`, proved by `decide +kernel` — kernel reduction, no
`native_decide`, no extra axiom); the chain `chain4` (strict chain detected by centralisers of
`b_{r_k}`) gives `7^4·|Z| ≤ |γ₄Z|`; Step 2 as in the paper (`γ₃Z` abelian, `|γ₃Z| ≤ 7^6`,
`γ₃Z > γ₄Z`, so `|Z| = 7`; Corollary `cyclic` for `γ₄Z`). The paper's `A_{-1} = L₄ ∩ Z(Q)` is
replaced by `Z` (as the paper says for this proposition). No gap found.

## Proposition n7class4 — PROVED 2026-12-05 (Base/Group/Class4)
`K7.Grp.class4_7`: minimal configuration, `Z(Q) ≤ B`, `γ₅ = 1` ⇒ `γ₄ = 1`. Standard axioms only.
Lemma 61 (`|γ₃Z| ≠ 7^6`, via `T1_7` and `[γ₂,γ₃] ≤ γ₅`), `Z` non-cyclic (Corollary `cyclic`), so
`|A : Z| ≤ 7^3` for `A = γ₃Z`, as in the paper. The paper's §6.2–6.3 (Frattini quotient `S̄`,
orbit of `S̄₀` of size 7, `dim S̄_i ≤ 1` impossible, the two cases of the conic lemma) is
replaced by one uniform lemma, **`conic_mem`**: if `(u − 1)^3 = 0` on an `F_7`-space and
`u^a x, u^b x, u^c x ∈ W` for distinct `a, b, c < 7`, then `x ∈ W` (`u^m x = x + m·Nx +
C(m,2)·N²x`; `conic_solve`, a `decide +kernel` fact equivalent to the conic determinant).
`le_of_triple` applies it on the Frattini quotient `E = A/(Z·A^7)` (`|E| ≤ 7^3`, `u` = conjugation
by `g⁻¹`, `(u−1)^3 = 0` from `u^{|P|} = 1` via Frobenius + Cayley–Hamilton, `nil3`), with `W` the
image of `A ∩ B`: every triple-intersection generator of `A` (from (F2) + `leftComm_mem`) lies in
`W`, so `A ≤ (A∩B)·Z·A^7` and, by Frattini (`frattini_ab`), `A ≤ B`, hence `A ≤ ⋂B_i = Z`,
`γ₄ = 1`. This is a strengthening of the paper's argument (it shows directly that every
triple-intersection element lies in all `S̄_i`), not a correction: no gap found in §6.2–6.3 or in
Prop n7class4. Also `Class3Step7`, `class2Step7_of_class3`, `n7_of_class3` (Base/Group/Class4).

## Proposition n7class3 — PROVED 2026-12-06 (Base/Class3Lin, Base/Group/Class3)
`K7.Grp.class3_7` (minimal configuration, `Z(Q) ≤ B`, `γ₄ = 1` ⇒ `γ₃ = 1`), `class3Step7 : Class3Step7`,
and the final **`K7.Grp.n7 : AssertionA 7 7 ∧ AssertionB 7 7`**. No new native checks (uses the
existing X1/X2/X3/orbitplanes checks). Route (uniform where the paper splits cases):
* **Linear part (Base/Class3Lin, namespace `K7.C3`).** Abstract data: `θ : G → Hom(S, C)` additive,
  `β : G × G → S` biadditive alternating, Jacobi `θx(β(y,z)) + θy(β(z,x)) + θz(β(x,y)) = 0`,
  equivariance under an automorphism `τ` (unipotent `u_S`, `u_C`), `β` spanning `S`, `G = ⨆ τ^i(H₀)`,
  `H₀` isotropic, `θ(H₀)` killing `S₀`. `descend_X` descends to the span `U = ⨆ θ(τ^i H₀)`.
  `case_X12` treats **all codimension-one cases** (`s_B = s − 1`: (2,3), (3,3) with `c = 2, 3`,
  (2,4)/`s_B = 3`) at once: with `N = u_S^{-1} − 1`, `ℓ₀` the functional with kernel `S₀`, the
  coordinates `κ = (ℓ₀ ∘ N^k)_{k<d}` identify `S` (pairwise-intersection generation excludes
  `d ≤ 2`); `d = 3` lands in Lemma X1, `d = 4` in Lemma X2. For `c = 2` in Lemma X1 the radical
  lemma `radical` (a `θ`-symmetric `σ` vanishes when `θ` is rich on a 2-dim `Γ`) replaces the
  paper's plane-cubic / secant-line argument; **no plane-cubic geometry is formalized**, and the
  binary/ternary cubic arguments of (2,4)/`s_B = 3` are likewise replaced by Lemma X2.
  `case_X3` is (2,4)/`s_B = 2` via `lemma_orbitplanes` + `lemma_X3`. `middle`: a proper
  `u_S`-periodic `S₀` whose translates' pairwise intersections span `S` has 7 distinct translates
  and `dim S₀ ≥ 2`.
* **Group part (Base/Group/Class3).** `Sec` (a section `A/N`, `A` abelian normal of exponent 7 mod
  `N`, as an `F₇`-space with the conjugation action), `C3Data` (`Q, Z, D = γ₂Z, C = γ₃`), `θ`, `β`,
  Jacobi from Hall–Witt (`hall_witt`, `C3Data.jacobi`), `θ_τ`, `β_τ`, `β_span`.
  `Config.sub_pairs` ((F2) + `leftComm_mem` at length 2). **Elementarity, uniformly for cases
  (a)/(b):** the middle layer is first run on the Frattini section `D/(Z·D^7)` (`frattini_P`: if
  `D ≤ B` mod `Z·D^7` then `D ≤ B`, then `D ≤ L₇ = Z`), giving `|D : Z| ≥ 7³`, so `|C| ≤ |Z| ≤ 7³`;
  `C` non-cyclic ⇒ `|Ω₁(C)| ≥ 49` ⇒ `C^7` cyclic ⇒ (Cor. `cyclic` on `Z·D^7`, `[Z D^7, Q] ≤ C^7`)
  `D^7 ≤ Z` ⇒ `C^7 = 1`. Counting via `minimality7` (`t ≥ s − s_B + 1`) and, when `|D| = 7^6`,
  `T1_7` (`C_Q(D) = D`: exact `t = 7 − z − s_B`, and the radical property `θx = 0 ⇒ β(x,·) = 0`).
* Paper check: **no gap or error found** in §5's n7class3 argument; the formal route differs
  (uniform coordinates instead of the plane-cubic and binary/ternary-cubic case analysis, and the
  Frattini-section bootstrap for elementarity), and confirms the proposition as stated.

## Trust base / axioms
* No `sorry` in anything listed as PROVED. No new `axiom`s.
* `native_decide` is used (disclosed) for the large finite computations. Its result is trusted via
  the axiom `Lean.ofReduceBool` (i.e. trust in the Lean compiler and in native code).  The checked
  code is in the library `KChk` (plain Lean, no Mathlib), compiled to native code
  (`precompileModules = true`) and loaded by Lake into the elaborator.
* Untrusted generators (Gaussian elimination, enumeration of invariant subspaces, RREF keys) only
  *propose* data; every proposal is re-verified by checker functions whose soundness is proved in
  Mathlib-based modules (`Base/LinAlg`, `Base/Inv`, `Base/LemN`).  Thus the only trusted
  computation is "the checker returned `true`".

## Modules
| module | content | status |
|---|---|---|
| `KChk/Core.lean` | F_7 list vectors, Gauss–Jordan (untrusted), kernel certificates + checker | code |
| `KChk/Inv.lean` | enumeration of D-invariant subspaces (untrusted) + level checker | code |
| `KChk/LemN.lean` | equivariant-form system, isotropy rows, class keys, Lemma N checker | code |
| `KChk/Types40.lean` | the 40 types; `fullCheck` | code |
| `Base/LinAlg.lean` | semantics `ev`, spans, pivot membership (iff), kernel-certificate soundness `ker_sound` | PROVED |
| `Base/Inv.lean` | nilpotent Jordan operator `jnil`, hyperplane lemma, `levels_complete`, `card_invariant` | PROVED |
| `Base/LemN.lean` | coefficient vector of abstract β solves the system; isotropy ⇔ rows; counting mod 7; `lemmaN_of_check` | PROVED |
| `Base/LemmaN40.lean` | `lemma_N` for all 40 types (native_decide, ~11 min build) | PROVED (native) |
| `Base/TypeL.lean` | `typeL_closes`: invariant isotropic r-subspace exists for any 7-group | PROVED (uses lemma_N) |
| `KChk/Types.lean` | partitions, conditions (I)/(K)/(E), `typeCheck`, `allTypesCheck` | code |
| `Base/TypesLemma.lean` | `typeCheck_sound` (PROVED), `allTypesCheck_true` (native_decide), `jordan_types` | PROVED (native) |
| `Base/SmallLemmas.lean` | label lemma, conic determinant (`decide`), fixed-point lemma (Mathlib) | PROVED |
| `Base/Statement.lean` | `AssertionA/B`, `MainTheorem` (statement; proved in N6/Main6); `assertionA_one`, `assertionB_one` | statement + PROVED sanity checks |
| `Base/JordanForm.lean`, `JordanStd`, `JordanTools` | Jordan normal form of nilpotent/unipotent operators | PROVED |
| `Base/TypeLGen.lean` | type-(L) step without Jordan-form hypothesis | PROVED (native via lemma_N) |
| `Base/Greedy.lean`, `Base/Vanishing.lean` | F1, greedy, invariant flags, vanishing, propagation | PROVED |
| `Base/Class2.lean` | `class2_core` (§9 linear core, interpolation as hypothesis) | PROVED |
| `Base/Interp/{Minors,Reduce,Degenerate,Pivots,Step2,Assembly}.lean` | interpolation lemma; `class2_linear` | PROVED |
| `KChk/Jac.lean`, `Base/Jac.lean` | Jacobi-system checker + soundness (`jac_sound`, `jac_sound_tw`) | PROVED |
| `Base/Hyper.lean` | hyperplanes as kernels of normalized functionals; kernel-certificate ⇔ span | PROVED |
| `Base/X12.lean`, `Base/X12Native.lean` | configuration lemma `jac_config(_tw)`; Lemmas X1, X2 | PROVED (native) |
| `KChk/Orbit.lean` | flat matrices, plane normal form, plane certificates, `orbitCheck`, `x3Check` | code |
| `Base/MatL.lean`, `Base/Planes.lean` | semantics of flat matrices; plane normal form `plane_normal` | PROVED |
| `Base/Orbit.lean` | `GoodPlane`, `plane_cert_sound`, `orbit_sound`, `good_map`, `orbit_unipotent_of` | PROVED |
| `Base/X3.lean`, `Base/X3Native.lean` | equivariance transport, `lemma_X3_of`; native `lemma_orbitplanes`, `lemma_X3` | PROVED (native) |
| `Base/Group/Config.lean` | `Config`, `B_i`, `Q`, derived hypotheses; `top_layers7`, `minimality7`, `cyclic7`, `T1_7`, `ZinB7`, `ZQ_eq_L7` | PROVED |
| `Base/Group/Class2Lin.lean`, `Class2N7.lean` | class-two setting, `class2_bridge`, `m2_7`, `class2_n7`, `class2_n7_b` | PROVED (native via class2_linear) |
| `Base/Group/Reduction7.lean` | `NoMinConfig7`, `Class2Step7`, `VelemStep7`, `n7_of_noMinConfig`, `n7_of_steps` | PROVED (reduction) |
| `Base/Group/Velem.lean` | `exists_A`, `card_ZQ_le5`, `ZQ_not_cyclic` | PROVED |
| `Base/Group/AbP.lean` | finite abelian p-groups: Frattini, generator count, `Ω₁` of non-cyclic | PROVED |
| `Base/Group/Velem7.lean` | class-two commutator calculus, `velemStep7`, `n7_of_class2` | PROVED |
| `Base/Group/Class5.lean` | Prop n7class5 (`class5_7`), `leftComm_mem`, `label_choice`, `chain4` | PROVED |
| `Base/Group/Class4.lean` | `conic_mem`, `nil3`, `le_of_triple`, Prop n7class4 (`class4_7`), `Class3Step7`, `n7_of_class3` | PROVED |
| `Base/Class3Lin.lean` | `K7.C3`: `descend_X`, `radical`, `jordan2/3`, `case_X12`, `case_X3`, `middle` | PROVED (native via X1–X3) |
| `Base/Group/Class3.lean` | `Sec`, `C3Data`, Hall–Witt Jacobi, `sub_pairs`, `frattini_P`, Prop n7class3 (`class3_7`, `class3Step7`), **`n7`** | PROVED (native via X1–X3, class2_linear) |
| `Base/Group/N6/Config6.lean` | n = 6 configurations: top layers, minimality, cyclic, T1, ZinB | PROVED |
| `Base/Group/N6/Class5_6.lean`, `Class4_6.lean`, `Class3_6.lean` | n = 6: class ≤ 4, class 4, class 3 | PROVED (class 3: native via X1/X2) |
| `Base/Group/N6/Class2_6.lean` | n = 6: `m2_6`, `velem6`, `class2_n6(_b)` | PROVED (native via class2_linear) |
| `Base/Group/N6/Main6.lean` | `noMinConfig6`, `n6`, **`Kourovka.mainTheorem`** | PROVED (native, 6 checks) |
| `Base/Axioms.lean` | `#print axioms` audit | — |

## Axiom audit (`lake env lean Base/Axioms.lean`, last run 2026-12-06)
| theorem | axioms |
|---|---|
| `K7.lemmaN_of_check`, `K7.typeCheck_sound` | propext, Classical.choice, Quot.sound |
| `K7.lemma_N`, `K7.typeL_closes` | + `K7.fullCheck_types40._native.native_decide.ax_1_1` |
| `K7.jordan_types` | + `K7.allTypesCheck_true._native.native_decide.ax_1_1` |
| `Kourovka.label_lemma`, `conic_det`, `assertionA_one`, `assertionB_one` | propext, Classical.choice, Quot.sound |
| `K7.exists_jchains`, `exists_jordan`, `greedy`, `exists_fixed_ne_zero`, `exists_flag`, `vanishing`, `propagation`, `K7.Interp.interpolation` | propext, Classical.choice, Quot.sound |
| `K7.typeL_unconditional` | + `fullCheck_types40` native axiom |
| `K7.class2_core`, `K7.class2_linear` | + both native axioms (`fullCheck_types40`, `allTypesCheck_true`) |
| `K7.lemma_X1` / `K7.lemma_X2` | + `x1Check_true` / `x2Check_true` native axiom |
| `K7.orbit_sound`, `K7.lemma_X3_of` (checks as hypotheses) | propext, Classical.choice, Quot.sound |
| `K7.lemma_orbitplanes` | + `orbitCheck_true` native axiom |
| `K7.C3.descend_X`, `radical`, `middle`, `K7.Grp.C3Data.jacobi`, `Config.sub_pairs`, `frattini_P` (2026-12-06) | propext, Classical.choice, Quot.sound |
| `K7.C3.case_X12` / `K7.C3.case_X3` | + `x1Check_true`, `x2Check_true` / + `orbitCheck_true`, `x3Check_true` |
| `K7.Grp.class3_7`, `class3Step7` | + the four X/orbit native axioms |
| **`K7.Grp.n7`** (AssertionA 7 7 ∧ AssertionB 7 7) | + all six native axioms (`allTypesCheck_true`, `fullCheck_types40`, `orbitCheck_true`, `x1Check_true`, `x2Check_true`, `x3Check_true`); no `sorry`, no new axioms |
| `K7.lemma_X3` | + `orbitCheck_true`, `x3Check_true` native axioms |
| `K7.Grp.Config.*` (`top_layers7`, `minimality7`, `cyclic7`, `T1_7`, `ZinB7`, `ZQ_eq_L7`, `m2_7`) | propext, Classical.choice, Quot.sound |
| `K7.Grp.class2_bridge`, `Config.class2_n7`, `class2_n7_b`, `noMinConfig7_of`, `n7_of_steps` | + both native axioms (`fullCheck_types40`, `allTypesCheck_true`) |
| `K7.Grp.n7_of_noMinConfig`, `Config.card_ZQ_le5`, `Config.ZQ_not_cyclic` | propext, Classical.choice, Quot.sound |
| `K7.Grp.le_card_ker_of_not_cyclic`, `exists_gen`, **`velemStep7`** | propext, Classical.choice, Quot.sound |
| `K7.Grp.label_choice` (`decide +kernel`), `chain4`, **`class5_7`** | propext, Classical.choice, Quot.sound |
| `K7.Grp.conic_solve` (`decide +kernel`), `conic_mem`, `le_of_triple`, **`class4_7`**, `class2Step7_of_class3` | propext, Classical.choice, Quot.sound |
| `K7.Grp.n7_of_class3` | + both native axioms (`fullCheck_types40`, `allTypesCheck_true`) |
| `K7.Grp.n7_of_class2` | + both native axioms (`fullCheck_types40`, `allTypesCheck_true`) |
| `K7.Grp.Config.top_layers6`, `minimality6`, `cyclic6`, `T1_6`, `ZinB6`, `K7.Grp.class5_6`, `class4_6`, `Config.m2_6`, `velem6` (2026-12-06) | propext, Classical.choice, Quot.sound |
| `K7.Grp.class3_6` | + `x1Check_true`, `x2Check_true` |
| `K7.Grp.class2_bridge`, `Config.class2_n6`, `class2_n6_b` | + `allTypesCheck_true`, `fullCheck_types40` |
| **`K7.Grp.n6`** (AssertionA 7 6 ∧ AssertionB 7 6), `noMinConfig6` | + `allTypesCheck_true`, `fullCheck_types40`, `x1Check_true`, `x2Check_true` |
| **`Kourovka.mainTheorem`** (`Kourovka.MainTheorem`) | + all six native axioms; no `sorry`, no `sorryAx`, no user axioms |

In this toolchain (Lean v4.37.0-rc2) `native_decide` records its trust as an auxiliary axiom
`<thm>._native.native_decide.ax_1_1` (the statement "this compiled Bool computation returned
`true`"), in place of the older `Lean.ofReduceBool`. These two are the only non-standard axioms;
they are exactly the disclosed `native_decide` uses. No `sorry`, `admit` or user `axiom` anywhere
in `Base/`, `KChk/` (checked by grep).

Build times (8-core NUC, native): `Base.LemmaN40` ≈ 4.5 min, `Base.TypesLemma` ≈ 12.5 min,
`Base.X12Native` ≈ 7 s, `Base.X3Native` ≈ 10.5 min (orbit check + X3 check).
Note: Lake evaluates closed `Bool` constants of precompiled modules at plugin load, so the
top-level checks take a `Unit` argument (`allTypesCheck ()`).

## (F3) — replaced by (F3′), PROVED (2026-12-05)
The paper uses (F3) only in case (b), for `Q = B_0 ⋯ B_6` (class `≤ 5`, each `B_i` elementary
abelian and normal in `Q`), to conclude that `Q` has exponent 7. Formalized instead of Hall's
theory: `K7.Grp.exponent_seven` — if `Q` has class `≤ 6` (`Q.lowerCentralSeries 6 = ⊥`) and
`B_i ≤ Q` (`i ∈ s`, finite) are abelian of exponent 7 and normalised by `Q`, then
`⨆_{i∈s} B_i` has exponent 7. Proof (`pow_seven_mul`): for `a ∈ A = B_j`, `r^7 = 1`,
`(a r)^7 = ∏_{i<7} σ^i(a)` (`σ` = conjugation by `r` on the abelian `A`); in `End(A)`,
`Σ_{i<7} σ^i = (σ−1)^6 + 7(σ − 2σ² + 3σ³ − 2σ⁴ + σ⁵)` (a polynomial identity over ℤ), the multiple
of 7 dies on `A`, and `(σ−1)^6 a` is the iterated commutator `⁅r,⁅r,…,a⁆⁆ ∈ γ₇(Q) = 1`.
Induction over the factors via `(a r)(a' r') = a (r a' r⁻¹) · r r'`. Because the `B_i` are
abelian, no Hall–Petrescu formula is needed. (Earlier hypotheses `hadm` in `minimality` /
`centralizer_eq_self` can now be discharged with this.)

## Paper issues found
None. Every count in Table N (e, |I|, forced, class sizes) was reproduced exactly by the
independent Lean generator for all 40 types, and the Jordan-types lemma holds exactly as stated
(every joint type in range is (I), (K), (E), or among the listed 40 with m = z).
Formalization notes (not errors): the Jordan-form reduction is now formalized (layer 1a), so the
earlier assumption `ρV h = jordanUnip lam` is gone. The interpolation lemma (Lemma `interp`) was
proved by a degeneration argument instead of the paper's Plücker-coordinate argument; no gap was
found in the paper's Steps 1–3, and the formal proof confirms the lemma as stated (with condition
(ii) as formalized in `K7.CondII`).
Layer 1e (2026-12-05): Lemmas orbitplanes, X1, X2, X3 confirmed as stated. The counts in the paper
were reproduced by the Lean generator (`#eval`, not part of the proof): 1029 good planes for `J₄`,
3 representatives, 2400 X3 configurations, of which 21 have a nonzero solution (image a line in
each). What is *proved* about orbits is only what the paper uses: every good plane of `J₄` is
`g·R_k` with `g` in the centraliser and `R_k` one of the 3 representatives (the formal statement
does not assert that the 3 orbits are distinct or that there are exactly 1029 planes). In
`lemma_X3`, `u` acts by `φ ↦ u_C^i φ u_S^{6i}`, i.e. `u_S^{-1} = u_S^6` (valid as `J₄^7 = 1` in
characteristic 7); downstream use must supply this identification.
