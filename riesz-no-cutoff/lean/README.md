# Part B: Lean formalisation of `Coulomb-subcritical-rev1.tex`

The library `RieszChaos` formalises the earlier manuscript of Part B,
[`Coulomb-subcritical-rev1.tex`](../Coulomb-subcritical-rev1.tex) (Lean 4.37.0, Mathlib v4.37.0). It uses the library of
Part A by a relative path. The newer manuscript `Riesz.tex` is **not** covered.

All theorems, lemmas, corollaries and propositions of the manuscript are proved, except for one sentence of `lem:micro` on
locality in time (difference 2 below). The library has no `sorry`, and the
theorems below use only the axioms `propext`, `Classical.choice` and `Quot.sound`. [`Challenge.lean`](Challenge.lean) imports
only Mathlib and repeats the definitions and the 52 statements below, so that they can be read without the library.

| Lean name (namespace `RieszChaos`) | Library file (line) | TeX label (lines) | Line in `Challenge.lean` |
|---|---|---|---|
| `theorem_main` | `Main/TheoremMain.lean` (317) | `theo:main` (140–156) | 5251 |
| `theorem_main_hilbertSchmidt` | `Main/TheoremMain.lean` (144) | `theo:main` (140–156) | 5187 |
| `theorem_main_tv` | `Main/TheoremMain.lean` (191) | `theo:main` (140–156) | 5196 |
| `theorem_main_dichotomy` | `Main/TheoremMain.lean` (263) | `theo:main` (140–156) | 5224 |
| `theorem_main_contiguity` | `Main/TheoremMain.lean` (227) | `theo:main` (140–156) | 5210 |
| `remark_timeShift` | `Main/TheoremMain.lean` (1032) | remark after theo:main (158–166) | 5426 |
| `remark_gaussianWellDefined` | `Main/TheoremMain.lean` (865) | remark after theo:main (158–166) | 5393 |
| `theorem_process` | `Main/TheoremProcess.lean` (328) | `theo:process` (196–209) | 5058 |
| `theorem_overlap` | `Main/TheoremOverlap.lean` (74) | `theo:overlap` (225–233) | 5485 |
| `lemma_micro_subcritical` | `Estimates/Micro.lean` (22) | `lem:micro` (396–417) | 3339 |
| `lemma_micro_coulomb` | `Estimates/Micro.lean` (46) | `lem:micro` (396–417) | 3359 |
| `lemma_micro_symbol` | `Estimates/Micro.lean` (67) | `lem:micro` (396–417) | 3379 |
| `micro_symbol_flat` | `Variants/MaxwellLayer.lean` (24) | `lem:micro` (396–417) | 6009 |
| `lemma_schatten` | `Estimates/Schatten.lean` (36) | `lem:schatten` (475–482) | 3478 |
| `lemma_backward` | `Estimates/Backward.lean` (166) | `lem:backward` (507–521) | 1320 |
| `lemma_mid` | `Estimates/Mid.lean` (24) | `lem:mid` (1001–1028) | 3432 |
| `lemma_sign` | `Estimates/Sign.lean` (24) | `lem:sign` (1707–1724) | 3512 |
| `remark_limits_subcritical` | `Estimates/LimitsRemark.lean` (23) | `rem:limits` (2018–2035) | 1355 |
| `remark_limits_coulomb` | `Estimates/LimitsRemark.lean` (52) | `rem:limits` (2018–2035) | 1367 |
| `corollary_zero` | `Variants/ZeroDensity.lean` (102) | `cor:zero` (2045–2056) | 6104 |
| `corollary_zero_tv` | `Variants/ZeroDensity.lean` (44) | `cor:zero` (2045–2056) | 6053 |
| `corollary_zero_contiguity` | `Variants/ZeroDensity.lean` (55) | `cor:zero` (2045–2056) | 6063 |
| `corollary_zero_process` | `Variants/ZeroDensity.lean` (63) | `cor:zero` (2045–2056) | 6070 |
| `corollary_zero_overlap` | `Variants/ZeroDensity.lean` (77) | `cor:zero` (2045–2056) | 6083 |
| `corollary_zero_subcritical` | `Variants/ZeroDensity.lean` (82) | `cor:zero` (2045–2056) | 6087 |
| `maxwell_layer` | `Variants/MaxwellLayer.lean` (48) | `eq:maxwell` (2154–2233) | 6025 |
| `maxwell_layer_convergence` | `Variants/MaxwellLayer.lean` (59) | `eq:maxwell` (2154–2233) | 6035 |
| `concentration_criterion` | `Variants/Concentration.lean` (16) | concentration (2234–2272) | 5832 |
| `concentration_weak_chaos` | `Variants/Concentration.lean` (25) | concentration (2234–2272) | 5840 |
| `theorem_pathloss` | `Loss/PathLoss.lean` (123) | `theo:pathloss` (2294–2319) | 4858 |
| `theorem_pathloss_gaussian` | `Loss/PathLoss.lean` (81) | `theo:pathloss` (2294–2319) | 4819 |
| `theorem_pathloss_mixture` | `Loss/PathLoss.lean` (104) | `theo:pathloss` (2294–2319) | 4841 |
| `pathloss_maximum_necessary` | `ProofsB/VarCor/VarCorPath.lean` (41) | `theo:pathloss` (2294–2319) | 5661 |
| `pathloss_tv_necessary` | `ProofsB/VarCor/VarCorPath.lean` (61) | `theo:pathloss` (2294–2319) | 5672 |
| `lemma_tubes` | `Loss/Tubes.lean` (37) | `lem:tubes` (2325–2335) | 4904 |
| `theorem_fixed_finite` | `Information/Fixed.lean` (43) | `theo:fixed` (2492–2512, 2748–2751) | 4565 |
| `theorem_fixed_distribution` | `Information/Fixed.lean` (59) | `theo:fixed` (2492–2512, 2748–2751) | 4580 |
| `theorem_fixed_prescribed` | `Information/ReferenceChoice.lean` (53) | `theo:fixed` (2492–2512, 2748–2751) | 4607 |
| `fixed_finite_tv` | `ProofsB/VarCor/VarCorFixed.lean` (68) | `theo:fixed` (2492–2512, 2748–2751) | 5639 |
| `theorem_fixed_affinity_modulus` | `Information/Fixed.lean` (24) | `theo:fixed` (2492–2512, 2748–2751) | 4547 |
| `lemma_posterior` | `Information/Posterior.lean` (258) | `lem:posterior` (2528–2545) | 4360 |
| `corollary_short` | `Information/ShortDense.lean` (37) | `cor:short` (2767–2773) | 4643 |
| `corollary_short_choice` | `Information/ReferenceChoice.lean` (16) | `cor:short` (2767–2773) | 4599 |
| `corollary_dense` | `Information/ShortDense.lean` (77) | `cor:dense` (2793–2807) | 4682 |
| `corollary_dense_law` | `ProofsB/VarCor/VarCorDenseMain.lean` (27) | `cor:dense` (2793–2807) | 5534 |
| `corollary_dense_law_data` | `ProofsB/DenseData/DenseLawData.lean` (21) | `cor:dense` (2793–2807) | 5558 |
| `dense_data_exists` | `ProofsB/DenseData/DexMain.lean` (86) | `cor:dense` (2793–2807) | 5509 |
| `theorem_variant_tv` | `Information/VariantPower.lean` (35) | `prop:variant` (2899–2911) | 4725 |
| `theorem_variant_finite` | `Information/VariantPower.lean` (67) | `prop:variant` (2899–2911) | 4756 |
| `theorem_variant_supercritical` | `Information/VariantPower.lean` (93) | `prop:variant` (2899–2911) | 4781 |
| `theorem_soft` | `Soft/TheoremSoft.lean` (71) | `theo:soft` (3020–3045) | 5781 |
| `soft_full_law_iff` | `ProofsB/VarCor/VarCorSoft.lean` (153) | `theo:soft` (3020–3045) | 5801 |

`theorem_main` is the conjunction of its four parts, `corollary_zero` of its subcritical and Coulomb parts.

## Conventions

- `Phase` is `ℝ³ × ℝ³` with points `z = (x, v)`, `Config N` the space of `N` particles, `coulombOmega = 19/400` the exponent `ω`
  of `theo:overlap`, `maxSubcriticalAlpha = 1927/1000` the largest exponent of `theo:main`.
- Solutions are given on the slightly longer interval `[0, T+1]` (`profileTimeInterval T`), as in the manuscript. The data of
  `theo:fixed`, `cor:short` and `cor:dense` are given on `[0, T]`.
- Smooth means `ContDiff ℝ (⊤ : ℕ∞)`, not analytic.
- The conclusions hold for every family of particle flows (`IsRieszParticleFlow`) defined outside collisions.

## Differences from the manuscript

1. **General symbols in `lem:micro`.** `lemma_micro_symbol` assumes that the score `∇ log f` is bounded (`BaseProfile`). The
   manuscript also allows it to grow polynomially, as the higher derivatives may. That case is `micro_symbol_flat`, for every
   flat profile; `ProofsB.psj_flat` shows that a positive solution is flat if all derivatives of `log f` of positive order
   have polynomial growth. The section on Maxwellian velocities uses it. The symbols and their phase derivatives are assumed
   to be jointly continuous in time and phase.
2. **Locality in time in `lem:micro`.** The sentence "only the values up to time `s+N^(-2ω)` are used" describes the
   construction. The library does not prove it: the last clause of `lemma_micro_symbol` has no content, since the corrections
   are chosen there after the profile and the symbol. Nothing else in the library uses that clause.
3. **Time-shifted assertions.** The remark after `theo:main` gives no proof; the library supplies one.
4. **Constants.** Some constants of the manuscript are existential in Lean. The proof of `lem:sign` uses a simplified
   accounting of the powers of `N`, with the same conclusion.
5. **`eq:maxwell`.** The bound for general symbols is made uniform in the family of symbols by a uniform boundedness
   (gliding hump) argument instead of the locality in time.
6. **`cor:short`.** `corollary_short` assumes convergence for both reference laws `Q_t`; `corollary_short_choice` for one of them.
7. The hypotheses are collected in structures (`BaseProfile`, `StrongProfile`, `FlatProfile`, `MaxwellProfile`, `SoftSetup`, …).
   Their fields are the assumptions of the manuscript, with integrability and measurability made explicit.

## Not covered

- Comments without a proof in the manuscript, apart from those in the table.
- The new manuscript `Riesz.tex`.

## How to check

In this directory, after building Part A and this library with `lake build RieszChaos` (about 7,000 modules):

```bash
scripts/audit.sh
```

The script rejects forbidden words in the sources, compiles `Challenge.lean`, compares each of its statements with the library
(`scripts/CompareStatements.lean`; terms are compared up to auxiliary proofs, and otherwise by definitional equality), scans all
compiled modules of Parts A and B for `axiom`, `opaque` and `sorryAx` (`scripts/Scan.lean`), and prints the axioms of each
theorem. It ends with `audit passed`.

The work was done by several teams of AI agents. `harness/` contains the plan, the log and the reports.
