# Blueprint: Remark 3 of `VPFP-rev1.tex` (L295-323), identification with a prescribed smooth solution

Statements: `harness/blueprint/lean/Remark3.lean` (namespace `VPFPChaos.Remark3`, `sorry` proofs). Nothing of this is in
the library; `LIMIT.md` section 0 item 5 records that uniqueness is proved in the class `IsProbSolution` only.
Everything is for both geometries; on the torus there are no spatial cut-offs, on the whole space a cut-off `chi_L`
is removed at fixed `R` (R3.16). Lemma size target: at most 150 lines each; the estimates are given per lemma.

## 0. What is claimed, and what the TeX sketch leaves open

TeX L295-297: "identification with a prescribed smooth probability solution `h` as in [FW, Thm 1.3], with local `L^1`
initial trace". L172-176 (intro): Theorem 1 "recovers the convergence assertion of [FW, Thm 1.3]". The hypotheses of
[FW] are not in the TeX; the only thing that can be proved from the TeX is the statement below.

**Class of `h`** (`IsSmoothProbSolution I T fIn h`, repair 1): `h` is `C^infty` on `(0,T) x Omega-phase-space`,
`h >= 0`, periodic in `x` on the torus, `int_Omega h(t) = 1`, solves the equation with `E[h] = K * rho_h` (equation asked
for a.e. `z`: `E[h]` is only locally integrable), and `h_t -> f_in` in `L^1(Omega cap {|z| <= R})` for every `R`.
No decay in `v` and no bound on `h` is assumed (that is the point of the Remark). Smoothness is used only to make
the chain rule and integrations by parts legitimate for compactly supported tests.

**Conclusion** (`remark3`): there are `T1 > 0` and `C_E`, depending only on `(I, alpha, M_alpha, Lambda)`, such that for
every `f_in` of the class and every such `h` (on `(0,T)`), for `0 < t < T`, `t <= T1`: `h_t <= Lambda'` for every
`Lambda' in (0,Lambda]` with `f_in <= Lambda'` (this is `h = u` with `u = h ^ ||f_in||_inf`), `int |v|^10 h_t <= C_E`, `|E[h]| <= C_E`;
and for `T' < T`, `T' <= T1`, every `IsProbSolution I T' fIn f E` has `f_t = h_t dz` on `(0,T']`
("reducing `T`, uniqueness gives `h = f`"). `remark3_forward` is the intro sentence: Theorem 1(d) holds with `f = h`.

**Gaps of the sketch, repaired here (T11 of `AUDIT-FINAL.md`, plan imprecision I8)**

1. *The class of `h` was not defined* (above). The trace hypothesis is local `L^1`; the Remark needs the *global* `L^1`
   trace to start the Riccati inequality and for narrow continuity at `0`. It follows from local `L^1` plus equal unit
   masses (`trace_L1`, 12 lines on paper: `int_{B^c}|h-f| <= int_{B^c}h + int_{B^c}f = 2 int_{B^c} f + (int_B f - int_B h)`).
2. *`||j||_1`*. The TeX writes `R^4 ||j||_1` and then `<= m_R (1+m_R)` without stating `||j||_1 <= 1+m_R`. It holds:
   `|v|^9 <= 1 + |v|^10`, so `||j||_1 <= int q + int |v|^10 q <= 1 + m_R`. Then
   `m_R R^{-10} R^4 (1+m_R) <= m_R (1+m_R)` for `R >= 1`. (Both terms need `h-q >= 0` and `int(h-q) <= R^{-10} m_R`.)
3. *Unit mass of `h` is used* in the second expression of `m_R`: `int(R^10 - |v|^10)_+ u = R^10 int q - int |v|^10 q` only uses `q`, but
   `R^10 - R^10 int q = R^10 int (h - q)` needs `int h = 1`, and `h - q >= 0` needs `u <= h`. (`mR_bounds`.)
4. *The differential inequality is an integral inequality* on `(0,T)`: `m_R` is only continuous, not differentiable, and
   the equation is only known on `(0,T)`. So `m_R(t) <= m_R(s) + int_s^t rate` for `0 < s < t < T` (`mR_integral_ineq`),
   then the Riccati comparison on `(s,t)` and `s -> 0` using `mR_initial`. No pointwise `m_R'` is used.
5. *Where the test function lives.* The test is `chi(x) Phi_n(R^10 - |v|^10)`: smooth, compactly supported in `v`
   (`Phi_n = 0` on `s <= 0`) and, in the whole space, in `x`: it is an `IsPhaseTest`. The spatial cut-off term is
   `<= R^11 ||grad chi_L||_inf int u <= C R^11 / L -> 0` at fixed `R` (this is "removing spatial cut-offs at fixed `R`"; the
   bounds that justify it are exactly `mR_bounds` and `field_sup_bound`, which make every integral in the limit `L -> infty`
   absolutely convergent). On the torus `chi = 1`.
6. *The smooth approximations.* `Theta_n` concave smooth with `|Theta_n(r) - min(r,Lambda)| <= 1/(n+1)` (`trunc_approx`),
   `Phi_n` smooth convex with `Phi_n = 0` on `s <= 0`, `0 <= Phi_n' <= 1`, `|Phi_n(s) - s_+| <= 1/(n+1)` (`phi_approx`). Both
   limits are uniform in `z`, and all integrands have a fixed integrable majorant (`chi` has compact support in `x`,
   `Phi_n` in `v`).
7. *The common short interval*. `m_R(0+) <= int |v|^10 f_in <= C_alpha M_alpha` for all `R` (`moment10_le`), so the Riccati bound
   gives `1 + m_R(t) <= 2(1 + C_alpha M_alpha)` for `t <= 1/(2 C (1 + C_alpha M_alpha))`, uniformly in `R >= 2`; `C` depends only
   on `(I, Lambda)` (`mR_rate_bound`). `T1` is the minimum of this time, of `T0` of `limit_equation_part` (which is `<= 1`),
   and of the `T` of the known uniqueness time.
8. *`R -> infty`.* Fix `t`. `m_R(t) <= B` for all `R >= 2` gives (i) `R^10 int(h - q_R) <= B`, so `int(h - q_R) <= B R^{-10} -> 0`;
   (ii) `int |v|^10 q_R <= B` for all `R`, and `q_R = u 1_{|v|<R} increases to u` as `R -> infty` (a sequence `R = n`), so `int |v|^10 u <= B` by monotone convergence;
   (iii) `int(h - u) = lim int (h - q_R) = 0` (monotone convergence again, `0 <= h - q_R`), with `u <= h` this gives `h = u` a.e., hence everywhere by continuity of `h(t)`
   (both sides continuous in `z`). (`limit_R`.)
9. *`E[h]` bounded* is `field_sup_bound` applied to `q = h_t` itself (mass `1`, `h_t <= Lambda`, tenth moment `<= B`).
10. *The last sentence of the TeX* ("Reducing `T` accordingly, uniqueness gives `h = f`") is: `Efield` is a bounded Borel
   field, `hFam` is narrowly continuous, solves the weak equation down to `t = 0` (`weak_form_zero`), and its field is
   `canonicalField` (`Efield_identified`), so it is an `IsProbSolution` on `[0,T']` (`smooth_isProbSolution`); then
   `prob_solution_unique` (Limit/EquationPart.lean) with `T' <= T1 <= 1` applies. No new uniqueness argument.

## 1. Library inputs (all in the library)

| used for | theorem (file) |
|---|---|
| kernel bounds `|K| <= C d^{-2}` | `kernel_bounds` (Limit/Kernel.lean) |
| local integral of `d^{-s}`, `s < 3` | `integral_dper_rpow_near`, `integral_truncPow_whole/torus` (Limit/Kernel.lean) |
| `kconv`, `fieldOf`, `rhoOf` definitions; Hölder for the convolution | `kconv_bound`, `kconv_near_bound` (Limit/Field.lean) (proof patterns for `field_sup_bound`, `kernel_test_bound`) |
| `E[h] = canonicalField` for a density | `canonicalField_eq` (Limit/Field.lean) |
| measurability of the field | `kernel_measurable`, `measurable_fieldOf_joint` (Limit/*) |
| periodicity of `fieldOf` | `fieldOf_periodic` (Limit/Field.lean) |
| global `L^1`-norm of data in `B` | `data_normB_le` (Limit/Norms.lean), `normB` finiteness for `prob_solution_unique` |
| uniqueness in `IsProbSolution` | `prob_solution_unique` (via `prob_solution_nonlinear`, `prob_solution_is_B`, `nonlinear_unique_B`) (Limit/EquationPart.lean) |
| time `T0 <= 1` | `limit_equation_part` (Limit/EquationPart.lean) |

Mathlib names to check by `#check` before use: `MeasureTheory.lintegral_lintegral_swap`, `lintegral_mul_le_Lp_mul_Lq`, `integral_prod`, `tendsto_integral_of_dominated_convergence`,
`intervalIntegral.integral_hasDerivAt_right`, `ContDiff.iteratedDeriv`, `intervalIntegral.integral_deriv_eq_sub`.

## 2. Lemma decomposition (with the estimated size)

Part 0, definitions (about 40 lines, in the statement file): `hDens`, `hFam`, `Efield`, `IsSmoothProbSolution`, `phiR`, `qTr`,
`jTr`, `mR`, `mRate`.

**R3.1 `trace_L1`** (60). From local `L^1` convergence and masses. Split `Omega` into `|z| <= R` and its complement.

**R3.2 `field_basic`** (120): (a) `fieldOf I h t` is locally integrable for `0 < t < T`, `||E||_{L^1(B)} <= C_B` independently of
`t`: Tonelli, `int_B |K(x-y)| dx <= C_B` uniformly in `y` (`integral_dper_rpow_near` with `s = 2`, plus the far bound), unit mass of
`h t`. (b) `Efield I T h` is Borel on `R x Pos`: `h` continuous on `(0,T) x Phase` gives `rhoOf (h t)` measurable in `(t,x)` (Tonelli,
`Measurable.lintegral_prod_right'`); then the convolution as `integral` of a jointly measurable integrand (`MeasureTheory.StronglyMeasurable.integral_prod_right`,
as for `measurable_fieldOf_joint`); on the `{ integrable }` set use `measurableSet_integrable`... (set where the integral is junk is Borel,
`Measurable.integrable_prod_right'` style lemma as in `measurable_fieldOf_joint`).

**R3.3 `field_tonelli`** (40). `int_cell |K * rho| j <= int rho(y) int |K(x-y)| j(x) dx dy` (`lintegral_lintegral_swap`, `enorm_integral_le_lintegral_enorm`).

**R3.4 `kernel_test_bound`** (80). Split `{d(x-y) < r}` and `{d >= r}`: near part `<= ||j||_inf int_{d<r} |K| <= C r ||j||_inf` by
`kernel_bounds` and `integral_dper_rpow_near` (`s = 2`); far part `|K| <= C r^{-2}`, giving `C r^{-2} ||j||_1`. Same technique as
`kconv_near_bound`/`kconv_bound` (the Hölder there is replaced by sup/`L^1`).

**R3.5 `rho_L13_bound`** (90). `rho_q(x) = int q dv <= int_{|v|<s} Lambda + s^{-10} int |v|^10 q <= (4 pi/3) Lambda s^3 + s^{-10} M(x)`;
choose `s^{13} = M(x)/Lambda`: `rho_q(x) <= C Lambda^{10/13} M(x)^{3/13}`; raise to `13/3`, integrate (Tonelli): `int rho^{13/3} <= C Lambda^{10/3} int M`.
Pointwise optimisation: `Real.rpow` algebra; `M(x) = 0` separately (then `rho_q(x) = 0` a.e.).

**R3.6 `field_sup_bound`** (130). `|E[q](x)| <= int_{d<1/2}|K(x-y)| rho(y) + far`. Near: Hölder `(13/10, 13/3)` (`lintegral_mul_le_Lp_mul_Lq`),
`int_{d<1/2} |K|^{13/10} <= C` (`integral_dper_rpow_near`, `s = 13/5 < 3`), and `R3.5`. Far: `|K| <= C` and mass `<= 1`. Absolute
convergence at every `x` is part of the statement (needed to use `kconv` as an honest integral, no junk value).

**R3.7 `concave_chain`** (60). `d/dt Theta(h) = Theta'(h) d_t h`, `grad_x`, `grad_v` by the chain rule, `Delta_v Theta(h) = Theta'(h) Delta_v h + Theta''(h)|grad_v h|^2`
(`gradient_comp`/`fderiv_comp`, `Laplacian` lemmas: `Laplacian.laplacian` of a composition — check in Mathlib or prove by `ContDiff` second
derivative and `Matrix.trace`; if not available, **repair**: write the Laplacian as `sum_i deriv_i deriv_i` as in `Limit/Gauss.lean`'s conventions; budget +40).

**R3.8 integrations by parts** `ibp_x`, `ibp_v_grad`, `ibp_v_lap` (60 each, 3 lemmas): Fubini with compact support
(`integral_mul_deriv_eq_deriv_mul` componentwise, `integral_prod`); `ibp_x` on the torus uses periodicity, i.e. the cell as a fundamental domain
(`box_isAddFundamentalDomain` in Limit/Kernel.lean, `MeasureTheory.IsAddFundamentalDomain.integral_eq_integral_of_forall_fundamentalInterior`-style translation invariance). 
The `x`-integral of a derivative of a periodic function vanishes by `intervalIntegral.integral_deriv_eq_sub` plus the periodicity.

**R3.9 `ibp_pdeOp`** (90). Combine R3.8 with `ibp_v_grad` for the `E`-term (`E` locally integrable, only used as a constant in `v`: `E` depends on `x` only, so Fubini in `v` first).

**R3.10 `weak_eq_pos`** (110). `t -> int Psi h_t` is `C^1` on `(0,T)` (differentiation under the integral on a compact support, `hasDerivAt_integral_of_dominated_loc_of_deriv_le`),
derivative `= int Psi d_t h = int Psi (-v grad_x h - E grad_v h + sigma Delta_v h)` (the equation, a.e. `z`) `= int h pdeOp Psi` by R3.9. Fundamental theorem of
calculus on `[s,t]`. `E`-term integrable in time by R3.2(a).

**R3.11 `weak_super_time`** (120). Same with `Theta(h)` (R3.7): the extra term `-sigma Theta''(h) |grad_v h|^2 >= 0` times `Psi >= 0`, so
`d/dt int Psi Theta(h) >= int Theta(h) pdeOp Psi`. Reuse the differentiation lemma from R3.10 (factor it: `deriv_under_integral`, 60 lines, shared).

**R3.12 approximations** `trunc_approx` (80), `phi_approx` (90): mollify `min(r, Lambda)` and `s_+` with a 1-D `ContDiffBump`-convolution (`ContDiff` of `convolution`,
`HasCompactSupport.contDiff_convolution_left`), convexity/concavity by Jensen, `Phi_n = 0` on `s <= 0` by taking the mollifier supported on `[0, 1/(n+1)]` and shifting; bounds `|Theta_n - min| <= 1/(n+1)`.

**R3.13 `pdeOp_lower`** (120). Pointwise computation for `Psi(z) = chi(x) Phi(R^10 - |v|^10)`:
`grad_v Psi = -10 chi Phi' |v|^8 v`, `Delta_v Psi = chi (Phi'' 100 |v|^18 - Phi' 110 |v|^8)` with `Delta |v|^10 = 110 |v|^8` and `Phi'' >= 0`; `v . grad_x Psi >= - R^11 |grad chi|` on `|v| < R`.
Hence `pdeOp E Psi >= -(1_{|v|<R})(R^11 |grad chi| + 10 |E| |v|^9 + 110 sigma |v|^8)`. (`|v|^10 = (|v|^2)^5` is smooth: use `ContDiff` of `Real.rpow`/natural powers of `inner_self`.)

**R3.14 `mR_bounds`** (100). Elementary facts, items 3 above. `0 <= m_R <= R^10`: since `0 <= int Phi u <= R^10 int u <= R^10`.

**R3.15 `mR_integral_ineq`** (150). Combine R3.11 (`Theta = Theta_n`), R3.13, `Phi_n`, cut-off `chi_L` (whole space), let `n -> infty` (dominated convergence,
R3.12 uniform bounds), then `L -> infty` (R3.2, R3.6 supply the integrability of `|E| j`; the cut-off term `<= C R^11/L`). Needs the time integrability of
`mRate` (finite by R3.17).

**R3.16 `mR_rate_bound`** (140). `mRate <= 10(int |E[q]| j + int |E[h-q]| j) + 110 sigma int (1+|v|^10) q`. (i) `int |E[q]| j <= ||E[q]||_inf ||j||_1`, by R3.6 with `J = m_R`
(`R3.14`) and `||j||_1 <= 1 + m_R`; (ii) `int |E[h-q]| j <= int(h-q)(R^{-2} C ||j||_inf + R^4 C ||j||_1)` by R3.3, R3.4 with `r = R^{-2}` (`R >= 2` gives `r <= 1/2`), `||j||_inf <= (pi/3) Lambda R^12`
(integrate `|v|^9` on `|v| < R`), `int(h-q) <= R^{-10} m_R`. Total `<= C (1+m)^{3/13}(1+m) + C m (1+m) <= C' (1+m)^2`.

**R3.17 continuity and initial value** `mR_continuousOn` (90, Scheffé: `h_s -> h_t` pointwise on `(0,T)`, equal masses give `L^1`; `|min(h,Lambda)-min(h',Lambda)| <= |h-h'|`), `mR_initial` (60, `trace_L1`), `moment10_le` (40, `|v|^10 <= C_alpha exp(alpha |v|^2)`, `poly_le_exp` in Limit/Norms.lean).

**R3.18 `riccati_bound`** (80). Real analysis. Put `y = 1+m`, `M = 1+M0`. Letting `s -> 0` in the integral inequality (`m(s) -> m0 <= M0`, monotone convergence for the integral)
gives `y(t) <= M + C int_0^t y^2` on `(0,T)`. Continuity argument: let `t* = sup {t < T : y <= 2M on (0,t)}`; if `t* < 1/(4CM)` then `y(t*) = 2M` by continuity, but
`y(t*) <= M + 4 C M^2 t* < 2M`; contradiction. So `y <= 2M` for `t <= 1/(4CM)`. (The comparison `y' = C y^2` would give the time `1/(2CM)`; the statement uses the
cruder `1/(4CM)`, which is all that is needed and has a short Lean proof by `IsClosed`/`IsOpen` on `Ioc`; use `ContinuousOn` + `IsPreconnected`
or `le_of_forall_...`; a bounded `m` (`m <= R^10`) makes `int y^2` finite.)

**R3.19 `limit_R`** (110). Item 8: monotone convergence along `R = n -> infty`; `h = u` a.e. then everywhere by continuity (both `h` smooth).

**R3.20 `field_bounded_of`** (60). `q := h_t`: apply R3.6 with `J = B`.

**R3.21 `weak_form_zero`** (140). For `Psi` a test function, `t in (0,T']`: `int Psi h_t - int Psi h_s = int_s^t int h pdeOp Psi` (R3.10), let `s -> 0`: LHS by `trace_L1`
(`Psi` bounded); the right: `int h_tau pdeOp(Efield) Psi` bounded by `C (||pdeOp Psi||_inf)`, using `|E| <= CE` and compact support of `pdeOp Psi`, so dominated
convergence in `s`. Then `IntervalIntegrable` at `0`.

**R3.22 `hFam_basic`** (120) and **`Efield_identified`** (70): `canonicalField_eq` for `t > 0` (needs `h t` measurable, integrable, nonneg: smooth, unit mass), narrow continuity as in R3.17 (Scheffé), at `0` by `trace_L1` and `|phi| <= C`.

**R3.23 `smooth_isProbSolution`** (60). Assemble the structure `IsProbSolution`: `isProbabilityMeasure`, `carried`, `initial`, `narrowContinuous` from `hFam_basic`; `fieldBounded`, `fieldBorel` from
`Efield_identified`, `field_basic`; `fieldIdentified` from `Efield_identified` (the integrability `Integrable (K(x-.)) (marginalX (hFam t))`: `K * rho` converges absolutely at every `x`, by R3.6 for `q = h_t`); `weakForm` from `weak_form_zero`.

**R3.24 `remark3`** (130). `T1 := min (T0 of limit_equation_part) (Riccati time) (and 1)`. Fix `fIn`, `h`. For `R >= 2`, `0 < s < t < T`, `t <= T1`: R3.15, R3.16 give the Riccati
inequality with `m_R(0+) <= C_alpha M_alpha`; R3.18 gives `m_R(t) <= B := 2(1+C_alpha M_alpha) - 1` for all `R`; R3.19: `h <= Lambda'`, tenth moment `<= B`; R3.20: `|E[h]| <= CE`;
R3.23: `IsProbSolution`; uniqueness by `prob_solution_unique` (`hfin` from `data_normB_le`, `hT : T' in (0,1]`). The "for every `Lambda' <= Lambda` with `f_in <= Lambda'`" clause is the same run with `Lambda'` in place of `Lambda`
(`C(Lambda')` monotone in `Lambda'`: choose the constants of R3.5-R3.6, R3.16 monotone).

**R3.25 `remark3_forward`** (60). From `remark3` and `limit_equation_part`/`exists_prob_solution`: let `f` be a probability solution of Theorem 1(a) on `[0,T']` (exists: `exists_prob_solution`); `remark3` gives `f_t = h_t dz`
on `(0,T']` and `f_0 = f_in` (`IsProbSolution.initial`), i.e. `f = hFam`; Theorem 1(d) (`vpfp_main` part `.2.2.2.2.2`, or `forward_part_of` with the `T0` of the main theorem; take `T1` also `<= T` of the main
theorem) gives the conclusion with `f` and so with `hFam`. The number of initial measures: `μ N` with `HasBoundedEntropy fIn μ`.

## 3. The forward equation for `k = o(N^{1/3})`

`ForwardRangePart`/`ForwardRangeStatement`/`forward_range_part_of` in `Remark3.lean`. It is **not** frozen and not in the note's statements; it is the
note's L189-190 claim for the forward solutions. Proof: literally `forward_part_of` (Forward/Part.lean, 36 lines) with `EntropyRangeStatement` in place of
`EntropyCaseStatement` and `hEP f E hf W hW μ hprob hsym hent k hk hko` (no `.2`) in place of `(…).2 k hk hko`; the rest (`solution_data`, `exists_isWienerMeasure`, `forward_dominate`,
`forward_contraction`) is unchanged. About 40 lines. It is conditional (as `entropy_range_part_of`) on the path bound.

## Correction 2026-12-24

`trace_L1` and `mR_initial` need the hypothesis `0 < T`: for `T = 0` the class only prescribes the local trace, and mass escaping to infinity in `x` is a counterexample (haikuC28). The two theorems of the Remark do not change; for `T = 0` they are vacuous.

## Correction (2026-12-24): `pdeOp_lower` needs `0 ≤ R`

For `R < 0` the indicator `‖v‖ < R` is empty while `R^10 > 0`, and the inequality fails (counterexample of haikuC28: `R = -1`, `E = 0`,
`χ'(x) = (1 + sin x₁)/2`, `v = (-1/2,0,0)`). Hypothesis `0 ≤ R` added; the unused argument `χ : ℝ → ℝ` removed. The only use is with `R ≥ 2`. No claim of the paper is concerned.

## Correction (2026-12-24): brackets in `mRate`

`∫⁻ x, f x + K` is parsed as `∫⁻ (f + K)`: the diffusion term of `mRate` was inside the integral over the cell, so `mRate = ⊤` on the whole space and `mR_rate_bound` was false there. Now
`10 * (∫⁻ |E| j) + 110 σ (∫⁻ |v|^8 q)`, as in the paper (L307-308). Found by haikuC28. No theorem proved before used `mRate`.
