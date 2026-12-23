# Referee audit of the open statements (2026-12-23)

Scope: every `sorry` statement of `python3 harness/scripts/sorry_table.py` except `int_R_small` and
`fluct_correction` (19 theorems). Paper: `../Coulomb-cutoff-rev3.tex`. For each theorem:
(a) truth as stated, (b) fidelity to the paper, (c) proof route (<= 8 lines), difficulty L/M/H.
Paths are relative to `CoulombCutoff/`; `file:line` are checked against the current tree.

Summary of verdicts: 18 OK, 1 STATEMENT_ISSUE (`trajectory_cluster_events`), 0 UNSURE.
Cross-cutting observations (not statement issues):
* `hNegPairing_fluctElement` lives in `Infra/Fluct/Sobolev.lean`, but the Fourier inversion it needs
  (`phaseFourier_inversion_re`, `integral_eq_phaseFourier_integral`, template
  `hNegPairing_linFluctElement`) is in `Long/S7Fluct/PairingIdentity.lean`, which imports Sobolev
  transitively (via `ConvergenceAux -> Shear`). Nobody uses `hNegPairing_fluctElement`, so the
  cheapest repair is to move the theorem (same statement) into a new file after `PairingIdentity`.
* `pathMeasurableSpace` (Remark9.lean) is only `borel _`; there is no `BorelSpace` instance. Proofs
  need `haveI : BorelSpace C(Set.Icc 0 T, Phase) := ⟨rfl⟩` to get `Continuous.measurable`.
* `Measure.map refPath` (vlasovPathLaw) is `0` if `refPath` is not `AEMeasurable`; it is
  continuous (Lipschitz in `z` uniformly in `t`, `vp_bounds_long` flow_bounds), so the
  statements are not junk, but the proof must establish measurability first.
* `deltaBeta β > 0` on `[1/2, 14/25]` is not in the project (needed by `fewEntries_*`,
  `visits_order_at_67_120`); `δ_β >= (0.54 - 0.125)/3` since `α_β <= 0.1241`.

---------------------------------------------------------------------------------------------------

## fournierGuillin_W1 (Infra/Fluct/FournierGuillin.lean:55)
Verdict: OK. Difficulty: H.
(a) True. `wasserstein1` is a sup over bounded 1-Lipschitz `g` (nonempty: `g = 0`), so it is `>= 0`
and `ofReal` of a possibly negative difference is harmless. For `q > 1` the first moment is finite,
so no infinite distance occurs, and the bounded-Lipschitz sup equals `W_1` (Kantorovich-Rubinstein
by truncation), hence FG applies verbatim. Max norm vs Euclidean: `‖z‖_inf <= ‖z‖_2 <= sqrt 6 ‖z‖_inf`,
the 1-Lipschitz classes are nested the right way, only `C` changes. `Integrand Z ↦ W1(emp Z, μ)` is a
sup of continuous functions of `Z` (each `(1/N)∑ g(Z_i)` is continuous), hence lower semicontinuous
and measurable; anyway `∫⁻` is a lower integral and the bound is on it, so nothing to check.
`M_q = 0` (`μ = δ_0`): both sides 0. `N = 1`: `E W1 <= 2 M_1 <= 2 M_q^{1/q}`, consistent with the RHS.
`(∫ ‖z‖^q)^(1/q)` is a rpow of a nonnegative number, `N^(-(1/6))`, `N^(-((q-1)/q))` with `N >= 1`.
Quantifiers: `C` depends on `q` only, chosen before `μ`, `N`: matches FG (`C = C(p,d,q)`).
`Measure.pi` needs `SigmaFinite μ`: probability measure. Exceptional exponent `d/(d-p) = 6/5`: correct.
(b) Faithful to FG Thm 1 (p = 1 < d/2 = 3, `E W_p^p <= C M_q^{p/q}(N^{-p/d} + N^{-(q-p)/q})`).
Not weaker (the extra `q = 6/5` is excluded in FG too).
(c) No Mathlib: write the proof in the dual form, which suits the definition. For a bounded 1-Lip `g`
and nested dyadic partitions `P_l` of `[-2^n, 2^n)^6` into cells of side `2^{-l}`: telescoping
`∫ g d(μ_N - μ) <= ∑_l 2^{-l} ∑_{F∈P_l} |μ_N(F) - μ(F)| + (tail beyond radius 2^n)`, uniformly in `g`
(this is the easy direction for the sup-definition: no transport plan needed). Then
`E|μ_N(F) - μ(F)| <= min(2μ(F), sqrt(μ(F)/N))` from independence under `Measure.pi`
(`ProbabilityMeasure`, variance of a sum of independent indicators: `IndepFun.variance_sum`,
`iIndepFun_pi` in Mathlib `Probability/Moments/Variance.lean:482`, `Probability/Independence`),
Cauchy-Schwarz over `<= 2^{6l}` cells, and the shell moments `μ(|z| > 2^m) <= M_q 2^{-mq}`.
Sum the series (geometric in `l` for `p < d/2`, split at `2^{6l} ~ N`). Hardest step: the multiscale
bookkeeping of the cells and shells (constants uniform in `q`, the case `q ~ 6/5` giving the log),
about 400-600 lines; none of it exists in the project (grep `dyadic`: nothing).

## hNegPairing_fluctElement (Infra/Fluct/Sobolev.lean:67)
Verdict: OK. Difficulty: M (L once the import issue is solved).
(a) True. For `r > 3` `fluctFourier` is bounded by `N^{1/2}(1 + ‖f_t‖_1)` (the `‖f_t‖_1` is finite by
`hfi`; no mass-one hypothesis needed) and `(1 + |ξ|²)^{-r}` is integrable on `ℝ⁶`, so the `MemLp`
branch of `fluctElement` is taken. `volume ≪ hNegWeight r` (positive density) so the Lp representative
is a.e. equal. `N = 0`: both sides 0 (`0^{-1/2} = 0` in `Real.rpow`). Fourier inversion with the
project convention gives `(2π)^{-6}∫ e^{-i<ξ,z_i>} conj φ̂ dξ = φ(z_i)` and against `f_t dz` by Fubini;
`fluctPairing = N^{-1/2} fluctSum` is `N^{-1/2}∑(φ(z_i) - ∫φ f_t)` with `∫φ dμ_t = ∫ φ f_t` since
`f_t >= 0` (`hf0`). `φ` real is used (`conj φ̂`).
(b) Matches paper L310-311 (the pairing `<Z_N(t), φ>`). Not weaker.
(c) Copy of the proof of `hNegPairing_linFluctElement` (Long/S7Fluct/PairingIdentity.lean:464):
`hac : volume ≪ hNegWeight r` + `hmem.coeFn_toLp` to replace `u` by `fluctFourier`; then
`integral_eq_phaseFourier_integral` (PairingIdentity.lean:284) for the two finite measures
`dirac (Z i)` and `vlasovMeasure f t` (finite: `hfi`); sum over `i`, collect `N^{-1/2}`.
Memberships: `integrable_phaseFourier` (PairingIdentity.lean:71) for the `L¹` of `φ̂`.
Hardest step: only the import cycle (see above); `phaseFourier_inversion_re` (l.105) is already proved.
Message sent to haiku2.

## bias_bound (Long/S1Intro/Bias.lean:33)
Verdict: OK. Difficulty: M.
(a) True given `Zn_sub_Yn_bound`. `IsC2Bounded Λ φ` includes `k = 0`, so `‖φ‖_inf <= Λ`, `Λ >= 0`, and
`Λ = 0` forces `φ = 0` (trivial). LHS: `marginalLaw ... 1` is the law of `Z_0(t)`; `φ` bounded measurable
so the integral is not junk; `∫ φ f_t` Bochner, `f_t` integrable of mass one. `ν > 0`, `C` chosen before
`f, N, Kε, Φ, t, Λ, φ`, linear in `Λ`: as in the paper (`≲_ν ‖φ‖_{C_b^2}`).
(b) Faithful to eq:bias (L330-337) and its proof (L2250-2253). Not weaker (`sup_t` becomes `∀ t`).
(c) Take `κ := min(1e-5, ν)/2`, `ϕ`, `Cg` as in `long_main_of_pieces` (Vacuum.lean:559-570); `b` from
`exists_adjointFamily` (Long/S7Fluct/Adjoint.lean:72) for `ζ = φ/Λ`; by exchangeability
(`law_exchangeable`, Infra/Probability/Entropy.lean:178) `E fluctPairing(Φ_t Z₀) = sqrt N (∫φ F^{(1)} - ∫φ f_t)`;
`E linFluctPairing = 0` (`integral_linFluctFourier_one_eq_zero`, OneParticle.lean:297; or
`linFluctPairing_one` l.60); `Zn_sub_Yn_bound` (Long/S7Fluct/Repeat.lean:54, `D = 2`) on the good set;
on the exceptional set `|fluctPairing| <= 2 sqrt N ‖φ‖` and `|linFluctPairing| <= C sqrt N Λ`
(`abs_linFluctPairing_one_le`, OneParticle.lean:220); outer measure: bound `∫ <= ∫ over toMeasurable`.
`pLong <= N^{α+ν}` is `pLong_le_rpow` (Vacuum.lean:65). Hardest step: bookkeeping of the outer-measure
exception and the uniform sup bound of `b_0^{t,φ}` (`adjointFamily_abs_le_uniform`, OneParticle.lean:197).
Depends on `fluct_correction` (open, not audited here) through `Zn_sub_Yn_bound`.

## isLongDatum_of_decay_holder (Long/S1Intro/DataCriterion.lean:40)
Verdict: OK. Difficulty: H.
(a) True; checked the degenerate cases. Hypotheses are consistent (bumps with infinite-order zeros
satisfy `f^s ∈ C^1` for all `s`). `f` is continuous (`f = (f^s)^{1/s}`), `f >= 0`, so `f^{1-d}` is
integrable for `d < d_0` (`f^{1-d} <= f^{1-d_0} + f`). `n(1-d) > 3` iff `d < 1 - 3/n`: matches the
conclusion `d < min(d_0, 1-3/n)` and the exponent `n*(1-d)` in `IsLongDatum`. `W = c e^{-<·>} * f^{1-d}`:
`>0` (since `∫ f = 1`), `C^∞` (kernel smooth), `∫ W = 1` after normalising, `|∇W| + |∇²W| <= C W`
pointwise because `|∂^k e^{-<z>}| <= C_k e^{-<z>}` and the other factor is `>= 0`; `W <= C <v>^{-n(1-d)}`
by Peetre (`<v'>^{-m} <= 2^{m/2}<v>^{-m}<v-v'>^m`). Hölder: `f^{d/12}` Lipschitz => `f >= f(z)/2` on a ball
of radius `c' f(z)^{d/12}` => `W(z) >= c f(z)^{1-d/2}` (`r^6 = f^{d/2}`, `r <= 1` since `f` bounded); the chain
rule on `(f^δ)^{s/δ}` needs `s/δ > 2`, available because the hypothesis gives `f^δ ∈ C_b^{1,α}` for all
`δ, α ∈ (0,1)`. No missing hypothesis: `hnn`, `hint`, `h1` as in the paper; `hdecay` is sup-pointwise.
(b) Faithful to L146-165. Weaker nowhere (the paper's `W` is an explicit choice, here existential).
(c) 1. `d := min(d_0, 1-3/n)/2`; `f^{1-d} ∈ L¹`. 2. `W := normalise(k * f^{1-d})`, `k = exp(-sqrt(1 + |x|² + |v|²))`
(smooth on `Phase`; `‖·‖` is the max norm, so use `‖z.1‖² + ‖z.2‖²`), regularity by
`hasFDerivAt_integral_of_dominated_of_fderiv_le` (Mathlib Analysis/Calculus/ParametricIntegral.lean:225), twice
(not `HasCompactSupport.contDiff_convolution_*`: the kernel has no compact support). 3. Harnack
`vpLong_harnack` (Long/S2Law/VPLongDatum.lean:43) for `W`. 4. Lower bound `W >= c f^{1-d/2}` via the
Lipschitz estimate. 5. Local `C^{1,α}` bound of `(f/W)^s` on unit balls, globalised by
`vpLong_holderWith_of_local` (VPLongDatum.lean:125). Hardest step: step 5 (the exponent bookkeeping
`F^{s-2δ}` vs `W^s ≳ F^{(1-d/2)s}` with `2δ < ds/2`, plus second derivatives of `W^{-s}`), about 600 lines.

## gaussian_isLongDatum (Long/S1Intro/DataExamples.lean:108)
Verdict: OK. Difficulty: M.
(a) True: `σ > 0`, any mean `m`. Take `W := c (1 + ‖z.1‖² + ‖z.2‖²)^{-4}` (or `exp(-sqrt(1+..))`) and `n := 4`
(`n > 3`, `W <= C <v>^{-4}` trivially). `|∇W| <= C W`, `|∇²W| <= C W` for a rational function of the
norms squared. `(f/W)^s = c' exp(-s|z-m|²/2σ²) (1+|z|²)^{4s}` is smooth, bounded, with bounded and Lipschitz
derivative, hence `α`-Hölder. (A Gaussian `f` itself cannot be `W`, as the docstring says.)
(b) Faithful to L142-143; the paper does not name `W`.
(c) Use `integrable_one_add_norm`-type integrability (JapaneseBracket, used in DataCriterion.lean:80ff
with `finrank = 6`) to normalise `W`; `IsLongDatum` fields as in `positive_isLongDatum`
(DataExamples.lean:62), which shows the pattern for `W_grad`, `W_hess`. Hölder part: `vpLong_holderWith_of_local`
(VPLongDatum.lean:125) with `H = Lipschitz constant`, `R = sup`. Hardest step: the bound
`‖iteratedFDeriv ℝ 2 W z‖ <= C W z` in Lean (composition `(1+q(z))^{-4}`, `q` a quadratic form); consider
choosing `W` with the smallest second-derivative bookkeeping.

## remark2ii_entropy (Long/S1Intro/Remark2ii.lean:34)
Verdict: OK. Difficulty: M.
(a) True. `klDiv` of Mathlib is `∞` unless `P ≪ Q` and `llr` integrable, and equals `∫ llr dP` for
probability measures; the paper's `Ent` is the same. Degenerate cases: if `Φ t` were not measurable the map is
`0` and `klDiv 0 Q = ofReal 1 <= C N^{α+ν}` for `C >= 1` (exponent `> 0` since `α_β >= 1/11`), so no
counterexample; but `Φ t` is continuous (`continuous_particleFlow_of_isCutoffKernel`, DeductionAux.lean:70).
`IsLongDatum fin n fin` gives `f_in > 0`, `C²`, `|∇f_in| <= B f_in`, so `|∇ log f_in| <= B`: this is what makes the
bad-set term polynomial.
(b) Faithful to Remark 2(ii) (L230-233); strictly the same (`sup_{t<=T}` as `∀ t ∈ [0,T]`, same `C`).
(c) Route A (preferred, no `g`): `KL(F_N(t)|f_t^N) = E logRatio(Z₀)` (Liouville: `law_eq_withDensity_jointDensity`,
Infra/Flow/Density.lean:103; the computation of `klDiv` as `∫ log ρ` is
`klDiv_withDensity_eq_integral_log_of_nonneg`, DeductionAux2.lean:41, used the same way in
`long_entropy_of_event` l.255-325). Split `E` at the event of Theorem 1 with `D` large:
good part `<= C N^{α+ν}` by `long_main_holds` (MainTheoremLong.lean:45); bad part: `|logRatio| <= N B max_i |y_i - z_i|`,
`|y_i - z_i| = |φ_{0,t}(Φ_t Z₀ i) - z_i| <= L T² (C₀' ε^{-2} + C)` deterministic (flow Lipschitz `L` from
`vp_bounds_long`, VPBoundsLong.lean:64; `|K_ε| <= max(C₀,1) ε^{-2}` from oddness + Lipschitz), polynomial in `N`,
times `P(bad) <= C N^{-D}`. Hardest step: the integrability of `llr` and the `klDiv = ∫ logRatio` identity
under `Measure.map (Φ t)` (nonvacuity of the density, positivity `f_t^N > 0`).
Route B (g-comparison) also works but needs `g/f ∈ [(1+Ch/2)/(1+Ch), (1+3Ch/2)/(1+Ch)]` and a KL change of
reference; longer.

## remark7_holds (Long/S2Law/Remark7.lean:31)
Verdict: OK. Difficulty: H.
(a) True under the reading of the docstring. `W` arbitrary `IsLongDatum`, `fin > 0`, all phase moments,
`|∇ log f_in| <= C_b (1+|z|)^b`; `fin` differentiable (from `(fin/W)^s ∈ C^1`, `W > 0` `C²`), so `fderiv`
is not a junk `0`. `C` chosen after `b, C_b` and the datum, before `f`: the same uniformity as Theorem 1
(solution bounds uniform by `vp_bounds_long`, `∃ C ∀ f`). Poly growth of `|log f_in|` follows from the
gradient bound: `|log f_in(z)| <= |log f_in(0)| + C_b (1+|z|)^{b+1}`.
(b) The paper has no formal statement (L766-775, "the entropy bound holds relative to `f_t^{⊗N}` as well");
the docstring's reading (Remark 2(ii) bound `C N^{α_β+ν}`) is the natural one: the proof sketch (additional
log bounded in expectation on the good set; Cauchy-Schwarz, `|y_i - z_i| ≲ 1 + ε^{-2}`, polynomial growth of
`log f_in` on the complement) gives exactly this. Not weaker. Note `W ≠ f_in` here: `f_in` is not assumed
bounded below by `W`, which is why the moments are needed.
(c) Same route A as Remark 2(ii): `KL = E[logRatio]`; good set from `long_main_holds` (event with `D = 4`);
bad set: `E[|logRatio| 1_bad] <= sqrt(P(bad)) sqrt(E logRatio²)` with
`|logRatio| <= ∑_i (|log f_in(z_i)| + |log f_in(y_i)|) <= C N (1 + max|z_i| + ε^{-2})^{b+1}` and the moments of all
orders of `f_in`. Hardest step: `E|log f_in(Z)|^2` and `E max_i |z_i|^m` finite uniformly polynomial in `N`
(Khintchine-type max bound from moments; `Infra/Probability/IidMoments.lean` may help), plus the `llr`
integrability needed for `klDiv` to be finite.

## remark8_holds (Long/S1Intro/Remark8.lean:86)
Verdict: OK. Difficulty: H (long assembly, all pieces exist).
(a) True. Checked: (i) `R = 1` is admissible; `eLpNorm R (ofReal r)` for `r > 1` real; (ii) Hölder for outer
measure: `densityLaw A = ∫⁻_A R dP <= ‖R‖_r P(A)^{1-1/r}` holds for every `A` (use `restrict A` as a measure,
`restrict_le_self`, `restrict_apply_univ = P A`), no measurability needed; (iii) the two tails of `log R`
under the new law: `P_R(R > e^u) <= N^{cr} e^{-(r-1)u}`, `P_R(R < e^{-u}) <= e^{-u}`, `P_R(R = 0) = 0`
(`withDensity`); (iv) the law of `Z(t)` has density `R(Φ_{-t}Z) F_N(t,Z)` and `R` symmetric makes the conditioned
law exchangeable, so `tv_of_conditioned` (VacuumAux.lean:146, generic in `P`) applies; (v) the order of
quantifiers `∀ G ∃ h₀` before `r, c, ...` is exactly as in `VisitsStatement`, and `C` depends on `r, c` as
the paper says. The bad event contains `0 < jointDensity Φ fin t (Φ t Z₀)` for the original `F_N`; correct since
the ratio is `R(Z₀) F_N / f^N`.
(b) Faithful to L777-787; Theorem 4 is not claimed, as in the paper.
(c) 1. `D' := (D + c) r/(r-1)`, apply `long_main_holds` (MainTheoremLong.lean:45) with `D'`, and `visits_holds`
(:49) with the same `G`, `h₀`. 2. Outer-measure Hölder lemma (new, ~30 lines). 3. Tails of `log R` at `u = C' log N`,
`|log R| <= C' log N <= N^{α+ν}` for `N >= N₀`. 4. `eq:tv`: `tv_of_conditioned` with `P := densityLaw.map (Φ t)`,
`A := {0<F, 0<r, log F - log r + log R(Φ_{-t}·) <= M}` (symmetric, measurable), `δ := C/N`, `M := C N^{α+ν}`;
density bound `P.restrict A <= e^M π` from `law_eq_withDensity_jointDensity` (Infra/Flow/Density.lean:103),
exactly as in `tv_of_likelihood` (Vacuum.lean:421-510). Hardest step: step 4, which re-does
`tv_of_likelihood` for a general symmetric density `R` (permutation invariance of the event and of `R∘Φ_{-t}`;
`law_exchangeable`, Entropy.lean:178). Small N is absorbed in `C` (`N >= 2` only).

## remark9_upper (Long/S1Intro/Remark9.lean:74)
Verdict: OK. Difficulty: H (depends on `fournierGuillin_W1`).
(a) True. `q > 6/5` so `N^{-(q-1)/q} <= N^{-1/6}`; `η = N^{-(1-β)/2} <= N^{-11/50} <= N^{-1/6}`. Lean metric on paths
is sup of max norm, `<= phaseDist`, so `eq:max` (in `phaseDist`) controls it. `refPath` is continuous in `t` for all
`z` (HasDerivAt) so the `else 0` branch is never used; `vlasovPathLaw` is a genuine probability measure once
`refPath` is shown `AEMeasurable` (it is continuous in `z`, Lipschitz uniformly in `t ∈ [0,T]` by `vp_bounds_long`
`flow_bounds`, needs a `BorelSpace` instance, see top). `wasserstein1` is `ENNReal`-valued so the exceptional
set cannot produce junk; the outer measure of the exceptional set is handled by `toMeasurable`.
`Integrable ‖z‖^q (initialMeasure fin)` is on the max norm: fine.
(b) Faithful to L789-797. Not weaker: the paper says "of order N^{-1/6}", the pair upper/lower is the faithful reading.
(c) Pointwise: `W1_path(emp, law) <= L · W1(emp(Z₀), f_in dz) + (1/N)∑_i sup_t d(Z_i(t), Z̄_i(t))` (dual form:
`g∘refPath/L` is admissible; for the first-to-second coupling `(1/N)∑ (g(p_i) - g(r_i)) <= (1/N)∑‖p_i - r_i‖_inf`).
Integrate: first term by `fournierGuillin_W1` (Infra/Fluct/FournierGuillin.lean:55; `initialLaw = Measure.pi`);
second by `long_main_holds` (MainTheoremLong.lean:45) with `D = 2`: `<= C η + sup · C N^{-2}`, with the deterministic
`sup <= T(C₀' ε^{-2}·T + C) ~ N^{2β}` (`|K_ε| <= max(C₀,1) ε^{-2}`, field bound `vp_bounds_long`). Hardest step: the
Lipschitz push-forward and the junk/measurability plumbing for `C(Icc 0 T, Phase)`.

## remark9_lower (Long/S1Intro/Remark9.lean:90)
Verdict: OK. Difficulty: M.
(a) True and uniform in everything after `c'`: the argument uses only time zero (`φ 0 0 z = z`, `Φ 0 = id`; even in
the junk branches the time-zero evaluation of `pathEmpirical` is `N` points). `f_in` is bounded
(`IsLongDatum.vpLong_fin_le`, VPLongDatum.lean:200: `f_in <= C W <= C'`). Take `g = -min(dist(·, {Z₀_i}), r)` pulled back
by `eval_0` (1-Lipschitz, bounded): `∫ g d emp - ∫ g d law = ∫ min(dist, r) d f_in >= r (1 - N ‖f_in‖_∞ vol B_r) >= r/2` for
`r = c N^{-1/6}`, `c^6 = 1/(2 ‖f_in‖_∞ vol B_1)`. `N >= 1` (including `N = 1`) fine; `Kε` arbitrary is harmless.
Sign: `wasserstein1 μ ν = sup ∫ g dμ - ∫ g dν` with `μ = pathEmpirical`: the chosen `g` has the right sign.
(b) Faithful to L797-798 ("N balls cover at most half the mass"). Not weaker.
(c) Push forward `vlasovPathLaw` by `eval_0` (needs `AEMeasurable refPath`, see top; `φ 0 0 z = z` is
`IsVlasovCharacteristic.self`, Setting/VlasovPoisson.lean:59); volume of balls in `Phase`: product of two `ℝ³`
balls (`Measure.addHaar_ball`); `measure_biUnion_finset_le`. Hardest step: the volume of a max-norm ball
in `Phase` and the `min(dist, r)` is 1-Lipschitz (`Metric.infDist`, `LipschitzWith.min`: names to be confirmed by `#check`).

## remark9_lln (Long/S1Intro/Remark9.lean:102)
Verdict: OK. Difficulty: H.
(a) True; first moment only. `E W1(μ_N, μ) → 0` (Varadarajan/LLN) via truncation: with `T_R(z) = z min(1, R/‖z‖)`
(2-Lipschitz in max norm),
`W1(μ_N, μ) <= (1/N)∑|Z_i - T_R Z_i| + W1(T_R#μ_N, T_R#μ) + ∫|z - T_R z| dμ`, and the middle term is
`<= C R N^{-1/6}` by `fournierGuillin_W1` with `q = 2` applied to the compactly supported `T_R#μ`; the other two
have expectation `<= 2 ∫_{|z|>R} |z| dμ → 0`. Then path-space transfer as in `remark9_upper` with `D = 2`
(`C` of Theorem 1 does not depend on `Kε N`, `Φ N`). The sequences `Kε N`, `Φ N` for `N < 2` are unconstrained but irrelevant.
Hypothesis check: `Integrable ‖z‖ (initialMeasure fin)` on the max norm; `T`, `β` as in Theorem 1.
(b) Faithful to L798-799 ("A first moment suffices for convergence by the law of large numbers").
(c) Reuse the pointwise bound of `remark9_upper` (factor out as a lemma `pathW1_le`); the new part is the truncation lemma
for `E W1(μ_N, μ) → 0` with a first moment. Alternative: strong LLN (Mathlib `ProbabilityTheory.strong_law_ae`) on a
countable dense family of bounded Lipschitz functions plus compactness; truncation + FG is shorter given FG.
Hardest step: the truncation lemma (push-forward under `T_R` in the dual definition and the tail estimate).

## fewEntries_of_visits (Long/S1Intro/VisitCorollary.lean:38)
Verdict: OK. Difficulty: L.
(a) True. `G` (not in the statement) comes from `vp_bounds_long` (VPBoundsLong.lean:64): `‖∇E‖ <= C` on `[-1,T+1]`
uniformly in `f`; then `h₀ = h₀(G)` and Theorem 3 on `⌈T/h₀⌉` closed intervals; `C_{[0,T]} <= ∑ C_{I_j}` (a pair
with an encounter at some `t ∈ [0,T]` has it in some `I_j`), each `<= N²ε²(𝒜(I_j) + C N^{-δ_β+ν})` with `ν := δ_β/2`
(`deltaBeta β > 0` needs a small lemma) and `𝒜([0,T]) <= A` uniform (`collisionRate_le_uniform`,
S6Visits/AssemblyAux.lean:480; also the integrand is integrable, Flux.lean:96, so `collisionRate` is not junk).
`pairEncounterCount` is a `Set.ncard` of a subset of a finite type.
(b) Faithful to L280-281 (the Lean `C N² ε²` is the paper's `O_D(N²ε²)` with probability `1 - C N^{-D}`).
(c) `visits_holds` (MainTheoremLong.lean:49) with `D` and `ν := deltaBeta β/2`; union bound; `collisionRate_Icc_eq`
(AssemblyAux.lean:66) for additivity of `𝒜` over adjacent intervals. Hardest step: tracking constants
(`C := m (A + C₃) + ...`, `m = ⌈T/h₀⌉`).

## fewEntries_o_N (Long/S1Intro/VisitCorollary.lean:52)
Verdict: OK. Difficulty: L.
(a) True: `β > 1/2` gives `N² ε² = N^{2-2β} = o(N)`; `Tendsto ... (𝓝 0)` in `ℝ≥0∞`. Sequence of kernels/flows with
constant `C₀` is the same uniformity as Theorem 1 (`C` does not depend on `Kε N`). `δ > 0` arbitrary.
(b) Faithful to L281-282 (stated as a probability going to 0, the form the paper's "hence `o(N)`" requires).
(c) `fewEntries_of_visits` with `D = 1` for the `C` of the datum; for `N >= N₀`: `C N^{2-2β} <= δ N`, so the event
`{δN < C_{[0,T]}} ⊆ {C N² ε² < C_{[0,T]}}`, probability `<= C N^{-1} → 0` (`tendsto_rpow_neg_atTop`,
`ENNReal.tendsto_ofReal`, squeeze). Hardest step: none.

## visits_order_at_67_120 (Long/S1Intro/VisitCorollary.lean:66)
Verdict: OK. Difficulty: M.
(a) True. `β = 67/120 <= 67/120` so no dispersion hypothesis is needed; `67/120 ∈ [1/2, 14/25]`; `N²ε² = N^{53/60}`
exactly (`2 - 67/60`). `𝒜([a,b]) > 0` for `a < b`: `f_t` is continuous with mass 1 for every `t`
(`vp_mass_eq_one_of_isLongDatum`, VacuumAux.lean:28), so for a.e. `x` the function `v ↦ f_t(x,v)` cannot be a.e. a Dirac
and the integrand `|v-v'| f f` is positive on a set of positive measure, for every `t`; the time integral is positive.
`c₁ = 𝒜/2`, `c₂ = 𝒜 + 1` depend on `f`, `[a,b]` (chosen before `D`, `C`) as the statement says. Small `N` is absorbed in `C`
(`P <= 1`). The `G` hypothesis feeds `h₀(G)`, as in `VisitsStatement`.
(b) Faithful to L282-283 ("order `N^{53/60}` on a fixed short interval of positive length"); the dependence of
`c₁, c₂` on `f` is necessarily there.
(c) `visits_holds` (MainTheoremLong.lean:49) with `ν := deltaBeta(67/120)/2`; `collisionRate_Icc_eq`
(AssemblyAux.lean:66), `collisionIntegrand_integrable` (Flux.lean:96) and `integral_pos_iff_support_of_nonneg`
for `𝒜 > 0`; `N^{-δ+ν} → 0`. Hardest step: `𝒜([a,b]) > 0` (support of the integrand has positive measure, Fubini over
`t`).

## disjoint_corollary_coinciding (Long/S2Law/Disjoint.lean:208)
Verdict: OK. Difficulty: M.
(a) True as stated. The sum over all `I : Fin r → Fin N`, incident sums over `∃ a, I a = i`, hypothesis on the whole expectation.
Every `I` is uniquely `J ∘ π` with `π` its coincidence pattern (at most `r^r`) and `J` injective on `Fin s`; the pattern
sums are sub-sums of the full ones (expectation and incident sums: `J ∘ π ∋ i ⟺ J ∋ i`, distinct `(π, J)` give distinct
`I`), so each pattern satisfies the hypotheses of `disjoint_corollary` (Disjoint.lean:91) with the same `c₁, c₂`.
Constants: `c₃' = min_{s <= r} c₃(s)/2`; `U >= L^{-c₃'} p` forces some pattern `>= L^{-c₃'} p / r^r >= L^{-c₃(s)} p` for `N >= N₀`;
union over `<= r^r` patterns costs `r^r e^{-A' p} <= e^{-A p}` with `A' = A + r log r` since `p >= 1`. `ParamExceptionalAt`
is an outer-measure bound, so no measurability issue. `c₃` independent of `A`: yes.
(b) Faithful to L850-851 ("use the lemma on the distinct indices after identification"); the paper's sentence is only an
indication, the Lean form is a correct and natural reading.
(c) Index the patterns by `π : Fin r → Fin r` with `π a = min {b | I b = I a}` (idempotent, at most `r^r`), `s := |range π|`,
transport `range π ≃o Fin s` by `Finset.orderIsoOfFin`; apply `disjoint_corollary` (r := s) with
`Kf' J y = Kf (J∘π) (y∘π')`, `w' J = w (J∘π)`; `tuples`/`Finset.sum_bij` for the reindexing of the sums. Hardest step:
the reindexing bijection `tuples N s × patterns ≃ univ` (no analysis).

## tree_incident_sum_le (Long/S2Law/Disjoint.lean:242)
Verdict: OK. Difficulty: M.
(a) True. `G.IsTree` forces `r >= 1`; `i : Fin N` forces `N >= 1`, hence `ρ >= 0` (a row sum of nonnegatives is `<= ρ`).
`r = 1`: the empty product is `1 = r ρ^0`. For the sum over injective `I` with `I a = i` drop injectivity (terms `>= 0`),
root the tree at `a`, sum leaves first: each non-root vertex contributes a row or column sum `<= ρ` according to the
orientation `a < b`; hence `<= ρ^{r-1}` for each `a`, and `<= r ρ^{r-1}` after the union over the position `a`.
(b) Faithful to L848-849; the paper's sentence is informal.
(c) Lemma: for a tree `G` on a finite type `V`, a root `a`, `∑_{I : V → Fin N, I a = i} ∏_{edges} k(I ·)(I ·) <= ρ^{|V|-1}`, by
induction on `|V|` removing a leaf different from `a` (`SimpleGraph.IsTree.exists_vert_degree_one_of_nontrivial`,
`Connected.induce_compl_singleton_of_degree_eq_one`, as in the docstring; Mathlib/Combinatorics/SimpleGraph/Acyclic.lean);
then the union over `a`. Hardest step: the re-indexing of `Finset.sum` over `Fin r → Fin N` after deleting a vertex (use a
general `Fintype V` statement, not `Fin r`).

## cap_centre_differentiable_long (Long/S4Pair/Cap.lean:655)
Verdict: OK. Difficulty: M.
(a) True (the `C` of `CapShell` is unused, the statement is `∃ C N₀` trivially). By `UQ_sub_hQ_sub_first`
(Short/S4Average/Caps.lean:1606), `(primPQ - primPUncQ)(z,z') = -N⁻¹∫_0^l (1-s/l) Π₂h(z_s) ds + (terms independent of z)`, `l > 0`
(`l = m` or `τ`). `Π₂h(a) = <ψ(a), (Q⋆ρ)(a.1)> - (Q⋆j)(a.1)` with `Q` Lipschitz and compactly supported
(`shellKernelLong_lipschitz`, Long/S4Pair/Cap.lean:266), `ρ = ∫ g dv` and `j = ∫ ψ g dv`. The point: `Q` alone is only a.e. differentiable, but
`Q ⋆ ρ(x) = ∫ Q(y) ρ(x - y) dy` is differentiable at EVERY `x` because `ρ ∈ C¹` with bounded gradient
(`density_grad_le`, VPBoundsLong.lean) and `Q` is bounded with compact support: differentiate under the integral on the
`ρ` side, no Rademacher needed. `ψ` is `C¹` (score of `g`, `g ∈ C²`), the flow `z ↦ z_s` is `C²` (`flow_bounds`).
Derivative bounded uniformly in `s`, so differentiation under `∫_0^l ds` is legitimate.
(b) Faithful to the role it plays (rev3 L1140-1141: the difference of gradients); the paper does not state it.
(c) Chain: `UQ_sub_hQ_sub_first` -> `Π₂h` differentiable (`hasFDerivAt_integral_of_dominated_of_fderiv_le`, Mathlib
ParametricIntegral.lean:225, on `ρ(x - ·)` and `j(x - ·)`) -> `z_s` differentiable (`VPBoundsLong.flow_bounds`) ->
`hasFDerivAt_integral_of_dominated_loc_of_deriv_le` in `s` (derivative bounded by `Ψ ‖Q‖_∞ L`). `x`- and `v`-clauses
are symmetric (in `v` only `ψ(a)` and `z_s` depend on it). Hardest step: showing `j(x) = ∫ ψ(x,v) g(x,v) dv` is `C¹`
(needs `|∇ g| ≲ <v>^{-n}`, `n > 3`, `grad_f_le`) and the measurability of the `s`-derivative.

## trajectory_cluster_events (Long/S6Visits/Sharpness.lean:157)
Verdict: STATEMENT_ISSUE. Difficulty: H.
(a) The overlap bound is wrong at `j = 0` (disjoint `S, S'`): the Lean sum is
`C₂ ∑_{j<k} N^{2k-j} u^{2k-j-1}`, whose `j = 0` term is `N^{2k} u^{2k-1}`. The paper (L2176-2180) says
*"disjoint intersections cost at most `C_k N^{2k} u^{2k-2}`"*, and for `j >= 1` shared indices `N^{2k-j} u^{2k-j-1}`.
For disjoint `S, S'` the events are essentially independent, `P(E_S ∩ E_S') ≍ u^{k-1}·u^{k-1} = u^{2k-2}`,
so the Lean bound is smaller by a factor `u` than what the cluster events (the intended proof) satisfy. (The docstring's
"disjoint `S, S'` correspond to `j = 0`" in `u^{2k-j-1}` is the slip; for `j >= 1` all `2k - j` marks cluster around a common
one, giving `u^{2k-j-1}`, but for `j = 0` there are two clusters, `u^{2k-2}`.)
Is it then false? With arbitrary `E_S` (existential) one could split `{ℰ_N > xη}` into disjoint pieces (nonatomic law)
once `P(ℰ_N > xη) >= C binom(N,k) u^{k-1}` is known, so the statement is not provably false, but it is then equivalent to the
conclusion `trajectory_lower_bound` and cannot be proved by the paper's argument.
Other checks (all fine): `E_S ⊆ {∃ i, t ≤ T, x η < phaseDist ...}` with `phaseDist` the paper's `d`; `t_k = ε/(η√k) <= T`
for `N >= N₀(T)`; the force constant `(7/4)(9/4)^{-3} ≈ 0.154 > 0.1 + 1/25`; the intra-cluster core forces
are `<= C₀ δ M` (Lipschitz of `K_ε` with `K_ε(0) = 0`) and `c₁` depends on `C₀` (allowed: chosen after `C₀`);
`ω = -1` changes the direction only; `c₁, C₂, N₀` before `f` is allowed since the solution bounds are uniform
(`vp_bounds_long`) and `f_in` has a ball where it is bounded below (continuity, `∫ = 1`).
(b) Strictly stronger than the paper at `j = 0` (as above), same elsewhere.
SMALLEST REPAIR: replace the bound by
`C₂ * ((N : ℝ) ^ (2 * k) * (cutoffScale β N ^ 3 * etaScale β N ^ 3) ^ (2 * k - 2) +
 ∑ j ∈ Finset.Ico 1 k, (N : ℝ) ^ (2 * k - j) * (cutoffScale β N ^ 3 * etaScale β N ^ 3) ^ (2 * k - j - 1))`.
Then `trajectory_lower_bound` (Sharpness.lean:184) needs one new step: the `j = 0` term is `m²` with
`m = N^k u^{k-1}`, and `m <= N^{-1/4}` for `β >= 1/2` (`u = N^{-3(1+β)/2} <= N^{-9/4}`, `N^k u^{k-1} <= N^{(9-5k)/4}`),
instead of `visitSharp_Nu_le` (`N u <= 1/N`, which only gives `m <= 1` for `k = 2`). The `hterm`/`hover` computation for `j >= 1`
is unchanged (`Ico 1 k` has `k-1 > 0` terms; keep the `k` in `|C₂| * k`).
(c) After the repair: for a `k`-set `S`, the event `E_S` = marks `S` sit in the cluster cells relative to the first mark
(`f_in >= c` on a ball), AND a conditional good event of the other `N-k` particles (measurable); probability `>= c₁ u^{k-1}` by
independence and the lower bound of `f_in`; on `E_S`, if `ℰ_N <= xη` fails to hold the group force on the last particle contradicts
the small error (the paper's integration up to `t_k`, Markov for the remaining force: bias `O(ε + k/N)`, variance `O(η²)`, majorant
`(C/N)∑ ε/(ε+|X̄_i - X̄_j|)³` with expectation `O(ε|log ε|)`, all against the reference densities of `vp_bounds_long`). Overlaps:
disjoint pairs by conditional independence (`P(E_S ∩ E_S') <= (1+o(1)) P(E_S) P(E_S')` is NOT needed, just `<= C u^{2k-2}`);
shared indices by the common-cluster count. Hardest step: the conditional force-error estimate (variance/bias/Markov along
the characteristics) and the uniformity in `f`.

## trajectory_constant_lower_bound (Long/S6Visits/Sharpness.lean:319)
Verdict: OK (conditional on `trajectory_lower_bound`, hence on the repair above). Difficulty: L.
(a) True. If `C < x := (k-1)/(10√k)` then `{ℰ_N > xη} ⊆ {ℰ_N > Cη}` (`η > 0`), so by `trajectory_lower_bound`
(Sharpness.lean:184) `P >= c_k N^{1-(1+3β)(k-1)/2}` for `N >= N₀`, while the hypothesis gives `P <= C' N^{-D}`; the exponent
satisfies `1 - (1+3β)(k-1)/2 > -D` exactly by the hypothesis `D > (1+3β)(k-1)/2 - 1`, contradiction for large `N`
(`C' < 0` also contradicts, `ofReal` of a negative is 0). One kernel and flow must exist for each `N`: `4 <= C₀` gives
`maxCutoffKernel` (`maxCutoffKernel_isCutoffKernel`, Setting/CutoffKernel.lean:64) and `exists_particleFlow`
(Infra/Flow/Existence.lean:110). The hypothesis needs `N >= N₁` only, the lower bound needs `N >= N₀`: take the max.
The earlier DEVLOG fix (`4 <= C₀`) is correct and necessary. `D` may be anything above the threshold; `C` may be negative (then
the conclusion is trivially true, `x > 0`).
(b) Faithful to L2140-2142 ("the prefactor must grow at least as `√D`"; here the cleaner contrapositive form).
(c) `by_contra`; `trajectory_lower_bound` with `C₀`, `k`; pick `N` large with `c_k N^{e} > C' N^{-D}` using
`Real.rpow` monotonicity (`rpow_lt_rpow_of_exponent_lt`, `tendsto_rpow_atTop`); `ENNReal.ofReal_le_ofReal` for the contradiction;
rewrite `(cutoffScale^3 etaScale^3)^((k:ℝ)-1)` and `N^k` as one power (as in `visitSharp_Nu_le`, Sharpness.lean:128).
Hardest step: the rpow exponent arithmetic `N^k u^{k-1} = N^{1-(1+3β)(k-1)/2}` (`u = N^{-3(1+β)/2}`).
