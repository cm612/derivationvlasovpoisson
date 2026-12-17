# A.I5.2 / A.I5.3 / A.I5.5 — existence of classical VP solutions (lean-expert DECOMPOSE)

Consumer: `exists_vpSolution_of_isShortDatum` (NonVacuity.lean; non-vacuity of rev4 Thm 1 only).
Files (all compile; frozen statements unchanged, proved from sorried pieces):
`Infra/VP/Glue.lean`, `LocalFlow.lean`, `LocalClass.lean`, `LocalIteration.lean`, `Continuation.lean`;
proofs changed in `LocalExistence.lean` (`vp_local_existence`), `GlobalExistence.lean`
(`vp_global_existence_forward`), `NonVacuity.lean` (`exists_vpSolution_of_isShortDatum`).
`vp_solution_unique_on`, `exists_vpSolution_on_union` (SolutionOn.lean) stay, UNUSED.

## Route and why
Paper (rev4 L277–279): global existence by Grass Thm 4.2.1 for t ≥ 0, time reversal for t < 0.
Lean: (1) local existence with time δ = δ(ω, A, c) depending only on ZEROTH-order data (tail
constant A, rate c, unit mass), not on ‖∇log f_in‖; (2) continuation: restart at t₁ ∈ [S-h, S),
glue at t₁ only; the restart datum f(t₁) has tail constant A(ω,T,c,M,B) by the existing
Lagrangian a priori bound; (3) exhaustion by a sequence of extensions; (4) t < 0 by time
reversal and gluing at 0. No uniqueness anywhere.

Gluing replaces uniqueness: f₁, f₂ classical, f₁(t₀) = f₂(t₀) ⇒ D_z f₁(t₀) = D_z f₂(t₀) and
E₁(t₀) = E₂(t₀), so the equation gives ∂ₜf₁(t₀) = ∂ₜf₂(t₀): equal full derivatives, the piecewise
function is C¹ (HasFDerivWithinAt on both closed half-spaces, `HasFDerivWithinAt.union`).

## Check: does the a priori bound apply to the solutions we build? (orchestrator item 2)
Yes, with no gap in hypotheses: `exists_vpFlowOn` (Reduction.lean, proved) builds `IsVPFlowOn`
from ANY `IsClassicalVPSolutionOn ω J f` with 0, T₀ ∈ J, T₀ ≥ 0, f 0 = f_in; then
`vpFlowOn_apriori` (short datum) bounds ρ_t, ‖E_t‖ on [0, T₀] by C(ω,T,c,M,B). Precise gaps:
(a) the bound is zeroth order only (ρ, E, tail, mass). It does not control ‖∇log f_t‖ or ‖∇E_t‖,
so a local existence time depending on ‖∇log f_in‖ (the plain contraction argument) would NOT
allow continuation. Hence δ = δ(ω, A, c): the iteration class uses the A.I4 Hölder chain
(log-Lipschitz E ⇒ Osgood-Hölder flow ⇒ Hölder ρ ⇒ C^{1,α} E, constants independent of the
previous iterate's C¹ norm) and convergence by a Volterra inequality (n!), not by smallness.
(b) `IsClassicalVPSolutionOn` does not bound ∇ₓE in x, so finiteness of ‖∇log f_t‖ (needed to
restart) is not derivable from the solution property; it is carried along (`IsGoodForward`) from
the local existence theorem (`grad_log_bdd`).
(c) The short-datum class is NOT propagated (f_t is only C¹ here, and ∇²log f_t is unbounded a
priori); the restart class `IsLocalDatum A c` asks C¹, positivity, mass 1, tail A e^{-c|v|},
∃ bound on ∇log f. No STATEMENT_ISSUE.

## Constants (local existence)
Cκ: `integral_le_of_le_exp_tail` (P = 1), ρ ≤ CκA. R = |ω|(4πCκA + 1) (`norm_kernelConv_le_one`),
L₀ = C₁|ω|(CκA + 1) (`kernelConv_logLipschitz`), δ = 1/R (velocity displacement ≤ 1 on [-δ,δ]),
(α, Cφ) = `characteristic_holder_of_logLipschitz R L₀ (2δ)` (Cφ ≥ 1). H₀ = B₁Cφ,
Hρ = (2 + H₀e^{H₀})CκA (`velocityIntegral_holder`), K₁ = C₆|ω|(CκA + Hρ + 1)
(`kernelConv_C1_holder`). Λ (field difference) = max(2R, (4πCκA+1)B₁e^{B₁}); Λ' = Λe^{max 1 K₁·δ}.

## Pieces (27 sorried), informal proofs, tools, risk, est. lines
### Glue.lean (A.I5.5 / A.I5.3)
- G1 `IsClassicalVPSolutionOn.fderiv_eq_of_eq` (M, 60): D = fderiv(↿fᵢ)(t₀,z); D(0,ζ) = derivative
  of the slice z ↦ fᵢ t₀ z (`HasFDerivAt.comp` with z ↦ (t₀,z)), equal since f₁ t₀ = f₂ t₀;
  D(1,0) = -D(0,(v,E(t₀,x))) by `equation`, E equal (`selfField_congr_time`);
  `ContinuousLinearMap.ext`, (τ,ζ) = τ•(1,0) + (0,ζ).
- G2 `hasFDerivAt_glueAt` (L-M, 40): on {p.1 ≤ t₀} glue = ↿f₁, on {p.1 ≥ t₀} glue = ↿f₂
  (`HasFDerivAt.hasFDerivWithinAt`, `.congr`), G1, `HasFDerivWithinAt.union`, `hasFDerivWithinAt_univ`.
- G3 `fderiv_glueAt` (L, 40): off t₀ local equality (`Filter.EventuallyEq.fderiv_eq`); at t₀ G2.
- `IsClassicalVPSolutionOn.glue` (M, 200): domain (J₁∩Iic t₀) ∪ (J₂∩Ici t₀) open interval;
  `contDiffOn_succ_iff_fderiv_of_isOpen` (n = 0), fderiv continuous by
  `ContinuousOn.union_of_isClosed` on the two relatively closed halves (G3); E piecewise
  (`selfField_congr_time`) ⇒ field_continuous / fderiv continuous (`union_of_isClosed`),
  differentiable, equation (G3); field_bounded split at t₀ (copy of `exists_vpSolution_on_union`).
- `timeShift` (L, 60): copy of `IsClassicalVPSolutionOn.timeReverse` with (t,z) ↦ (t-τ, z).
- `of_iUnion` (L-M, 100): local properties via `loc` as in `exists_vpSolution_on_union`;
  field_bounded: a ∈ J n, b ∈ J m ⇒ [a,b] ⊆ J(max n m) (monotone, ordConnected).
### LocalFlow.lean (generic flows, E finite-dimensional; hypotheses as FlowTools)
- F1 `continuous_fderiv_timedepFlow_final` (M, 60): `flow_fderiv_uniform_continuous` (uniform in τ)
  + continuity in τ (`flow_fderiv_hasDerivAt_of_continuous`), triangle inequality.
- F1' `continuous_fderiv_timedepFlow_initial` (M, 60): chain rule on φ t s ∘ φ s t = id
  (`timedepFlow_comp`) ⇒ ∇φ_{s,t}(x) = Ring.inverse(∇φ_{t,s}(φ s t x)); F1,
  `IsTimeDepFlow.continuous_joint`, `NormedRing.inverse_continuousAt`.
- F2 `hasDerivAt_timedepFlow_initial` (M, 60): φ s r x = φ s t (φ t r x); r ↦ φ t r x has
  derivative -F(t,x) at r = t (FTC: φ t r x - x = ∫_r^t F(σ, φ σ r x)dσ, joint continuity at (t,t));
  `HasFDerivAt.comp_hasDerivAt` with `flow_fderiv_continuous_bound`.
- F3 `hasFDerivAt_timedepFlow_initial` (M, 60): `hasStrictFDerivAt_uncurry_coprod`
  (Mathlib FDeriv/Partial) with partials F2 (`smulRight`) and ∇ₓ (F1'), `contDiff_one_iff_fderiv`.
- P8 `timedepFlow_sub_le` (M, 70): w = φ₁ r t z - φ₂ r t z, ‖w'‖ ≤ K‖w‖ + e(r), w(t) = 0;
  Gronwall in integral form (`image_norm_le_of_norm_deriv_right_le_deriv_boundary` with
  B(r) = e^{K|r-t|}∫_t^r e), both time directions (reflect r ↦ -r as in `timedep_dist_le`).
### LocalClass.lean
- C1 `IsShortDatum.isLocalDatum` — PROVED.
- P1-2 `IsLEClass.density_bounds` (L-M, 80): tail ⇒ ρ ≤ CκA; `integral_prod`; `velocityIntegral_holder`.
- P3 `IsLEClass.continuous_selfField` (M, 120): ‖E_t x - E_s y‖ ≤ L₀-modulus(|x-y|) +
  ‖K∗(ρ_t-ρ_s)‖∞; `norm_kernelConv_le` with free r: ≤ 8πr CκA + r⁻²‖f_t - f_s‖_{L¹};
  Scheffé (equal masses: ∫|g-h| = 2∫(g-h)⁺, (f_t-f_s)⁺ ≤ f_t, pointwise convergence from joint
  continuity, `tendsto_integral_filter_of_dominated_convergence`).
- P4 `IsLEClass.selfField_bounds` (L, 60): `selfField_eq_kernelConv`, A.I3.2/A.I3.3/A.I3.5 tools.
- P5 `continuous_fderiv_selfField` (L, 40): `continuousOn_fderiv_of_holder` on [-δ,δ], clamp.
- P6 `IsLEClass.exists_flow` (L, 40): Lipschitz from ∇E bound, `exists_flow_of_lipschitz_timedep`,
  `timedepFlow_comp`, `IsTimeDepFlow.continuous_joint`, `vlasovFlow_measurePreserving`.
- `IsLocalDatum.isLEClass_const` (L, 40): MVT for log f_in, ‖z-z'‖ ≤ ‖z-z'‖^α for ‖z-z'‖ ≤ 1.
### LocalIteration.lean
- P7 `exists_leConstants` (M, 150): constants above; for f' = f_in∘φ_{0,clampLE t}: tail
  (|V(τ;0,w) - w_v| ≤ Rδ = 1), mass/integrable (Liouville `MeasurePreserving.integral_comp`),
  continuity (joint continuity of φ), log-Hölder (B₁-Lipschitz log f_in ∘ Cφ-α-Hölder φ_{0,τ}).
- P9 `selfField_sub_le_of_flow_sub` (M, 100): |f_in a - f_in b| ≤ f_in a(e^{B₁|a-b|}-1);
  ‖Δρ‖∞ ≤ B₁e^{B₁}ηCκA, ‖Δρ‖₁ ≤ B₁e^{B₁}η (mass 1), `norm_kernelConv_le_one`; η > 1: 2R.
- P10 `integral_pow_abs_div_factorial` (L, 30): `integral_pow`, sign split.
- P11a `IsLEClass.of_tendstoUniformly` (M, 120): pointwise limits; mass via
  e^{-B₁εₙ}fₙ ≤ f ≤ e^{B₁εₙ}fₙ.
- P11 `exists_leFixedPoint` (H, 250): f₀ = f_in, f_{n+1} = f_in∘φⁿ_{0,clamp t} (P6, P7, choice);
  induction ‖E[f_{n+1}]_t - E[f_n]_t‖∞ ≤ 2R(Λ'|clamp t|)ⁿ/n! (P8 with e = majorant, Vlasov field
  difference ‖(0,ΔE)‖ = ‖ΔE‖; P9; P10); ψₙ τ = φⁿ 0 (clamp τ) uniformly Cauchy
  (`Real.summable_pow_div_factorial`), limit Ψ; f = f_in∘Ψ ∈ class (P11a); its flow φ (P6):
  ‖φ 0 τ z - ψₙ₊₁ τ z‖ ≤ e^{..}δΛ sup‖Ψ - ψₙ‖ → 0, so φ 0 τ = Ψ τ.
- P13 `IsLEClass.isClassicalVPSolutionOn` (M, 150): vlasovField E satisfies F-hypotheses
  (`hasFDerivAt_vlasovField`, `fderiv_vlasovField_eq`, `norm_fderiv_vlasovField_le`); F3 ⇒
  (t,z) ↦ f_in(φ 0 t z) C¹; on (-δ,δ) f = this (clampLE = id); equation: Df_in(∂ₜφ + ∇φ(v,E)) =
  Df_in(-∇φ F + ∇φ F) = 0; field facts P3–P5.
- P14 `IsLEClass.grad_log_bdd` (L, 40): chain rule, ‖∇φ_{0,τ}‖ ≤ e^{max 1 K₁·δ}.
- `vp_local_existence_uniform` — PROVED from P11, P13, P14.
### Continuation.lean
- C2 `isLocalDatum_of_solutionOn` (M, 80): `exists_vpFlowOn`, `vpFlowOn_apriori`, DispLe t (1+CT),
  `IsVPFlowOn.le_exp_of_dispLe` ⇒ A' = A(c,M,B)e^{c(1+|C|T)}; `IsVPFlowOn.mass`; slice C¹.
- C6 `vp_extend_forward` (M, 120): h = min 1 (δ_T/2), t₁ = max 0 (S-h); C2 at t₁; local solution
  u from f(t₁), `timeShift`, `glue` at t₁; domain ⊇ (-δ₀, S+h) since t₁ + δ_T ≥ S + h; agreement
  for t ≤ S-1 ≤ t₁; ∇log bounds from f (t ≤ t₁) and u (t > t₁).
- C7 `exists_limit_of_extend` (M, 100): recursion with T = ⌈Sₙ⌉₊; Sₙ → ∞ (finitely many step
  sizes below any bound); consistency; f t = F (Nat.find ..) t.
- `vp_global_existence_forward`, `vp_local_existence`, `exists_vpSolution_of_isShortDatum` — PROVED
  from the pieces (+ `of_iUnion`, `glue`, `timeReverse`, `IsShortDatum.reflect`).

Totals: 27 pieces (9 L, 17 M, 1 H), ≈ 2,600 lines. Order: Glue (unblocks A.I5.5 assembly),
LocalFlow, LocalClass, Continuation C2/C6/C7, then LocalIteration (P11 last).

## Mathlib / project names (confirmed by grep)
`HasFDerivWithinAt.union`, `ContinuousOn.union_of_isClosed`, `contDiffOn_succ_iff_fderiv_of_isOpen`,
`contDiff_one_iff_fderiv`, `hasStrictFDerivAt_uncurry_coprod`, `HasFDerivAt.comp_hasDerivAt`,
`NormedRing.inverse_continuousAt` (Normed/Ring/Units), `ContinuousOn.piecewise`.
Project: `exists_vpFlowOn`, `vpFlowOn_apriori`, `IsVPFlowOn.le_exp_of_dispLe`, `IsVPFlowOn.mass`,
`IsShortDatum.exists_le_exp`, `integral_le_of_le_exp_tail`, `norm_kernelConv_le(_one)`,
`kernelConv_logLipschitz`, `kernelConv_C1_holder`, `velocityIntegral_holder`,
`continuousOn_fderiv_of_holder`, `characteristic_holder_of_logLipschitz`,
`flow_fderiv_continuous_bound`, `flow_fderiv_uniform_continuous`,
`flow_fderiv_hasDerivAt_of_continuous`, `exists_flow_of_lipschitz_timedep`, `timedepFlow_comp`,
`IsTimeDepFlow.continuous_joint`, `vlasovFlow_measurePreserving`, `lipschitzWith_vlasovField`,
`hasFDerivAt_vlasovField`, `selfField_congr_time`, `IsClassicalVPSolutionOn.timeReverse`.

## DEVIATIONS
- Paper cites Grass Thm 4.2.1; here an own proof: iteration on densities with the A.I4 Hölder
  chain inside the iteration (local time independent of ∇log f_in), Volterra/n! convergence,
  continuation by restart + gluing at single times, exhaustion. No uniqueness theorem.
- Data class for local existence weaker than eq:data (C¹, tail, mass, qualitative ∇log bound).
- `clampLE` (time clamp) to make every iterate's field global in time.
