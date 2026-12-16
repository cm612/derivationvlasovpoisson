# A.I4.3–A.I4.7, A.S2.1 — `eq:bounds` (lean-expert DECOMPOSE)

Files: `Infra/VP/Bounds.lean` (all 10 frozen theorems PROVED from pieces), `Short/S2Log/Bounds.lean`
(`vp_bounds_holds` PROVED from `vp_bounds` + `vp_mass_eq_one`; no import cycle: Infra imports no Short
module), pieces in `Infra/VP/BoundsParts/{FlowTools,FieldTools,Stages}.lean`, sorry-free assembly
`BoundsParts/Chain.lean` (`vp_regularity_chain`). Everything compiles; no STATEMENT_ISSUE.

## Route (constants depend only on ω, T, c, M, B; I = [-1, T+1], J = [-(T+1), T+1])
0. Zeroth order on J (`vp_zeroth_order`): ‖E_t‖ ≤ CE (`vp_field_apriori_bound`), velocity displacement
   ≤ P = 2(T+1)CE, f_t = f_in∘φ_{0,t} ≤ A e^{cP} e^{-c|v|} (`exists_le_exp`), ρ_t ≤ Cρ
   (`integral_le_of_le_exp_tail`), ∫ρ_t = 1. Liouville WITHOUT a Lipschitz hypothesis
   (`measurePreserving_of_classical`: clamp E in time, `exists_flow_of_bounded_lipschitzOnBall`,
   uniqueness) gives `vp_mass_eq_one` and the moment `∫e^{c|v|}f_t ≤ e^{cP}M`. So c' = c.
1. E_t log-Lipschitz (A.I3.3 `kernelConv_logLipschitz`, ρ bounded, ∫ρ = 1).
2. φ Hölder (`characteristic_holder_of_logLipschitz`): δ = ‖ΔX‖²+‖ΔV‖² has |δ'| ≤ C δ(1+|log δ|);
   Osgood via Λ(δ) = -log(1+log(1+1/δ)) with |(Λ∘δ)'| ≤ C (`osgood_rpow_bound`). Exponent α₀ < 1.
3. ρ_t Hölder: log f_t = log f_in∘φ_{0,t} is α₀-Hölder (B-Lipschitz log f_in), and
   |F(x,v)-F(y,v)| ≤ F(y,v)|e^a-1| integrates to ρ (`velocityIntegral_holder`; no interpolation).
4. ∇E_t bounded and α₀-Hölder: A.I3.5 (`holder_fderiv_kernelConv`) + sup bound
   (`norm_fderiv_apply_le_of_holder`) = `kernelConv_C1_holder`.
5. φ ∈ C¹, ‖∇φ‖ ≤ e^{(1+K₁)|s-t|}, ∇φ α₀²-Hölder: variation equation for the time-clamped field
   (`characteristic_C1_of_bound`, `characteristic_fderiv_holder`). NB `flow_hasFDerivAt_variation`
   assumes the field jointly C¹ in (t,x); E is not C¹ in t, hence `..._of_continuous` (copy).
6. ∇log f_t bounded and α₀²-Hölder (chain rule); ρ_t ∈ C¹, ∇ρ = ∫∇ₓf dv bounded, integrable,
   α₀²-Hölder (`velocityIntegral_C1`, `velocityIntegral_fderiv_holder`).
7. E_t ∈ C², ‖∇²E_t‖ ≤ K₂ and ∇²E_t α₀²-Hölder uniformly in t (`kernelConv_C2_holder`, A.I3.6 + A.I3.5).
8. (t,x) ↦ ∇²E_t(x) jointly continuous on I×ℝ³ (`continuousOn_fderiv_of_holder`: ∇E jointly
   continuous (classical solution) + uniform Hölder of ∇²E ⇒ difference quotients converge uniformly).
9. φ ∈ C² with ‖∇²φ‖ ≤ K₂|s-t|e^{3(1+K₁)|s-t|} (`flow_contDiff_two`, augmented system).
10. log f_t = log f_in∘φ_{0,t}: `norm_iteratedFDeriv_two_comp_le` gives ‖∇log f_t‖, ‖∇²log f_t‖.

## Where C² of E_t comes from (exactly what is needed)
E_t = K∗ρ_t with ρ_t ∈ C^{1,γ}, γ = α₀²: ∇E = K∗∇ρ (A.I3.4, proved) and the Hölder estimate A.I3.5
for each ∂ₖρ gives ∇²E bounded and γ-Hölder. Needed: ρ_t ∈ C^{α₀} (for ∇E ∈ C^{α₀}, which makes ∇φ
Hölder) and ∇ρ_t ∈ C^γ ∩ L¹ ∩ L^∞. Not needed: C^{2,α} of E, interior Schauder estimates, any time
regularity of E (only joint continuity, step 8), Hölder bounds of ∇²φ.

## Pieces (sorry), difficulty, est. lines — 21 pieces: 5 L, 13 M, 3 H, ≈ 2,100 lines
FlowTools (abstract ODE): `osgood_rpow_bound` H 150 · `flow_hasFDerivAt_variation_of_continuous` L 130
(copy of Variation.lean) · `flow_fderiv_continuous_bound` M 80 · `flow_fderiv_holder` M 100 ·
`flow_contDiff_two` H 250.
FieldTools: `kernelConv_C1_holder` L 40 · `kernelConv_C2_holder` M 100 · `continuousOn_fderiv_of_holder`
M 80 · `velocityIntegral_holder` M 70 · `velocityIntegral_C1` M 150 · `velocityIntegral_fderiv_holder`
M 100 · `norm_iteratedFDeriv_two_comp_le` L 60.
Stages (VP): `IsVlasovCharacteristic.measurePreserving_of_classical` M 80 · `vp_zeroth_order` M 100 ·
`lintegral_exp_moment_le` L 50 · `characteristic_holder_of_logLipschitz` H 150 ·
`log_vpSolution_holder` L 40 · `characteristic_C1_of_bound` M 90 · `characteristic_fderiv_holder` M 80 ·
`fderiv_log_vpSolution_holder` M 70 · `characteristic_C2_of_bound` M 100.
Open dependencies now ON the critical path: `kernelConv_logLipschitz` (A.I3.3, M ~150, was "unused"),
`exists_regularisation` (A.I3.5, H ~500), `kinetic_le` (A.I5.1, other agent).

## A.I3.5 `exists_regularisation` (needed; not split in Lean for lack of turns) — plan
K_ε = (1 - kcut(·/ε))K (`kcut`, Derivative.lean); E_n = K_{ε_n}∗ρ, G_n = (∇K_ε)∗ρ (DCT, ∇K_ε bounded).
(a) kernel bounds |K_ε| ≤ |K|, |∇K_ε(z)| ≲ |ω||z|⁻³, |∇²K_ε(z)| ≲ |ω||z|⁻⁴ uniformly in ε (M 120);
(b) ∫(∇K_ε - ∇K_δ) = 0 (compactly supported C¹; `integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable`
with g ≡ 1 on the support) and ∫_{r<|z|<R} ∇K = 0 (∫_{S²}(I - 3n⊗n) = 0) (M 100);
(c) uniform Cauchy ‖G_n - G_m‖ ≲ H max(ε)^α via (b) and ρ(x-z) - ρ(x) (M 80);
(d) uniform Hölder: split at 2|x-y|, near part ≲ H r^α by (b), far part mean value with (a),
|x-y| ≥ 1 by the sup bound (H 200); (e) E_n → K∗ρ (`integral_norm_coulombKernel_ball`) + assembly (L 60).

## Mathlib tools (all confirmed with #check)
`norm_iteratedFDeriv_zero`, `norm_iteratedFDeriv_one`, `norm_iteratedFDeriv_fderiv`, `ContDiff.log`,
`contDiff_succ_iff_fderiv`, `ContDiff.differentiable`, `MeasurePreserving.integral_comp`,
`MeasurePreserving.lintegral_comp_emb`, `norm_iteratedFDeriv_comp_le`, `iteratedFDeriv_add_const_apply`,
`hasFDerivAt_integral_of_dominated_of_fderiv_le`, `hasFDerivAt_of_tendstoUniformly`,
`UniformCauchySeqOn.tendstoUniformlyOn_of_tendsto`, `Convex.norm_image_sub_le_of_norm_fderiv_le`,
`norm_image_sub_le_of_norm_deriv_le_segment'`, `image_norm_le_of_norm_deriv_right_le_deriv_boundary`,
`Real.abs_exp_sub_one_le`, `Real.add_one_le_exp`, `ContinuousLinearMap.opNorm_le_of_unit_norm`,
`ContinuousLinearMap.opNorm_nonneg`, `Real.rpow_le_rpow_of_exponent_ge'`, `integral_prod`, `ContDiffBump`,
`integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable`, `continuous_parametric_integral_of_continuous`.
Project: `norm_le_gronwall_two_sided`, `exists_flow_of_lipschitz_timedep`, `exists_flow_of_bounded_lipschitzOnBall`,
`dist_le_of_solutions_Icc`, `fderiv_kernelConv_apply`, `holder_fderiv_kernelConv`,
`norm_fderiv_apply_le_of_holder`, `integrable_exp_neg_const_mul_norm`, `integral_le_of_le_exp_tail`.
Lean pitfall: for norms of `E →L E →L E` use `ContinuousLinearMap.opNorm_nonneg` (not `norm_nonneg`).

## Schedule (3 provers, disjoint files)
P1 FlowTools: variation copy → continuity/bound → `flow_fderiv_holder` → `osgood_rpow_bound` →
`flow_contDiff_two` (largest H).
P2 FieldTools: `kernelConv_C1_holder`, `norm_iteratedFDeriv_two_comp_le`, velocity integrals,
`kernelConv_C2_holder`, `continuousOn_fderiv_of_holder`; then `LogLipschitz.lean` (A.I3.3).
P3 Stages: Liouville, `vp_zeroth_order`, moment, `log_vpSolution_holder` (independent of tools), then
the clamped-flow pieces (C1, Hölder, C2; they need only the tool *statements*), then the Osgood
application. A.I3.5 (Holder.lean) to the first free prover, or CRUX.

## DEVIATIONS
- c' = c (no decrease): the field bound is uniform on J, so the displacement is bounded.
- ρ Hölder via log-Hölder of f_t (Harnack form), not interpolation with the velocity decay.
- Hölder flow by the comparison function Λ (paper: "by integration").
- φ ∈ C² needs joint continuity of ∇²E in (t,x), obtained from uniform-in-t Hölder of ∇²E (step 8);
  implicit in the paper.
- Liouville and mass for the characteristics proved without a Lipschitz bound (clamped field +
  truncation flow), avoiding the circularity noted in `measurePreserving_characteristic` (F7).
