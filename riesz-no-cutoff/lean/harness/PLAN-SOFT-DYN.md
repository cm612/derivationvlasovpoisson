# PLAN-SOFT-DYN: the dynamics input of `theorem_soft` (30 December, orchestrator)

Goal: `SfcDynamics` (`ProofsB/SoftReverse/SfcMain.lean`). Everything else of `theorem_soft` is proved
(`sfc_theorem_soft_of_dynamics`). TeX = Coulomb-subcritical-rev1.tex L3062-3282.
This plan replaces T1b, T2, T3, T5a, T0 of PLAN-SOFT-UNIFORM. T5b (profile comparison) stays with Team B.

## Ideas which make it short
1. **Uniformity by quantification.** `SdyData C d T χ g Φ` has one constant `C`; all estimates are `∃ C', ∀ d T χ g Φ, SdyData → ..`.
2. **Two-time estimates without shells.** With `E_a = (max |x| d)^{-a}` and `X_s` the relative position at time `s`:
   `∫ E_p(X_s) E_q(X_r) dμ(z') ≤ C' (d+|r-s|)^{3-p-q}` for `p,q < 3 < p+q`. Use (2,2) for rows; `d^{1/2} E_3 ≤ E_{5/2}` and
   (5/2,5/2) for gradients: `∫(∫_s^t E_3)^2 ≤ C'(t-s) d^{-2}`; (5/2,2) for the product of the profile error and `J`.
3. **Increments.** `P_{s,t'} - P_{s,t} = U_{t,s}^* P_{t,t'} U_{t,s}`. So the L2 bound of the gradient of an increment follows from
   the bound for `P_{t,t'}` itself. Logarithmic losses are allowed in the error estimate (σ < 1/3 leaves a power of N).
4. **Limits from the exact profile.** `softCutoffScale (σ/3) (N^3) = softCutoffScale σ N` and `σ/3 < 1/6`, so all the results for
   `ExactCoulombSetup (σ/3)` with the profile `f` hold at the scale `d_N` for every `σ < 1/3`. The initial data agree, hence the
   operators act on the same L2. By T5b `R = T^{fd} - T^{f}` has kernel `≤ C (d E_3 + d)`: operator norm `≤ C d ℓ`, Schatten 4 norm
   `≤ C d^{1/4} ℓ^{1/2}`, `‖∫R‖_HS ≤ C √t`, `⟨∫R, J⟩ ≤ C t`.
5. **Reversed problem.** `(sdyRevG t₀ g, sdyRevΦ t₀ Φ)` satisfies `SdyData` with the same constant: the forward theory gives the
   kernel, the bounds and the expansion for the propagator from `t₀` to `0`.

## Modules
| prefix | content | uses |
|---|---|---|
| Sdy | `SdyDefs`; `sdy_of_setup`, `sdy_restrict`, `sdy_reverse` | T1a |
| Sdt | visit bound, two-time estimates, time integrals of `E_2`, `E_3` | Sdy |
| Sdk | bounds and derivatives of `T_s`, `WKernel`, `∫b ≤ C/d` | Sdy, Sdt(row) |
| Sdo | `SdyOps`: operators, propagator, canonical kernel, sup bounds | Sdk |
| Sdg | rows `R(P) ≤ C√(tℓ)`, `‖∇P‖_2 ≤ C ℓ √(t-s)/d`, increments | Sdt, Sdo |
| Sde | transport identity along the particles, triple sums, eq:softerror | Sdg |
| Sdf | limits of the covariances and of the mean from the exact profile | Sdo, T5b |
| Sds | stopping, expansion, fourth moments; `SofForwardInput` | Sde, Sdf |
| Sdv | reversed problem; `RvsSoftInput`; choice of `T`; `SfcDynamics` | all |
