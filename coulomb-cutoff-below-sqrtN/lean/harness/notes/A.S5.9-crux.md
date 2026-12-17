# A.S5.9 `adjoint_solution_C2b`: CRUX (lean-expert L2)

Files: `Short/S5Consequences/AdjointCalc.lean` (new, generic calculus), `Adjoint.lean` (route).
Frozen statements and definitions unchanged (`vGrad`, `adjointSource`, `IsAdjointEquation`,
`IsAdjointSolution`, `AdjointC2b`, `IsC2Bounded`, `adjointMild`, `adjoint_solution_C2b`).
State: `adjoint_solution_C2b` depends on exactly one `sorry`, `adjointMild_continuousOn_fderiv` (M).

## Why the DECOMPOSE pieces failed

* Old `adjointMild_volterra` was false (no regularity in `r` of `b, b'`). Fixed by quantifying over
  the Picard class below.
* Differentiating twice under `∫ dr` seemed to need joint continuity of `∇²A_r(x)` in `(r, x)`
  (a Calderón-Zygmund quantity). It does not: only measurability in `r` of the derivatives is
  needed, and that follows from measurability of `r ↦ F r z` alone (derivatives are pointwise limits
  of difference quotients).
* Joint `C¹` of `(s, z) ↦ b_s(z)` seemed to need `χ_{t,s}` differentiable in its initial time `s`.
  It does not: split `b_{s+h}(z+k) - b_s(z) = [b_{s+h}(z+k) - b_{s+h}(χ_{s+h,s}z)] +
  [b_{s+h}(χ_{s+h,s}z) - b_s(z)]`; the second bracket is the derivative along the characteristic
  (`-A_s(x)`, FTC), the first is controlled by joint continuity of `∇_z b` (mean value
  inequality) and the final-time derivative of `χ` (`IsVlasovCharacteristic.deriv`).

## Route

Picard class `AdjointClass T Λ b`: `b_s ∈ C²_b(Λ)` for `s ∈ I = [-1, T+1]` and
`(s, z) ↦ ∇b_s(z)` continuous on `I × ℝ⁶`. Nothing about second derivatives in `s` is carried.

1. `c2Bounded_intervalIntegral` (AdjointCalc, proved): `F r ∈ C²_b(M r)`, `r ↦ F r z` continuous
   on `[a, b]` ⇒ `∫_a^b F r dr ∈ C²_b(|∫ M|)` with derivative `∫ ∇F r`. Uses
   `intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le` twice,
   `intervalIntegral.continuous_of_dominated_interval`, `contDiff_succ_iff_hasFDerivAt`, and
   `aestronglyMeasurable_fderiv_apply_of_ae` (proved: basis expansion, `HasDerivAt.tendsto_slope_zero`,
   `aestronglyMeasurable_of_tendsto_ae`).
2. `adjointMild_volterra` (proved): `𝓜` maps the class into `C²_b(C_V Λ + C_V Λ'(T+2))` slices, and
   `(𝓜b - 𝓜b')_s ∈ C²_b(C_V |∫_s^t Δ|)` when `b_r - b'_r ∈ C²_b(Δ r)`. From 1 with
   `F r z = A_r(X_{r,s} z)` (`adjointSource_C2b`, `IsC2Bounded.comp_fst`,
   `isC2Bounded_comp_characteristic` now for any `r, s ∈ I`, `AdjointClass.source_comp_continuousOn`)
   and `adjointSource_sub`.
3. `adjointMild_continuousOn_fderiv` (SORRY, M): joint continuity of `∇(𝓜b)` on `I × ℝ⁶`.
4. `adjointMild_fixedPoint` (proved from 2, 3): `b⁰ = 0`, `bⁿ⁺¹ = 𝓜bⁿ`;
   `bⁿ⁺¹_r - bⁿ_r ∈ C²_b(C_VΛ (C_V|r-t|)ⁿ/n!)` by induction (`abs_integral_abs_sub_pow`, proved);
   `b = ∑ (bⁿ⁺¹ - bⁿ)` via `isC2Bounded_tsum` (`contDiff_tsum`, `iteratedFDeriv_tsum_apply`),
   `fderiv_tsum_apply` + `continuousOn_tsum` for joint continuity, and the mild equation in the
   limit by 2 with the constant tail `∑_{m≥n} v_m` and `tendsto_nhds_unique`. Radius
   `C = ∑ₙ C_V Λ (C_V(T+2))ⁿ/n!`, depending only on `ω, T, c, M, B, Λ`.
5. `adjointMild_isAdjointSolution` (proved): derivative along the characteristic (flow property
   `IsVlasovCharacteristic.comp`, `intervalIntegral.integral_hasDerivAt_left`), then
   `hasFDerivAt_uncurry_of_hasDerivAt_along` (AdjointCalc, proved), continuity of the joint
   derivative, `contDiffOn_succ_iff_fderiv_of_isOpen`.
6. `characteristic_fderiv_continuousOn_initial` (proved): clamped flow
   (`IsClassicalVPSolution.exists_clampedFlow`, `IsVlasovCharacteristic.eq_of_clampedFlow`) and
   `continuous_fderiv_timedepFlow_initial` (LocalFlow), `‖∇V‖ ≤ 1 + C`. Used only by 3.

## Remaining piece

`adjointMild_continuousOn_fderiv` (M). By 1 (second conclusion) and the chain rule,
`∇(𝓜b)_s(z) = ∇φ(χ_{t,s}z) ∘ ∇χ_{t,s}(z) + ∫_s^t G(r,s,z) dr`,
`G(r,s,z) = ∇A_r(X_{r,s}z) ∘ fst ∘ ∇χ_{r,s}(z)`. First term: 6 with `r = t`, `ContinuousOn.clm_comp`.
Second: `‖G‖ ≤ C_χ C_A Λ'`; `G(r,·,·)` continuous on `I × ℝ⁶` for each `r ∈ I` (`A_r ∈ C²`, 6,
continuity of `χ`); `r ↦ G(r,s,z)` measurable (`aestronglyMeasurable_fderiv_apply_of_ae` with
`F r = A_r ∘ X_{r,s}`, then compose: or directly as the derivative of the continuous-in-`r` family).
For `s, t ∈ I`: `∫_s^t G = ∫_{-1}^{T+1} (1_{r>s} - 1_{r>t}) G(r,s,z) dr`; the integrand is
continuous in `(s,z)` at `(s₀,z₀)` for `r ≠ s₀`, so
`intervalIntegral.continuousWithinAt_of_dominated_interval` applies (a.e. continuity).

## Statement changes (helpers only; none frozen)

* `isC2Bounded_comp_characteristic`: outer time `r ∈ [-1, T+1]` instead of `t ∈ [0, T]`.
* `adjointMild_volterra`: now over `AdjointClass` (old version false).
* `adjointMild_fixedPoint`: conclusion `AdjointClass T C b ∧ fixed point` (was `AdjointC2b ∧ two
  joint continuities ∧ fixed point`; same content, `vGrad` continuity derived).
* `adjointMild_isAdjointSolution`: hypotheses `AdjointClass T C b` and the fixed point (dropped
  `hφ`, `hbC`, `hcont`, `hcont'`).
* New: `AdjointClass` (+ `.vGrad_continuousOn`, `.nonneg`, `.mono`, `.source_comp_continuousOn`),
  `adjointClass_zero`, `IsC2Bounded.mono/.nonneg/.add/.comp_fst`, `isC2Bounded_tsum`,
  `abs_integral_abs_sub_pow`, `characteristic_fderiv_continuousOn_initial`,
  `adjointMild_continuousOn_fderiv`; AdjointCalc: `aestronglyMeasurable_fderiv_apply_of_ae`,
  `c2Bounded_intervalIntegral`, `hasFDerivAt_uncurry_of_hasDerivAt_along`.

## DEVIATIONS

None from the paper's argument ("iteration along characteristics and Poisson estimates"); the
Picard iteration starts from `0` and converges by the Volterra factorial bound.
