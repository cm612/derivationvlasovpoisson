# A.S5.3 `E_forceDefect_sq_le` — plan (orchestrator, 2026-12-16)

Ingredients (all in the library): `vp_bounds_holds` (c', Cb, VPBounds on [-1,T+1]);
`transfer_fixed_time_estimates` (S5 Transfer, proved: C₁ and C_D); `force_sq_sum_le` (S3
ForceAssembly; needs `SlicedBounds ω f t c' Cb`); `forceDefect_norm_le` (deterministic);
`forceDefect_eq_sum_Cik` (S4 Defs); `isProbabilityMeasure_initialLaw` (S2 Bootstrap).
`sliceMeasure f t = vlasovMeasure f t` by `rfl`.

1. Bridge lemma `slicedBounds_of_vpBounds`: VPBounds + `IsClassicalVPSolution` give
   `SlicedBounds ω f t c' Cb` (continuity from `hf.contDiff`; mass from `integral_eq_one`,
   `hf.integrable t`, `hf.nonneg`, `ofReal_integral_eq_lintegral_ofReal`). Reusable in S4 Colouring.
2. A := max 1 (C₁ + 1), D := 4; S := {Z | C_A ε⁻¹ < Σ_i ‖Σ_{k∈univ} C_ik‖²} is exceptional;
   `Σ_{k∈univ} C_ik = ΔF_i` (`Finset.sum_erase`, C_ii = 0).
3. Deterministic: Σ_i ‖ΔF_i‖² ≤ Bdet := N(ε⁻² + |Cb|)² ≤ (1+|Cb|)² N^{3.04} (ε⁻² = N^{1.02}).
4. N ≥ N₀: lintegral ≤ C_A ε⁻¹ + Bdet·(e^{-(A-C₁)p} + C_D N^{-4}); e^{-(A-C₁)p} ≤ e^{-u},
   u = N^{0.14}; N^{3.04} ≤ N^{0.51}·u^{19} (0.14·19 = 2.66 ≥ 2.53) and u^{19} e^{-u} ≤ 19!
   (`Real.pow_div_factorial_le_exp`); C_D N^{-4} N^{3.04} ≤ |C_D|.
5. 2 ≤ N < N₀: lintegral ≤ Bdet ≤ (1+|Cb|)² N₀⁴ ≤ that·ε⁻¹ (ε⁻¹ ≥ 1, probability measure).
   C := C_A + (1+|Cb|)²(19! + |C_D| + N₀⁴).
