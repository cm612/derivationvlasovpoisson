# Mathlib v4.37.0 coverage (lean-scout, grep-confirmed 2026-12-16; #check pending until oleans exist)

Present (name — module):
- `MeasureTheory.Measure.pi`, `pi.instIsProbabilityMeasure` — Mathlib.MeasureTheory.Constructions.Pi
- `ProbabilityTheory.iIndepFun_pi` — Mathlib.Probability.Independence.Basic
- `measurePreserving_piFinSuccAbove`, `measurePreserving_piEquivPiSubtypeProd`, `measurePreserving_piCongrLeft`, `Measure.pi_map_piCongrLeft` — Mathlib.MeasureTheory.Constructions.Pi
- `HasPDF`, `pdf` — Mathlib.Probability.Density; `withDensity_apply`; `rnDeriv` — Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
- `tvDist`, `etvDist` — Mathlib.MeasureTheory.Measure.TotalVariation.Defs; `tvDist_eq_integral_abs_rnDeriv_of_ac` — ...TotalVariation.Basic
- `InformationTheory.klDiv` — Mathlib.InformationTheory.KullbackLeibler.Basic; `klDiv_compProd_eq_add`, `klDiv_compProd_left` — ...ChainRule; `klDiv_map_le` — ...DataProcessing
- Hoeffding: `hasSubgaussianMGF_of_mem_Icc`, `measure_sum_ge_le_of_iIndepFun` — Mathlib.Probability.Moments.SubGaussian
- Markov/Chebyshev: `meas_ge_le_lintegral_div`, `mul_meas_ge_le_pow_eLpNorm`, `meas_ge_le_variance_div_sq`
- Fubini: `lintegral_prod`, `integral_prod`
- Change of variables: `integral_image_eq_integral_abs_det_fderiv_smul`, `lintegral_abs_det_fderiv_eq_addHaar_image`, `map_withDensity_abs_det_fderiv_eq_addHaar` — Mathlib.MeasureTheory.Function.Jacobian; `addHaar_preimage_linearMap` — ...Lebesgue.EqHaar
- Stopping times `IsStoppingTime`; optional sampling
- `gaussianReal` — Mathlib.Probability.Distributions.Gaussian.Real
- ODE: `IsPicardLindelof`, `exists_forall_mem_closedBall_eq_hasDerivWithinAt_lipschitzOnWith`, `ODE_solution_unique`, `ODE_solution_unique_univ` — Mathlib.Analysis.ODE.ExistUnique / .PicardLindelof; Gronwall `gronwallBound`, `norm_le_gronwallBound_of_norm_deriv_right_le`, `dist_le_of_approx_trajectories_ODE` — Mathlib.Analysis.ODE.Gronwall
- `EuclideanSpace.norm_eq`, `EuclideanSpace.volume_ball` — Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
- Radial integrals `integral_fun_norm_addHaar` — Mathlib.MeasureTheory.Constructions.HaarToSphere; `integrableOn_ball_of_norm_le_rpow` — Mathlib.Analysis.SpecialFunctions.Pow.Integral; `finite_integral_one_add_norm`, `integrable_rpow_neg_one_add_norm_sq` — Mathlib.Analysis.SpecialFunctions.JapaneseBracket
- Convolution `MeasureTheory.convolution`; `HasCompactSupport.hasFDerivAt_convolution_right/left`, `HasCompactSupport.contDiff_convolution_right` — Mathlib.Analysis.Calculus.ContDiff.Convolution
- `LipschitzWith`, `HolderWith`, `HolderOnWith`; `Convex.lipschitzOnWith_of_nnNorm_fderiv_le` — Mathlib.Analysis.Calculus.MeanValue
- `BoundedContinuousFunction`; integration by parts `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable` — Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
- Differentiation under the integral `hasFDerivAt_integral_of_dominated_of_fderiv_le` — Mathlib.Analysis.Calculus.ParametricIntegral
- Fourier `VectorFourier.fourierIntegral`, `Fourier.fourierTransformₗᵢ`; Sobolev/Bessel potential spaces — Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace, Mathlib.Analysis.Distribution.Sobolev
- Laplacian `laplacianWithin`, `HarmonicAt` — Mathlib.Analysis.InnerProductSpace.Laplacian / .Harmonic.Basic

NOT FOUND (library must supply, H4): Pinsker; Bernstein; Khintchine/Rosenthal/McDiarmid; U-statistics, decoupling, Giné–Latała–Zinn; Newtonian potential and Poisson estimates (Hölder/Schauder, Calderón–Zygmund); Schur test; Liouville (volume preservation of flows), Jacobi formula; transport equation / characteristics; differentiability of flows in initial data; global flow for globally Lipschitz fields; relative entropy of product measures (only via chain rule); CLT; Donsker–Varadhan; de Finetti; strong Markov; multidimensional divergence theorem; a C^k_b space.
