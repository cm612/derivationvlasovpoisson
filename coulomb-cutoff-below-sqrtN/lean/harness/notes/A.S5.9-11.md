# A.S5.9-11: Remark 7 (fluctuations), DECOMPOSE

Paper: rev4 L796-831 (R4.5.3). Files: `Short/S5Consequences/Adjoint.lean` (A.S5.9),
`FluctIdentity.lean` (A.S5.10), `FluctIncrement.lean` (new, step (4) of A.S5.11),
`Fluctuations.lean` (A.S5.11). All four compile; each node is proved from its pieces.

## Statement check

* A.S5.9 `adjoint_solution_C2b`: consistent. True as stated: constants depend on the class only
  (through `vp_bounds_holds` and the flow bounds); `Λ < 0` makes it vacuous; existence on the closed
  `[-1, T+1]`, equation on the open window.
* A.S5.10 `fluct_derivative_identity`: consistent, and the sign (Q3) is right. Computation, with
  `ψ = ∇_v b`, `A(x) = ∫ K(y-x)·ψ f`, `g = Π₂h`, `c = Π₁Π₂h`:
  `D = ∑_i[-A(x_i) + ψ_i·(F_i - E(x_i))] + N ∫ψ·E dμ`;
  `∑_i ψ_i·F_i = (1/N)∑_{i<j} U + ((N-1)/N)∑_i g(z_i) - ((N-1)/2) c`;
  `g = ψ·E^ε + A^ε`, `c = 2∫ψ·E^ε dμ` (not 0: `∫ ∇_v b f dv ≠ 0`, unlike `eq:centred`).
  Hence `D = (1/N)∑_{i<j}U + O(Nε²) + O(1) = -𝓡 + O(1 + Nε²)`, `𝓡 = -(1/N)∑U`.
* A.S5.11 `FluctuationStatement`: consistent. Holds for every adjoint solution in `C²_b` (the
  argument never uses uniqueness). Lean detail: `Φ N` for `N < 2` is unconstrained; the proof
  replaces it by the initial vector there (`sampleFluctVector`), harmless for `Tendsto`.
* No STATEMENT_ISSUE.

## A.S5.9 pieces (Adjoint.lean)

Notation: `χ r s z` is the characteristic (`IsVlasovCharacteristic`, `exists_vlasovCharacteristic`),
`A_r = adjointSource ω f b r`, `j_r(y) = ∫ ∇_w b_r(y,w) f_r(y,w) dw` (current), so by Fubini
`A_r(x) = ∫ K(y-x)·j_r(y) dy = -∑_k (kernelConv ω (j_r)_k x)_k`.
Mild form: `b_s(z) = φ(χ_{t,s} z) + ∫_s^t A_r(X_{r,s} z) dr` (`adjointMild`). The node is
`adjointMild_fixedPoint` + `adjointMild_isAdjointSolution` + `exists_vlasovCharacteristic`.

1. `adjointSource_C2b` (H). Poisson estimates. `|A| ≤ ‖∇b‖ ∫|K(y-x)|ρ ≤ CΛ` (`norm_kernelConv_le`,
   densities bounded by `VPBounds.rho_le`). `∇A = K ∗ ∇j` (`hasFDerivAt_kernelConv`,
   `fderiv_kernelConv_apply`). `∇²A` by `norm_iteratedFDeriv_two_kernelConv_le` (needs `∇j`
   Hölder): integrate by parts once in `w`,
   `∇_y j_k = ∫ (∂_{w_k} b ∇_y f - ∇_y b ∂_{w_k} f) dw`, only first derivatives of `b`; its
   Lipschitz constant is `≲ Λ sup_y ∫ (|∇f| + |∇²f|) dw ≲ Λ`, since `|∇f| ≤ C f`,
   `|∇²f| ≤ (C + C²) f ≤ (C+C²) C e^{-c'|w|}` (`VPBounds`: `log f ∈ C²_b`, decay). Lipschitz plus
   bounded gives `α`-Hölder for any `α < 1`. Differentiation under `∫ dw`:
   `hasFDerivAt_integral_of_dominated_of_fderiv_le`; IBP in `w`: `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`
   (Mathlib `Mathlib/Analysis/Calculus/LineDeriv/IntegrationByParts.lean`) or 1-D
   `integral_mul_deriv_eq_deriv_mul` slicewise. This is the largest leaf; split further on the
   first failure into (a) `j ∈ C¹` with formula, (b) `∇j` Lipschitz, (c) the three kernel bounds.
2. `adjointSource_sub` (L). Linearity of the Bochner integral; integrability of each integrand
   from `|K(z'.1 - x)| Λ f(z')` integrable (`integrable_kernelConv_integrand` after Fubini, or
   bound by the near/far split as in `SupBound.lean`); `vGrad (b - b') = vGrad b - vGrad b'`
   (`gradient` is linear for differentiable slices).
3. `adjointSource_continuousOn` (M). Dominated convergence
   (`continuousOn_of_dominated` / `continuous_of_dominated`) in `(r, x)`; dominating function
   `Λ |K(y - x)| sup_{|r|≤T+1} f_r(y,w)` after the change of variables `y ↦ y + x`; use
   `f_r ≤ C e^{-c'|w|}` near `|y| ≤ 1` and the `L¹` bound far away. Joint continuity of `f`
   from `IsClassicalVPSolution.contDiff`.
4. `characteristic_C2b` (M). First and second variation equations for the field
   `(v, E_s(x))` with `‖∇E‖, ‖∇²E‖ ≤ C` on `[-1,T+1]` (`vp_bounds_holds`): Grönwall gives
   `‖Dχ‖ ≤ e^{(1+C)|r-s|}`, `‖D²χ‖ ≤ C'`. Tools: `Infra/VP/BoundsParts/FlowTools.lean`
   (`flow_hasFDerivAt_variation_of_continuous`, `exists_second_variation`,
   `norm_second_variation_le`, `hasFDerivAt_flow_fderiv_of_second_variation`), time-dependent
   flow in `Infra/Flow/TimeDependent.lean`. Check whether `Infra/VP/Bounds.lean` already
   records these flow bounds before reproving.
5. `adjointMild_volterra` (M). Chain rule: `D²(φ∘χ) = D²φ(Dχ,Dχ) + Dφ D²χ`, so
   `‖φ∘χ_{t,s}‖_{C²} ≤ 3 C_χ² Λ` (`norm_iteratedFDeriv_comp_le` or by hand). The difference
   `(𝓜b - 𝓜b')_s = ∫_s^t A[b - b']_r(X_{r,s} z) dr` (`adjointSource_sub`), each `r`-integrand
   `C²` with radius `3 C_χ² C_A Δ(r)` (`adjointSource_C2b`); differentiate twice under
   `∫ dr` on a compact interval (`hasFDerivAt_integral_of_dominated_of_fderiv_le` for the
   interval integral), giving radius `C_V |∫_s^t Δ|`.
6. `adjointMild_fixedPoint` (H). Picard: `b⁰_s = φ∘χ_{t,s}`, `b^{n+1} = 𝓜 b^n`. By (5)
   `‖b^{n+1}_s - b^n_s‖_{C²} ≤ C_VΛ (C_V|s-t|)^n/n!`, so `b^n_s` and their first two derivatives
   converge uniformly on `[-1,T+1] × ℝ⁶`; the limit is `C²` with the limit derivatives
   (`hasFDerivAt_of_tendstoUniformly`, twice), radius `C = C_VΛ e^{C_V(T+2)}`. The mild equation
   passes to the limit (uniform convergence of `A[b^n]` by (1),(2)). Joint continuity of `b^n`,
   `∇b^n` (hence `∇_v b^n`) by induction from the mild formula and (3),(4), preserved by uniform
   limits (`TendstoUniformlyOn.continuousOn`). Possible alternative: Banach fixed point
   (`ContractingWith.fixedPoint`) in a weighted sup-norm on a complete space of `C²_b` families;
   the iteration above avoids building that space.
7. `adjointMild_isAdjointSolution` (H). `b_t = φ`: `χ t t = id` (`IsVlasovCharacteristic.self`),
   empty integral. Along a characteristic, flow property `χ_{r,u}∘χ_{u,s} = χ_{r,s}`
   (`IsVlasovCharacteristic.comp`) gives `b_u(χ_{u,s} z) = φ(χ_{t,s}z) + ∫_u^t A_r(X_{r,s}z) dr`,
   derivative `-A_u(X_{u,s}z)` (FTC, `intervalIntegral.integral_hasDerivAt_left`, continuity
   from (3)). Joint `C¹` on the open window: from the mild formula, `∂_s χ_{t,s}(z) =
   -Dχ_{t,s}(z)(v, E_s(x))` and continuity of `∇_x A_r` in `(r,x)` (needs `∇_z b` jointly
   continuous: `hcont'`). Then `fderiv (b) (s,z) (1,(v,E_s x))` equals the derivative along
   the characteristic (chain rule `HasFDerivAt.comp_hasDerivAt`).

## A.S5.10 pieces (FluctIdentity.lean)

Node = `fluctSum_hasDNDerivAt` + `fluctDeriv_add_Rcal_le` (proved).

1. `hasDerivAt_adjoint_particle` (M). `HasFDerivAt` of the joint map at `(s, z_i)` (from
   `ContDiffOn` on an open set: `ContDiffOn.differentiableOn`, `isOpen_Ioo.prod isOpen_univ`),
   compose with `r ↦ (s + r, Φ_r Z i)` whose derivative is `(1, (v_i, F_i))`
   (`hΦ.deriv`, `hasDerivAt_pi`). Split `(1,(v,F)) = (1,(v,E)) + (0,(0,F-E))`; first term is
   `-A` by `hbe.equation`; second is `⟪vGrad b s z_i, F - E⟫`: restrict the derivative to the
   velocity slot (`hasFDerivAt_prodMk_right`, as in `gradient_slice_eq`) and
   `InnerProductSpace.toDual_symm_apply`.
2. `hasDerivAt_integral_adjoint` (H-). `μ_u = (χ_{u,0})_# μ_0` (`map_characteristic_eq`,
   `Infra/VP/Transport.lean`), so `∫ b_u dμ_u = ∫ b_u(χ_{u,0} z) dμ_0`. The integrand has
   `u`-derivative `-A_u(X_{u,0}z)` (adjoint equation and characteristic ODE, chain rule as in
   1), bounded by `C_A Λ` for `u` near `s` (`adjointSource_C2b`, k = 0). Differentiate under the
   integral: `hasDerivAt_integral_of_dominated_loc_of_deriv_le` (dominating constant, `μ_0`
   probability). Push back with `integral_map`.
3. `integral_adjointSource_eq` (M). Fubini (`integral_integral_swap`) in
   `∫ρ_s(x)∫K(y-x)·ψ(y,w)f(y,w) dy dw dx`; `∫K(y-x)ρ_s(x)dx = E_s(y)` (`selfField`,
   `coulombKernel_neg`). Integrability: `Λ ∫∫|K(y-x)|ρ(x) f(y,w) ≤ Λ C` (`norm_kernelConv_le`
   applied to `|K| ∗ ρ`). Also `∫ g(x) dμ_s = ∫ g ρ_s` (`integral_f_mul_fst`,
   `integral_vlasovMeasure_eq_smul` in `S2Log/Centring.lean`).
4. `fluctSum_hasDNDerivAt` (L). `HasDerivAt.sum` over `i` of piece 1 minus `N •` piece 2, rewrite
   with piece 3; `HasDNDerivAt` unfolds to `HasDerivAt (fun r => …(s + r)(Φ r Z)) _ 0`.
5. `sum_inner_force_eq_pairs` (L/M). Pure algebra: `particleForce`, `sum_erase_eq_sum_Ioi`
   (`S2Log/Centred.lean`), oddness, `UQ` expanded, `projFirst_hQ_eq_projSecond`,
   `∑_{i<j}(g_i + g_j) = (N-1)∑ g_i`, `#{i<j} = N(N-1)/2`. Model: the proof of
   `score_defect_sub_Rcal_le`.
6. `projSecond_hQ_vGrad` (M). Split `hQ` into the two inner products, integrate
   (`integral_sub`, integrability from bounded `ψ`, bounded `K_ε`, finite `μ_s`), first term
   `⟪ψ(z), E^ε(x)⟫` via `integral_vlasovMeasure_eq_smul`-type lemma (`∫ K_ε(x-x') dμ(z') =
   ∫ ρ(y) K_ε(x-y) dy`), second term is `A^ε` after `K_ε(x-x') = -K_ε(x'-x)` and
   `vlasovMeasure = withDensity` (`integral_withDensity_eq_integral_toReal_smul` /
   `integral_withDensity_eq_integral_smul`). Model: `projSecond_hQ_score`.
7. `integral_projSecond_hQ_vGrad` (M). Integrate 6 against `μ_s`: `∫ A^ε ρ = ∫ψ·E^ε dμ`
   (Fubini as in 3, with `K_ε` bounded: easier).
8. `adjointSource_sub_cutoff_le` (M). Componentwise `field_sub_cutoff_aux` (`S2Log/FieldError.lean`)
   with `ρ := j_k`: integrable, continuous, `|j_k| ≤ Λ ρ_s ≤ Λ C'`, Lipschitz with constant
   `≲ Λ(1 + C) C ∫ e^{-c'|w|}` (differentiate under `∫ dw`, `|∇_y(∂_w b f)| ≤ Λ(1+C) f`),
   after Fubini `A^Q(x) = -∑_k (∫ j_k(y) • Q(x - y) dy)_k`.
9. `fluctDeriv_add_Rcal_le` (M). Arithmetic: insert 5 (with `Q = K_ε`, odd), 6, 7 into `fluctDeriv`
   (`forceDefect = F_i - E`); remainder `∑_i[(A^ε-A)(x_i) + ψ_i·(E^ε-E)(x_i)] + N∫ψ·(E-E^ε)dμ`
   is `≤ 3NΛ(C₀ + C₀')ε²` (8, `selfField_sub_cutoff_le`), and
   `-(1/N)∑_i g(z_i) + ∫ψ·E^ε dμ` is `≤ 2Λ(|E^ε| + |A^ε|)_∞ + Λ|E^ε|_∞` with
   `|E^ε| ≤ |E| + C₀ε²`, `|A^ε| ≤ |A| + C₀ε²`. `μ_s` probability (`VPBounds.integral_eq_one`).
   Constant uniform in the data class: all inputs are.

## A.S5.11 pieces

### FluctIncrement.lean (step (4): `⟨𝒵_N(t),φ⟩ = ⟨𝒵_N(0),b_0⟩ + O_ℙ(p/√N)`)

1. `isBoundedC1Family_clampedVGrad` (M). `ψ_s = ∇_v b_{clamp(s)}`, clamp into `[-1/2, T+1/2]`
   (needed: `IsBoundedC1Family` asks joint continuity on the closed `[-1,T+1]`, while `b` is
   jointly `C¹` only on the open window). Continuity: `∇_v b = velGrad ∘ (fderiv of the joint
   map restricted to the phase slot)` on the open window (`ContDiffOn.continuousOn_fderiv_of_isOpen`),
   composed with the continuous clamp. `C¹` and bounds as in `score_boundedC1_family`
   (`gradient_slice_eq`, `norm_velGrad_le`, `norm_iteratedFDeriv_one`,
   `norm_iteratedFDeriv_fderiv`).
2. `Rcal_clampedVGrad` (proved).
3. `abs_Rcal_le_of_norm_le` (L). `|hQ| ≤ 2Ψ ε^{-2}` (`norm_maxCutoffKernel_le`),
   `|Π h| ≤ 2Ψε^{-2}` (`norm_integral_le_of_norm_le_const`, probability), `|U| ≤ 8Ψε^{-2}`,
   `ε^{-2} = N^{51/50} ≤ N²`, `≤ N²` pairs, factor `1/N`.
4. `hasDerivAt_fluctSum_flow` (L/M). `fluct_derivative_identity` at `(u, Φ_u Z₀)`;
   `Φ_r(Φ_u Z₀) = Φ_{r+u} Z₀` by `flow_add` (`Infra/Flow/Group.lean`; the particle field is
   Lipschitz: `isCutoffKernel_maxCutoffKernel_aux`, as used in `logRatio_deriv`/`Mesh.lean`);
   `HasDerivAt.comp_add_const`/shift to get `HasDerivAt g d u`, then `d = deriv g u`
   (`HasDerivAt.deriv`).
5. `fluct_increment_measure_le` (H-, template `bootstrap_event_le` + `bootstrap_step`).
   Prop. 3 = `fixed_time_of_averaging` with `ψ = clampedVGrad T b`, `Ψ = Λ`, `A = C_tr + 2`
   (`C_tr` of `transfer_fixed_time_estimates`), `δ = 1`: get `P, Q, κ, N₁, N₀, G`. For
   `Z₀` off the bad events, `increment_bound_of_exceptional_times` with `g = -fluctSum`,
   `g' = -deriv`, `Qt r = Q(r, Φ_r Z₀)`, `q r = P(r, Φ_r Z₀)`, `E = {r ∈ [0,t] : (r, Φ_r Z₀) ∈ G}`,
   `a = C₁(1+Nε²) + C A p` (piece 4 and `FixedTimeBad`, with `Rcal_clampedVGrad`),
   `L = 8ΛN³ + 2C₁` (piece 3), `Lq = N^κ` (velocities `≤ N²`), `η = q_N`; plus
   `|P(t)|, |P(0)| ≤ p`. Bad events: velocities (`initial_velocities_le`,
   `velocities_le_of_initial`); `Z₀ ∈ G_0`, `Φ_t Z₀ ∈ G_t` (`transfer_fixed_time_estimates`
   with `S = G_s` slice, `ParamExceptional`); exceptional times
   (`exceptional_times_small` with `E' = {(r, Z₀) | (r, Φ_r Z₀) ∈ G}` measurable by
   `measurable_particleFlow`/`continuous_particleFlow`, slices `≤ e^{-2p} + C_D N^{-D} =: q_N²`);
   null set of clause 2 (`initialLaw_absolutelyContinuous`). Choose `D` with
   `(8ΛN³ + N^κ) q_N ≤ 1` and `T q_N + 2(e^{-2p} + C_D N^{-D}) + C_D' N^{-D} ≤ C₃ N^{-1/2}`
   eventually (`eventually_rpow_mul_exp_lt`, `tendsto_pScale_atTop`). Outer-measure
   subadditivity as in `bootstrap_event_le`.
6. `tendsto_measure_of_increment_le` (L). `{δ < N^{-1/2}|Δ|} ⊆ {C₂p < |Δ|}` once
   `C₂ N^{7/50} ≤ δ N^{1/2}`; `ENNReal.tendsto_ofReal` of `C₃ N^{-1/2} → 0`
   (`tendsto_rpow_neg_atTop`), `tendsto_of_tendsto_of_tendsto_of_le_of_le'`.
7. `fluct_increment_tendsto` (proved from 5, 6).

### Fluctuations.lean (CLT; Mathlib route as decided by the orchestrator)

1. `map_firstN_sampleLaw` (L/M). `Measure.pi_eq`: on boxes `∏ s_i`, preimage is
   `{x | ∀ i < N, x i ∈ s_i}`, measure `∏ μ(s_i)` by `Measure.infinitePi_pi`; measurability of
   `firstN` (`measurable_pi_lambda`).
2. `clt_initialFluctVector` (M). `tendstoInDistribution_inv_sqrt_smul_sum_sub` with
   `X n x = toLp (fun k => b_k(0)(x n))`, `Y = id`, `P' = multivariateGaussian 0 S`
   (`HasLaw.id`); `iIndepFun_infinitePi`, `IdentDistrib` from `Measure.infinitePi_map_eval`,
   `MemLp.of_bound` (bounded continuous), `hcov`: `cov` of coordinates under `sampleLaw` equals
   `cov[b_k 0, b_l 0; initialMeasure fin]` (`infinitePi_map_eval`, `covariance_map`), and
   `initialMeasure fin = vlasovMeasure f 0` by `h0` (as in `fluctCovMatrix_posSemidef`).
   Identify `(√N)⁻¹ • (∑_{k<N} X k - N • P[X 0])` with `initialFluctVector f b N`:
   `Real.sqrt_eq_rpow`, `Real.rpow_neg`, `Fin.sum_univ_eq_sum_range`, coordinates of the
   Bochner integral in `EuclideanSpace` (`PiLp` integral via the continuous linear
   `EuclideanSpace.proj`, `ContinuousLinearMap.integral_comp_comm`).
3. `sampleFluctVector_sub_tendstoInMeasure` (M). `tendstoInMeasure_iff_norm`; for `N ≥ 2`,
   coordinate `k` of the difference is `N^{-1/2}(fluctSum b_k (t_k)(Φ_{t_k} Z₀) -
   fluctSum b_k 0 Z₀)` after `(hb k).terminal` and `fluctSum` unfolding (`Φ_0 = id` not
   needed: both sides use `firstN N x` directly); `‖v‖ ≤ ∑_k |v_k|`
   (`EuclideanSpace.norm_eq`, `Real.sqrt_le_sqrt`, or `PiLp.norm_le_...`), so
   `{δ ≤ ‖·‖} ⊆ ⋃_k {δ/m ≤ |·_k|}`; measure of each via `map_firstN_sampleLaw`
   (`Measure.map_apply` or `le_map_apply` for non-measurable sets) and
   `fluct_increment_tendsto` (with `δ/(2m)`), `tendsto_finset_sum`.
4. `aemeasurable_sampleFluctVector` (L). Split on `2 ≤ N`; `continuous_particleFlow`, `hφ`,
   continuity of `b_k 0` (`AdjointC2b.contDiff` at `0 ∈ [-1,T+1]`), `measurable_pi_lambda`,
   `Measurable.aemeasurable`; `fluctSum` is a finite sum of continuous functions.
5. `integral_sampleFluctVector` (L). `if_pos hN`, `integral_map` with `map_firstN_sampleLaw`.
6. `fluctuation_clt_holds` (proved from 2-5, `tendstoInDistribution_of_tendstoInMeasure_sub`,
   `tendstoInDistribution_iff_forall_integral_rclike_tendsto`).

## DEVIATIONS from the paper

* A.S5.9: existence via an explicit mild formulation and Picard iteration (the paper says
  "iteration along characteristics and Poisson estimates"; same route made explicit). The
  `∇²A` bound uses the integration by parts in `w` on `∇j` (one derivative of `j` moved), with
  the Hölder Poisson estimate `norm_iteratedFDeriv_two_kernelConv_le`; the paper applies it
  to "the velocity integral of `f_s ∇_w b_s`", same idea. Note: `f_in ∈ C²` only, so `∇²f` is not
  Hölder and the IBP is essential.
* A.S5.10: `Π₁Π₂h^{K_ε} = 2∫ψ·E^ε dμ ≠ 0` for `ψ = ∇_v b` (it vanishes for the score); it cancels
  with the `N ∫ψ·E dμ` from `d/ds ∫ b_s dμ_s` up to `O(1 + Nε²)`. The paper's "by expansion"
  covers this; recorded since the Lean proof must track it.
* A.S5.11: Prop. 3 is applied to the time-clamped family `∇_v b_{clamp(s)}` (joint continuity on
  the closed window); the increment is integrated with one fixed `A` (no stopping/doubling,
  since `eq:log` is available through `transfer_fixed_time_estimates`); the CLT is Mathlib's
  multivariate CLT on the sample space `ℕ → Phase` with Slutsky
  (`tendstoInDistribution_of_tendstoInMeasure_sub`), instead of the planned B.I7.5.

## Risks

H: `adjointSource_C2b`, `adjointMild_fixedPoint`, `adjointMild_isAdjointSolution`,
`hasDerivAt_integral_adjoint` (H-), `fluct_increment_measure_le` (H-).
M: `adjointSource_continuousOn`, `characteristic_C2b`, `adjointMild_volterra`,
`hasDerivAt_adjoint_particle`, `integral_adjointSource_eq`, `projSecond_hQ_vGrad`,
`integral_projSecond_hQ_vGrad`, `adjointSource_sub_cutoff_le`, `fluctDeriv_add_Rcal_le`,
`isBoundedC1Family_clampedVGrad`, `clt_initialFluctVector`,
`sampleFluctVector_sub_tendstoInMeasure`, `map_firstN_sampleLaw` (L/M),
`sum_inner_force_eq_pairs` (L/M), `hasDerivAt_fluctSum_flow` (L/M).
L: `adjointSource_sub`, `fluctSum_hasDNDerivAt`, `abs_Rcal_le_of_norm_le`,
`tendsto_measure_of_increment_le`, `aemeasurable_sampleFluctVector`,
`integral_sampleFluctVector`.
