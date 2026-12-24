# STRESS-CHORD: decomposition of D4 (second conjunct of `stress_chord_bound`) and D5 (`pair_correction_bound`)

Statements: `harness/blueprint/lean/StressChord.lean` (compiles against `RepulsiveChaos.Stress.Correction`, only `sorry`
warnings; namespace `RepulsiveChaos.StressChord`). Sources: `BLOCKING-D2b.md` D36 item 3, `STRESS.md` D4/D5,
`Coulomb-repulsive.tex` stress section (III:eq:acc, III:eq:U, III:eq:C). Sizes are expected lines of proof
(none above 150; the three marked RISK should be split by the writer as indicated).

Conventions: `τ` scaled time on `[0, Hs]`, `' = d/dτ`, `ℓ = ell p H = λ/H² ≤ λ`, `r = scaledR`, `W = scaledW = V_i - V_j`,
`n = scaledN`, `μ = stressMu`, `ψ = stressPsi`, `χ = velocityWeight`, `K_u = chordK`, `Z_u, h_u, V_u` as in the file.
All constants are chosen before `n, d, p, a, P, H, s, c`; none depends on `φ` (the bounded Hessian of
`AdmissibleTest` is used only qualitatively for regularity, never quantitatively).

## 0. Findings

* No statement defect found: `stress_chord_bound` and `pair_correction_bound` are consistent with the TeX at `n = 0, 1`,
  `s = 0`, `d = 0`. `n ≤ 1`: no pairs, both sides are explicit (`chordBudgetU = 0`, RHS `≥ 0`). `s = 0`: `Icc 0 0` is null.
  `d = 0`: `Space 1` has only the time coordinate; `‖(0,Px)‖ ≤ ‖x‖` holds, `Z_i - Z_j = 0`, `z = 0`, everything degenerates correctly.
* `actionFamily < ⊤` comes from `action_facts`, so `toReal` is faithful (E4, F19).
* Genuine subtlety (handled): in D5 the force term is not multiplied by `ψ`. The interpolation/cancellation is applied
  only to the `ψ` part; on `{ψ < 1}` (so `‖W‖ > 10`) the force term is bounded crudely (no Hessian) by `C F_H (wt_i + wt_j) ≤ C F_H ‖W‖`
  (this is `remD`, budget `budgetW`). The `(1-ψ) S ∫ χ_u pQp ≥ 0` piece is dropped by sign. Nothing like it is used for `E2`, which keeps its `ψ`.
* The Hessian pairing `⟨D²A[n,n], Q h_u⟩` is controlled by Cauchy-Schwarz (`hessian_cauchy`): `‖D²A[n,n]‖` is not
  uniformly Hessian-bounded, but `D²A[n,n] = D²χ[n,n] h_u + 2 Dχ[n] p` gives `χ_u K_u` and `χ_u √(pQp) √K_u`; the latter is
  absorbed by `α·pressure + C_α ℓ μ ψ χ_u K_u` (this is the only source of `α` and of `C_α`, hence of `chordBudgetU` in D5).
* `|c(r)| ≤ 12 S_H` (`correction_primitive_facts`) is what makes `|c| |n'| ≤ 12 F_H ‖W^⊥‖`, no `1/r` singularity.

## 1. Item (1): which form of absolute continuity

Recommended: the integral representation, not a new field in `StressData`. `vel_ode` gives, after `t = τ/H`
(`integral_comp_div`-type change of variable, `scaledV_repr`), `V_i(τ) = V_i(0) + ∫_0^τ scaledAccel`, with `scaledAccel`
interval integrable (`‖dimAccel‖ ≤ n λ + ‖f‖`, `ext_int`, measurability from continuity of `x` and `ext_meas`, `C1`).
Then:

1. `ac_of_integral_repr` (A1): vector-valued AC. Mathlib's `IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral`
   is real valued, so prove directly with `absolutelyContinuousOnInterval_iff` (epsilon-delta): `‖g x - g y‖ ≤ |G x - G y|` with
   `G t = ∫_α^t ‖γ‖` real AC; push through `LipschitzWith.comp_absolutelyContinuousOnInterval`-style monotone comparison, ~60 lines.
2. `hasDerivAt_ae_of_integral_repr` (A2): `IntervalIntegrable.ae_hasDerivAt_integral` (Lebesgue differentiation, vector valued);
   `g` equals `g α + ∫` on `[α,β]`, so a.e. interior `HasDerivAt`.
3. AC of every `C¹` function of the state (A3): `LocallyLipschitzOn.exists_lipschitzOnWith_of_compact` on the compact image, then
   `LipschitzOnWith.comp_absolutelyContinuousOnInterval`. Products: `AbsolutelyContinuousOnInterval.mul`.
4. FTC and integration by parts with explicit a.e. derivatives (A4, A5, A6): Mathlib states them with `deriv`
   (`AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`, `.integral_deriv_mul_eq_sub`, `.integral_mul_deriv_eq_deriv_mul`);
   convert with `integral_congr_ae` and the a.e. `HasDerivAt`. Stating everything with explicit derivatives avoids the junk values of
   `deriv` at `τ = 0` and where `x` is only differentiable within `[0,T]` (`pos_ode` is `HasDerivWithinAt`; use interior points `Ioo 0 (Hs)`, where `HasDerivAt` holds since `Hs/H = s ≤ T`... the interior of `[0,Hs]` maps into `(0,T)`).
No Fubini is needed for (1). Fubini is needed once for `u` (E5) and for F13, always with continuous integrands on compact rectangles
(`pressure_chord_cont`, `pressure_frameZ_cont`, ... in `Stress/Pressure/Meas.lean`).

Mathlib names to `#check` first: `AbsolutelyContinuousOnInterval`, `absolutelyContinuousOnInterval_iff`,
`AbsolutelyContinuousOnInterval.{mul,add,smul,sub,const_mul,continuousOn,integral_deriv_eq_sub,integral_deriv_mul_eq_sub,integral_mul_deriv_eq_deriv_mul}`,
`LipschitzOnWith.comp_absolutelyContinuousOnInterval`, `ContDiffOn.absolutelyContinuousOnInterval`,
`IntervalIntegrable.ae_hasDerivAt_integral`, `LocallyLipschitzOn.exists_lipschitzOnWith_of_compact`,
`ContDiff.parametric_intervalIntegral`, `ContDiffOn.parametric_intervalIntegral`, `hasFDerivAt_integral_of_dominated_of_fderiv_le`.

## 2. Part A: generic calculus (sizes)

| lemma | what | size |
|---|---|---|
| `ac_of_integral_repr` (A1) | epsilon-delta vector AC | 60 |
| `hasDerivAt_ae_of_integral_repr` (A2) | Lebesgue differentiation | 40 |
| `ac_comp_contDiffOn` (A3) | C¹ of AC is AC | 50 |
| `ac_ftc` (A4) | FTC, explicit a.e. derivative | 30 |
| `ac_ibp` (A5) | IBP, explicit a.e. derivatives | 40 |
| `double_ibp` (A6) | `∫ m D z'' = [m D z' - m' D z] + ∫ (m'' D z + m' D' z - m D' z')`; two applications of A5 with `f = m D`, `g = z'`, then `f = m' D`, `g = z` (product rule for `m D`, `m' D` via `.mul`) | 70 |

Note: in A6 the left integrand `m D z''` is not assumed integrable; A5 gives integrability of `f' ` and `g'` only through the AC
hypotheses (`z''` is the a.e. derivative of an AC function, hence integrable by `intervalIntegrable_deriv`). Everything that
the assembly integrates is either continuous, or a.e. bounded by an integrable function (`accelSum`, C1).

## 3. Part B: elementary functions (item 2, item 5)

| lemma | proof (few lines) | size |
|---|---|---|
| `stressMu_facts` (B1) | `μ = 1/(1+s(r-1)(r-1))`, `s = smoothSwitch`; `r ≥ 2`: `μ = 1/r` exactly, so `μ' = -μ²`, `μ'' = 2μ³`; on `[1,2]` all derivatives are continuous on a compact set and `μ ≥ 1/3`; `r ≤ 1`: constant. `1/(1+r) ≤ μ`: denominator `≤ 1 + (r-1)`... `≤ 1 + r`; `rμ ≤ 2` since `μ ≤ min(1, 2/r)` | 120 |
| `stressPsi_facts` (B2) | `ψ = 1 - smoothSwitch(‖w‖-10)`, smooth off `w = 0`, constant near 0; `fderiv` bounded by `sup |smoothSwitch'|` (`smoothSwitch` is `Real.smoothTransition` up to a shift; check name) | 70 |
| `velocityWeight_facts` (B3) | `χ = exp(-√(1+‖w‖²))`, `g = √(1+‖w‖²)` smooth with `‖Dg‖ ≤ 1`, all higher derivatives bounded; `D^kχ = χ·poly(Dg,...)`, so `‖D^kχ‖ ≤ C_k χ`. Harnack: `g(w+δ) ≥ g(w) - ‖δ‖` | 110 |
| `frame_sum` (B4) | `χ(w) ≤ ∏_c exp(-|w_c|/√3)`; for `V` fixed the sum over `ℤ³` of `∏_c (1+|V_c-b_c|)^m e^{-|V_c-b_c|/√3}` factorises and each factor is bounded uniformly in `V_c` (compare with `∑_{k∈ℤ} (1+|t-k|)^m e^{-|t-k|/√3}`, bounded uniformly in `t`); a finite sub-sum is bounded by it | 100 |
| `force_vs_mu` (B5) | `S_H = r F/H²`: `r ≤ 1`: `r^{2-σ} ≤ 1 = μ`; `r ≥ 1`: `ℓ r^{-1} ≤ 2ℓ μ`... `μ ≥ 1/(1+r)≥ 1/(2r)`; `ℓ μ² ≤ 4 ℓ r^{-2}` for `r ≥ 1` since `μ ≤ 2/r` | 40 |
| `projection_norms` (B6) | `‖projection P x‖² = ∑_{c∈range P} x_c² ≤ ‖x‖²` (`Fin d ↪ Fin 3` injective); norm of `spaceTimeVector` by Pythagoras (`d = 0` included) | 40 |
| `spaceTimeVector_linear` (B7) | `spaceTimeVector` and `projection` are additive, homogeneous; `chord` is affine | 30 |
| `hessian_cauchy` (B8) | `Q` symmetric PSD (F2 + `quad_nonneg_of_convex`): Cauchy-Schwarz for the PSD form `⟨Q·,·⟩` | 50 |
| `norm_gradient_le` (B9) | convex Lipschitz-1 and differentiable: `‖∇φ‖ ≤ 1` (take directional derivative along `∇φ`, `LipschitzWith.norm_fderiv_le`-type) | 30 |

## 4. Part C: paths (items 1, 2)

| lemma | what | size |
|---|---|---|
| `scaledAccel_intervalIntegrable` (C1) | `‖scaledAccel‖ ≤ (nλ + ‖f‖)/H²`, measurable (continuity of `x` on `[0,T]` and the formula for `dimAccel`; `ext_meas`), `ext_int` | 60 |
| `scaledV_repr` (C2) | `vel_ode` and `integral_comp_div`-type change of variables on `Icc 0 (H s)` (use `integral_scale_div` for the `Icc` version) | 50 |
| `path_regularity` (C3) | A1, A2, C1, C2 for `V_i`; `x(τ/H)` has derivative `V_i` on `Ioo 0 (Hs)` and is Lipschitz-on-compact, hence AC | 120 |
| `pair_radius_regularity` (C4) | `r = ‖x_i - x_j‖`, `r > 0` (`distinct`); chain rule with `‖·‖` smooth off 0; `r' = ⟨n,W⟩`, `r'' = (‖W‖²-⟨n,W⟩²)/r + ⟨n,W'⟩`; `n' = r⁻¹(W - ⟨n,W⟩n)` | 120 |
| `mu_path` (C5) | `m = μ∘r`, `m' = μ'(r) r'`, `m'' = μ''(r) r'² + μ'(r) r''`; bounds from B1: `r|m'| ≤ C μ ‖W‖`, `r|m''| ≤ C(1_{r≥1} μ² ‖W‖² + μ ‖W'‖)` (uses `rμ ≤ 2`, `‖W'‖ ≤ accelSum`) | 140 |
| `weight_path` (C6) | `D = ψ(W) χ(V_u-b)`: AC, `D' = Dψ[W'] χ_u + ψ Dχ[V_u']`, `|D'| ≤ C 1_{‖W‖≤11} χ_u accelSum` (`‖Dψ‖ ≤ C` vanishing off `10 ≤ ‖W‖ ≤ 11`, `|Dχ| ≤ χ`, `‖V_u'‖ ≤ accelSum`) | 100 |

## 5. Part D: chord gap (items 3, 4)

| lemma | what | size |
|---|---|---|
| `chordGap_bounds` (D1) | `‖Z_i-Z_j‖ = ‖P(x_i-x_j)‖ ≤ r` (time components cancel); `z ≥ 0` (convexity); `z ≤ 2u(1-u)‖Z_i-Z_j‖ ≤ 2r` (1-Lipschitz, comparing both endpoints with `φ(Z_u)`); `|z'| ≤ 3(1+‖V_u-b‖+‖W‖)` from `‖∇φ‖ ≤ 1`, `‖h_i‖ ≤ 1+‖V_i-b‖`, `‖V_i-V_u‖ = (1-u)‖W‖` | 90 |
| `chordGap_derivatives` (D2) | chain rule with `Z_u' = h_u` (`frameZ` has derivative `frameH`); `z'` AC: `G = ∇φ` is C^∞ (A3 on the state `(τ, x, V)`) times AC `h`; a.e. derivative `chordGap2`; `K_u` continuous | 150 RISK (split: D2a `z` C¹ with `z'`; D2b `z'` AC with `z''`) |
| `chord_jensen` (D3) | algebra: `K_u = h_u^T Q(Z_u) h_u`; `z'' = (1-u)(K_j + G_j·h_j') + u(K_i + G_i·h_i') - (K_u + G_u·h_u')`, `h' = (0,PV')`, `‖∇φ‖ ≤ 1`, `‖P V'‖ ≤ ‖V'‖` gives `K_u ≤ (1-u)K_j + uK_i - z'' + 2(‖V_i'‖+‖V_j'‖)` (note `(1-u)+u+1 ≤ 2`, then `‖h_u'‖ ≤ (1-u)‖V_j'‖+u‖V_i'‖`) | 70 |

## 6. Part E: D4 assembly (items 6, 7, 8)

| lemma | what | size |
|---|---|---|
| `pair_chord_ibp` (E1) | for fixed `(b,i,j,u)`: multiply D3 by `μψχ_u ≥ 0`, integrate: endpoints `χ_u ≤ e^{11} min(χ_i, χ_j)` on `‖W‖ ≤ 11`, `μψ ≤ 1` give `e^{11}∫μψ(kin_i+kin_j)`; the `z''` term by `double_ibp` (`m = μ∘r`, `D = ψχ_u`, `z`): boundary `[m D z' - m' D z]` bounded by `C pairInd (1+‖V_u-b‖)` at the endpoints (using `0 ≤ z ≤ 2r`, `r|m'| ≤ Cμ‖W‖`, `|z'| ≤ 3(1+‖V_u-b‖+‖W‖)`, `‖W‖ ≤ 11` on `supp D`), and `∫ m'' D z + m' D' z - m D' z'` bounded by `C∫ pairInd(1+‖V_u-b‖) accelSum + C ∫ 1_{r≥1} μ² ‖W‖² ind11 χ_u (1+‖V_u-b‖)` (C5, C6, D1) | 150 RISK (split: E1a the integrated Jensen with kinetic Harnack majorant; E1b `double_ibp` plus the four bounds) |
| `large_radius_budgetW` (E2) | `r ≥ 1`: `ℓ μ² ≤ 4 F_H` (B5); `‖W‖² ≤ 11‖W‖` on `ind11`; `F_H ‖W‖ dτ` and `‖w‖ = H‖W‖`: if `‖w‖ ≤ 1`, `F_H‖W‖² dτ = F‖w‖²/H³ dt ≤ F‖w‖min(1,‖w‖)dt`; else `≤ 11F‖w‖/H² dt`; `integral_scale_div` | 100 |
| `pairInd_frame_sum` (E3) | `pairInd ≤ μ χ_u`, `χ_u ≤ e^{11}...`; `∑_b χ(V_u-b)(1+‖V_u-b‖) ≤ C` (B4 with `m = 1`), `u`-independent | 60 |
| `kinetic_le_action` (E4) | `μψ ≤ 1`; each `i` occurs in at most `n-1 ≤ k` pairs; `kin_i ≥ 0` and `kin_i ≤ density` as the pressure terms are `≥ 0`; `action_facts` | 60 |
| `chordBudgetU_eq` (E5) | `ℓ ∫τ ∑_b∑_{i<j} μψ ∫_u χ_u K_u = ℓ ∑_b∑_{i<j}∫_u∫τ` : continuity of the integrand on `Icc 0 (Hs) ×ˢ Icc 0 1` (`pressure_chord_cont`-type) and `integral_integral_swap` | 90 |
| `chord_budget_second` (E6) | sum E1 over `b` (E3 for the weights), pairs (`≤ k²` pairs for endpoint terms, `ℓ ≤ λ`), `u` (integrate, length 1), `stress_chord_first` (acceleration term: `ℓ C /H (𝓑+kE) ≤ λ C(𝓑 + kE)`), E2 (`C𝓦`), E4 (`λ k A`); `kE ≤ ...` need not be absorbed: it appears in the target | 120 |
| `stress_chord_bound_of` (E7) | `stress_chord_first` with `C ≥ 1`, E6 | 15 |

## 7. Part F: D5

Scheme: `Φ_b = Φ1 + Φ2`; show (F12) `Φ_b' = corrDeriv` a.e.; (F7) pointwise `pressure_ij ≤ pairDeriv_ij - transition_ij + α pressure_ij + C_α remA + C(remB+remC+remD)`;
integrate (F20), bound boundary and remainders (F14-F17), conclude (F21). Exact error decomposition F4:
`pairDeriv = transition + pressure + E1 + E2 + E3 + E4` where
`E1 = ψ F_H ∫⟨D²A[n,W^⊥], G_u⟩`, `E2 = ψ S_H ∫ Dχ_u[n]⟨h_u, Q_u p⟩`, `E3 = (1-ψ) F_H (⟨DA_i[n],G_i⟩-⟨DA_j[n],G_j⟩)`, `E4 = c·ci'`.

| lemma | what | size |
|---|---|---|
| `locA_facts` (F1) | `A_b = χ(v-b)•(1,P(v-b))`: formulas for `DA, D²A` by the product rule (the second factor is affine in `v`), uniform bounds from B3, B6 | 140 RISK (split: formulas 70; bounds 70) |
| `hessian_symm` (F2) | `C²`: `ContDiffAt.isSymmSndFDerivAt` or `second_derivative_symmetric`; `gradient` via `InnerProductSpace.toDual` | 30 |
| `force_interpolation` (F3) | FTC in `u` for `u ↦ ⟨DA(V_u)[n], G(Z_u)⟩` (`C¹` on `[0,1]`; derivative `D²A(V_u)[n,W]·G_u + DA(V_u)[n]·Q_u (Z_i-Z_j)`), `Z_i - Z_j = r (0,Pn)` (`frameP`), `r > 0` | 100 |
| `pair_decomp` (F4) | exact algebra with F1-F3 and `correction_primitive_facts` (`c' = -F_H + (1+1/(2-σ)) ℓ θ'`): radial cancellation, bilinearity `W = ⟨n,W⟩n + W^⊥`, `DA[n] = Dχ[n]h + χ p`, `scaledStress = r·scaledForce`, `ψ + (1-ψ) = 1` | 150 RISK (split: F4a radial cancellation `c' ⟨n,W⟩ ci + ψ F_H ⟨n,W⟩∫ciInner = transition`; F4b pressure rewrite `ψ F_H r ∫⟨DA[n],Q p⟩ = pressure + E2`; F4c assemble) |
| `E1_E3_bound` (F5) | `‖∇φ‖ ≤ 1`, F1, `ψ ≤ 1_{‖W‖≤11}`, `(1-ψ) ≤ 1_{‖W‖≥10}`, `F ≤ F‖W‖/10` there | 90 |
| `E2_E4_bound` (F6) | as in the docstring; the `α`-split `2xy ≤ εx² + y²/ε` with `ε` of order `α/(C)`; the `ψ'`, `D³A`, `n'` terms to `remB`, `remC` | 150 RISK (split: F6a `|E2|`, F6b `|E4|`'s Q-term, F6c `|E4|`'s other terms) |
| `pair_pressure_le` (F7) | F4 + F5 + F6, `pressure ≥ 0`, collect | 40 |
| `phi1_velocity_split` (F8) | unfold `scaledAccel`, `dimAccel`; `relN a t j i = -relN a t i j`; `sum_pairs_reindex` | 80 |
| `phi1_ac_deriv` (F9) | A3 for `V ↦ ⟨A(V), G⟩` along `(V_i, Z_i)`; derivative `⟨DA[V'],G⟩ + ⟨A, Q h⟩`, `⟨A(V_i),Q h_i⟩ = kin_i` | 100 |
| `ci_ac_deriv` (F10) | parametric integral: `ContDiff.parametric_intervalIntegral` for `(u, state) ↦ ciInner` (state `(V_i,V_j,n,Z_i,Z_j)`, `n` away from 0 not needed since `n` is itself a state variable); chain rule along the AC path; `ψ` factor; derivative under the integral by `hasFDerivAt_integral_of_dominated_of_fderiv_le` or `ContDiff.parametric_intervalIntegral`'s fderiv formula | 150 RISK (split: F10a `C¹`-ness and fderiv of the parametric integral; F10b chain rule along the path) |
| `phi2_ac_deriv` (F11) | product of `c∘r` (A3 with `ContDiffOn 1 correctionC (Ioi 0)`, `r' = ⟨n,W⟩`) and `ci` (F10) | 80 |
| `corrPhi_ac_deriv` (F12) | `.add`, `HasDerivAt.add`, F8 | 40 |
| `theta_frame_sum` (F13) | B4 plus exchange of `∑_b` and `∫_u` | 60 |
| `phi_boundary` (F14) | `|Φ1| ≤ ∑_i wt_i`, `|Φ2| ≤ ∑_{i<j} 12 S_H ψ C Θ_ij`, `S_H ≤ 2ℓμ ≤ 2λ`, F13, `n ≤ k`, `pairs ≤ k²` | 100 |
| `remB_budget` (F15) | F13, `ℓμ ≤ λμ`, `stress_chord_first`, `1/H ≤ 1`, integrability | 100 |
| `remCD_budget` (F16) | scale change as in E2, `integral_scale_div`, split `‖w‖ ≤ 1`, F13 | 150 RISK (split remC / remD) |
| `remE_budget` (F17) | `∫ ‖f(τ/H)‖ dτ / H² = E(s)/H ≤ E(T) ≤ B k` (`ext_sum`) | 70 |
| `transition_eq` (F18) | continuity on the compact interval; `integral_const_mul` | 70 |
| `action_eq_and_pressure_le` (F19) | `action_facts`, `ofReal_integral_eq_lintegral_ofReal`, `pressure_nonneg`, `kinetic_nonneg` | 70 |
| `family_integral_le` (F20) | `∑_b` of FTC (A4) for `Φ_b` (F12), pointwise F7 summed over pairs, `-trans ≤ |trans|`, F19, integrability from F15-F18 | 130 |
| `pair_correction_bound_of` (F21) | F14-F17, `λ k E ≤ λ B k²`, `ℓ ≤ λ`, choose `C` from `(σ, B, α)` and `C_α` | 60 |

## 8. Order and parallelisation for the writers

1. A1-A6 (Haiku 1), B1-B9 (Haiku 2), C1-C6 (Haiku 3) are independent of each other. D, E, F depend on A-C but not on each other,
   except E1 -> D3, F7 -> F4-F6, F20 -> F12.
2. Suggested first target: E7 (D4) using A-D; then F21 (D5), reusing `locA_facts`, `frame_sum`, `chord_budget` tools.
3. Where a writer gets stuck: the pointwise, algebraic lemmas (D3, F4, F6) are best proved with `nlinarith`-free explicit inequalities
   (state each bound as a `have` with its constant).

## 9. Checks to run before coding each lemma

* `#check` every name in section 1; in particular `Real.smoothTransition` vs `smoothSwitch`, `ContDiff.parametric_intervalIntegral` signature, `InnerProductSpace.toDual` for `gradient`.
* The `Space (d+1)` inner product order in `quad φ z h = ⟪Q h, h⟫` (kept as in `Setting.lean`).
* Interiors: `HasDerivAt` of `x(τ/H)` at `τ ∈ Ioo 0 (Hs)` needs `τ/H ∈ Ioo 0 s ⊆ Ioo 0 T`; the boundary `τ = 0, Hs` is never differentiated (A-lemmas use `Ioo`).


## Correction 2026-12-24 (orchestrator)

`mu_path` (C5) and `weight_path` (C6) had the constant after the data (`∀ p a ..., ∃ C`), which is useless for `pair_chord_ibp`, whose constant is absolute. Now `∃ C, ∀ ...`; in `weight_path` `u ∈ [0,1]` is assumed (the bound of `|D'|` by an absolute constant needs it). All other constants were checked: they precede the data, or depend on `α`, `σ`, `B` only.

## Correction (2026-12-24): brackets in `pair_chord_ibp`

`∫ x, f x + g` is parsed as `∫ (f + g)`. In (E1) the end terms and the last two integrals were therefore inside the first integral. Every integral is now in brackets. (Found by haikuC28 in the same form in Part C; all statements of Parts A-D and of the blueprints were scanned: no other case.)
