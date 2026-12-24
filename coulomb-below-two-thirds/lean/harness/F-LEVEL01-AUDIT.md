# F-LEVEL01-AUDIT (auditor 2, 2026-12-24)
Scope: 12 `sorry` statements of Level0.lean + 22 of Level1.lean (34 checked).  Both files compile with 0 errors after the repairs
(Level1: 20 `sorry` left, 2 more proved by the auditor: `clipping_bias`, `schur_test`).  Scratch files: /tmp/claude-0/s/147997387005/scratchpad/aud3/
(`c1.lean` refutes `mean_bias_bound`, `c2.lean` refutes `moment_kernel_exists`, `p1.lean` the two proofs).
**False: 3** (all Level 1, repaired in place): `mean_bias_bound` (ℓ<0), `moment_kernel_exists` (profile bound), `kernel_shift_derivatives` (Δ unbounded).
Doubtful (true on paper, route/constant in the docstring wrong or size underestimated): `rlog_transport_lower` (constant 2 vs D's 4), `first_order_cancellation`, `boundary_volume_bound`, `kernel_shift_derivatives` (size).

## Level 0
| name | verdict | edge cases tried | paper proof (short) / constants | Lean size | risk |
|---|---|---|---|---|---|
| disjoint_witness_tail | true | b=0, m=0, support=∅, α with N=0, W depends on support only | union over s, indep. on disjoint blocks, e_b(p) ≤ m^b/b! | 150 | med (restriction of a product event to a sub-block) |
| near_identity_pushforward | true | k=0, Ω=∅, M=∞/∫g=0 (needs det≠0), δ=0, π non-measurable (lintegral_mono) | Φ-id δ-Lipschitz ⇒ injective; image of unit sup-ball under A=DΦ contains ball radius 1-δ ⇒ |det A|≥(1-δ)^k via `Measure.addHaar_image_linearMap` (NO eigenvalues needed); change of variables | 120 | med |
| faa_di_bruno_scaling | true | j=1, A=0, Cs negative (vacuous), E trivial, r=0 hyp unused for j≥1 | Faà di Bruno: block of size 1 costs 3/2, size a≥2 costs A R^{1-a}; (R+‖z‖)^{-2-r}≤c^{-2-r}(R+d)^{-2-r}; R^{r-1}(R+d)^{-(2+r)}≤(R+d)^{-3} | 250 (try rescaling to R=1 + `norm_iteratedFDeriv_comp_le`) | high |
| moment_cancellation | true | m=0, η<0 with Cπ=0 (then RHS=0 and LHS=0), π₂ non-measurable (integral junk 0 ≤ RHS≥0) | Taylor polynomial order m-1 killed by moments, Lagrange remainder ≤ Cπ R^{-3-m}ρ^m/m!, ∫‖D‖≤CDρ | 150 | med-high (multivariable Taylor within closed ball) |
| generalized_vandermonde_pos | true | n=0 (det=1), n=1, s_j>0 not needed | induction; f(t)=det with last column t has ≤n-1 positive zeros (Rolle on f/t^{s_0}), leading coefficient>0 by induction | 200 | high |
| moment_matrix_det_pos | true | n=0, touching intervals b_l=a_{l+1} (open intervals still disjoint), ψ zero outside support (rpow of u≤0 irrelevant) | det M=∫det[u_l^{s_j}]∏ψ_l(u_l) (Matrix.det_apply + `integral_fintype_prod_eq_prod`), integrand ≥0 and >0 on a nonempty open box | 120 | med |
| row_sum_tail | true | t=0 (⇒m=0, 1≤1), m=0<t, n=0, m<0 impossible | Chernoff, e^λ=t/m, (e^λ-1)m'≤(e^λ-1)m, `iIndepFun.mgf_sum` | 80 | low-med |
| colour_decoupling | true | ι=∅, τ=∅, Φ negative somewhere | Jensen on conditional law of A, Φ(2^{-t}y)≤2^{-t}Φ(y) | 60 | low |
| induced_matching_colouring | true | D=0, diagonal Sym2 | conflict degree ≤ 2D(D+1) (crude count suffices: edges incident to N[i]∪N[j]), greedy | 100 | low-med |
| median_separation | true | n=0, ties, D irrelevant | median x: #{t≤x}≥n/2, #{t≥x}≥n/2 minus window | 60 | low |
| ref_position_difference | true | all orders of s,s',t | G(u)=x u+(t-u)v u has G'=(t-u)F; additivity of interval integrals (all integrands continuous) | 40 | low |
| rlog_transport_lower | true, doubtful route | x=0, d=0, ε,U>0 | main term ≥(1/5)/(ε+‖x‖) by `rlog_hessian_ne` (x≠0) and monotone s²/(U²+s²); error needs ‖Dr‖ ≤ rlogCoef (exact norm), NOT D's `2 rlogCoef` (gives constant 4 instead of 2) | 60+30 | med |
Proved earlier by team (spot-checked, true): bisection_levels, moderate_charge_sum, boundary_probability_le, case_inequality_gg, sampling_miss_prob, velocityJ_norm_le, mixed_summand_nonpos.

## Level 1
| name | verdict | edges / counterexample attempts | paper proof / constants | Lean size | risk |
|---|---|---|---|---|---|
| shell_translation_majorant | true | d=0, d≥z, z=ε, C₀=0, D(0)=0 | 3 cases, G explicit; ∫ ≤ C C₀ min(z,d) (σ<3) | 250 | high (polar integrals) |
| product_estimate | true | n=0, M₀=∞ with ∫G=0 or ∫w=0, π non-measurable (replace by M₀^n 1_Ω for Tonelli) | 2^n(σ)·(1-δ)^{-3n}≤8^n ⇒ 16 per pair; T3 on Fin n→Fin 3→ℝ (reindex to Fin (3n)); NOTE `lintegral_fintype_prod_eq_prod` does not exist in Mathlib: use `measurePreserving_piFinSuccAbove` induction or `lintegral_prod_eq_prod_lintegral_of_indepFun` | 200 | med-high |
| moment_kernel_exists | **corrected** (false) | see below | c=M⁻¹β, |β_j|/ρ^{j+1}≤∫u^j(C₁+‖χ₀‖); D bound r≥ρ/2≥ε ⇒ r⁻²≤4(ε+r)⁻² | 250 | med-high |
| kernel_shift_derivatives | **corrected** (false) | see below | K(y+U)-K(y)=∫DK(y+θU)[U]; R≤1, Δ≤1 | 300 | high |
| first_order_cancellation | true, size doubtful | D differentiable at 0? (junk 0 at a null set); T unbounded outside ball (integrand 0 there) | ∫∂_mD_n=0, ∫Y_l∂_mD_n=-δ_lm∫D_n=0 (odd), remainder 3·½K₂ρ²‖DD‖ ≤2K₂ρ²‖DD‖; use `intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le` per line (exceptional point 0 handled by continuity) or `integral_divergence_of_hasFDerivAt_off_countable` on a box | 250 | high |
| mean_bias_bound | **corrected** (false) | ℓ<0 | see below | 80 | low |
| clipping_bias | true, **proved** (auditor) | s>0, non-integrable ⇒ hyp | (t-s)₊≤t²/s | proved 12 lines | none |
| near_cover_probability | true | n>N (prob 0), σ2=0, mInf<0 vacuous | bad_cover ⇒ separated n-tuple in Bad; ‖S_r‖>thr ⇒ ‖T_r‖>thr-ts (mutual terms vanish by separation, centring ≤(n-1)mInf≤ts) ⇒ coord |T_{r,e}|>(thr-ts)/√3≥√3·A; Y=Σσ_r e_r(a_r-m_r): |Y|≤2ts+n mInf≤3ts, E‖Y‖²≤nσ2/N; D `fibre_signed_vector` (b=3ts,V=nσ2/N,t=nλ): 6e^{-nλ}; union N^n·6^n.  Constant 6(6N)^n e^{-nλ} is exactly what the proof gives | 250 | med-high |
| far_cover_probability | true | Γ=∅, n>|Γ| | same, |Y|≤b₀+n mInf≤2b₀, thr≥3A ⇒ thr/√3≥√3 A, (2/3)(2b₀)≤2b₀ | 200 | med |
| random_subset_hits | true | R=∅, T=∅ (hfail forces R=∅ or contradiction), π=1, A r=∅ (c₂≤0 ⇒ e^{-c₂L2}≥1), lam>0 needed | Bernoulli product; miss ≤ e^{-c₂L2} (sampling_miss_prob); Markov P(|Sel|>4π|T|)≤1/4; row_sum_tail t=2e·lam: (1/2)^t | 150 | med |
| two_visit_mean_bound | true | A=∅, non-measurable V (outer measure ok), D2>0 | windows l_k=(D2/2)2^k: Σ ν₁ l_k·K y⁶ l_k^{-3}=ν₁Ky⁶(4/D2²)(4/3) = 16/(3D2²) | 100 | low-med |
| convexity_defect_hessian | true | θ=0,1, Zi=Zj | ‖∇φ‖≤1; z≥0 convex; z≤2θ(1-θ)r Lipschitz; |z'|≤2max; z'' formula, error ≤2((1-θ)‖Zj''‖+θ‖Zi''‖) | 150 | med (chain rule twice) |
| shell_sum_geometric | true | K=∅, any a>0; true sup of the sum over ℤ is 5.83 ≤ 7 | split at crossing, Σ 2^{-j/2}=1/(1-2^{-1/2})<3.42 per side | 60 | low |
| tree_mean_bound | true | m=0, ϑ=∞ | induction, remove last vertex (leaf), `measurePreserving_piFinSuccAbove` | 100 | med |
| boundary_volume_bound | true, size doubtful | v=0, z=0, W=0 (w=0 forced, null), z≥v | per w: tube πz²(v+z)+4πz³/3 ≤C v z² (z≤v), ball for z≥v; shell volume 28πW³/3 | 250 (tube in EuclideanSpace) | high |
| schur_test | true, **proved** (auditor) | r<0 only when ι or κ empty | Cauchy-Schwarz with √A | proved 45 lines | none |
| tree_row_probability | true | m=0, N<m+1, ϑ_u≥0 follows from mean≥0 | D `disjoint_tuple_test` d=m+1, T_a=∏θ, ∫T_a≤∏ϑ for injective a (marginal of Measure.pi along injective a is Measure.pi), #inj ≤N^{m+1}; or `grid_tuple_count` with Γ=PUnit | 150 | med |
| shell_derivative_majorant | true | fderiv junk at 0 (G(0) free, single point), D differentiable at 0 with huge derivative (D=Lx cutoff: consistent), l≥z | as 1.1a one order higher; ∫ ≤ 2C₀ both regions (σ+1<3, l<z) | 300 | high |
| marker_properties | true | T<a (empty iSup=0), Cω≥1/4 forced, E=0 (δ≥0 added by chief), sup of Lipschitz family measurable | jitter 0.1: ‖x+Rξ‖≤3.1R ⇒ω=1; ≥3.8R ⇒ω=0; |sup f-sup g|≤sup|f-g| | 100 | med |
| scalar_bernstein_independent | true | n=0, t=0, V≥0 forced, Y integrable forced by hcap | Bernstein sub-gamma, two-sided; D `fibre_signed_vector` (3 coordinates; use Y e₀; its constant is √3·(√(2nVt)+2bt/3) with prob 6e^{-t}, NOT the 2e^{-t} claimed: a direct scalar Bernstein (mgf) is needed, or weaken to `6e^{-t}` with threshold ×√3) | 120 | med-high |
| catalogue_family_tail | true (needs Level 0 T2) | Fam=∅, m<0 only if Fam=∅ | T2 per c, m_c≤m, `factorial_tail_arith`, union | 30 given T2 | low |
| line_occupation_integral | true | lo>hi, w≠0, unbounded I | ‖a+sw‖≥‖w‖|s-s*|; ∫_ℝ(1+‖w‖|s|/ε)^{-2}=2ε/‖w‖ exactly | 80 | low-med |

### The three false statements
1. `mean_bias_bound`: no `0 ≤ ℓ`. `ℓ=-1` gives `toNNReal ℓ=0`; Kε=Δ=ρ=0, q=0, CΔ=1, ε=1, CK=0: `0 ≤ -1`.  Lean: `c1.lean`.  Repair: `(hℓ : 0 ≤ ℓ)`.  With ℓ≥0 the proof needs Δ∈L¹: if ρ≢0, ρ(x₀)≠0 gives Δ integrable near 0 from `hΔint'`; if ρ≡0 both sides 0.
2. `moment_kernel_exists`: hypothesis `|k r| ≤ C₁ r⁻²` allows `k r = r⁻² max 1 (2-r)` (ε=1, ρ=2), D=k on r<1 (χ₀, ψ_l vanish there since a_l ≥ 1/2), `‖D x‖ ≥ r⁻²` unbounded against `C(1+r)⁻²`.  Lean: `c2.lean` (for every admissible χ₀, ψ, a, b; such data exist: smoothTransition bumps).  Repair: `|k r| ≤ C₁ (ε+r)⁻²` (the instance K_ε and ISOLATED-PROOFS (a) "F(r) ≤ Cq/(ε+r)²" satisfy it; no other file uses the lemma).
3. `kernel_shift_derivatives`: m=2 term `D²K(y+U)[DU,DU]` is O(Δ²).  R=1, xh=0, y=id, U=Δ(sin x_i), K=(1+|z|²)⁻¹e₀ (satisfies the decay bounds with R≤1), c=1, A=0: `‖D²F(0)‖ ≥ (2Δ+Δ²)|D²K(0)[e,e]|` vs `CΔ`.  Not proved in Lean (needs the derivative bounds of K).  Repair: `Δ ≤ 1`.  Paper (L8905, sg:sum): "Use Δ₀≪ρ", |Q|+τ|Q̇|≲Δ₀: stronger than Δ≤1 provided the length unit has ρ≤1; to be confirmed at Level 2.

## Packages for writers (independent, 300-400 lines each)
Lemma names verified by `#check` unless marked.
- **P1 (Level 0, probability)**: `disjoint_witness_tail` (150), `row_sum_tail` (80), `colour_decoupling` (60), then `catalogue_family_tail` (30, uses T2).  ≈320.  Use `MeasureTheory.Measure.pi_pi`, `iIndepFun.mgf_sum`, `ConvexOn.map_sum_le`, `Real.add_one_le_exp`, `Real.pow_div_factorial_le_exp`, `measure_iUnion_fintype_le`, Level1 `factorial_tail_arith`.
- **P2 (Level 0, finite)**: `induced_matching_colouring` (100), `median_separation` (60), `ref_position_difference` (40), `shell_sum_geometric` (60), `tree_mean_bound` (100).  ≈360.  `Finset.exists_max_image`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `intervalIntegral.integral_add_adjacent_intervals`, `measurePreserving_piFinSuccAbove`.
- **P3 (Level 0, determinants)**: `generalized_vandermonde_pos` (200), `moment_matrix_det_pos` (120).  ≈320.  `Matrix.det_apply`, `Matrix.det_vandermonde`, `MeasureTheory.integral_fintype_prod_eq_prod`, Rolle (`exists_deriv_eq_zero`).
- **P4 (Level 0, analysis)**: `near_identity_pushforward` (120), `moment_cancellation` (150), `rlog_transport_lower` (90 incl. ‖Dr‖≤rlogCoef).  ≈360.  `Measure.addHaar_image_linearMap`, `lintegral_image_eq_lintegral_abs_det_fderiv_mul`, `Convex.norm_image_sub_le_of_norm_fderivWithin_le`, `taylor_mean_remainder_lagrange`, D `rlog_hessian_ne`, `fderiv_rlog_apply_ne`, `rlogCoef_mul_add_le`, `speed_ratio_lower`.
- **P5 (Level 0 T4 + Level 1 1.2a)**: `faa_di_bruno_scaling` (250), then `kernel_shift_derivatives` (300) separately: do T4 as its own package ≈250-300.  `norm_iteratedFDeriv_comp_le` (checked), `iteratedFDerivWithin`.
- **P6 (1.1)**: `shell_translation_majorant` (250) + `moment_kernel_exists` (250, needs P3).  If too long, split.  `MeasureTheory.integral_fun_norm_addHaar` (checked), `Convex.norm_image_sub_le_of_norm_fderivWithin_le`.
- **P7 (1.1b + 1.9a)**: `product_estimate` (200, needs P4 T3 stated), `shell_derivative_majorant` (300) → ≈500: split P7a product_estimate+`tree_row_probability` (150) ≈350; P7b shell_derivative_majorant alone (as P6 helper lemmas shared with `shell_translation_majorant`: write both in one file ≈550, better one writer).
- **P8 (covers + Bernstein)**: `near_cover_probability` (250), `far_cover_probability` (200 but shares the core lemma "separated tuple ⇒ Bernstein event"), `scalar_bernstein_independent` (120).  ≈400 if shared core.  D `bad_cover`, `fibre_signed_vector`, `SepTuple`, `measure_iUnion_fintype_le`.
- **P9 (1.4 + 1.5 + 1.15)**: `random_subset_hits` (150, uses P1 `row_sum_tail` stated), `two_visit_mean_bound` (100), `convexity_defect_hessian` (150), `line_occupation_integral` (80).  ≈480: split P9a = random_subset_hits + two_visit (250), P9b = convexity_defect + line_occupation (230).
- **P10 (1.2b + 1.6c + 1.10)**: `first_order_cancellation` (250), `marker_properties` (100) ≈350; `boundary_volume_bound` (250) separately (hard).
Statements ready (no further change): all `true` rows above; `rlog_transport_lower` ready with the note on ‖Dr‖.
