# A.I5.1 — uniform a priori bound for classical VP solutions (lean-expert DECOMPOSE, route choice)

File: `CoulombCutoff/Infra/VP/AprioriBound.lean` (compiles; frozen theorems proved from 30 sorry'd pieces).

## Route and why
Pfaffelmoser–Schaeffer in Rein's form, adapted (Horst) to non-compact data: the velocity *support*
bound P(t) is replaced by the velocity *displacement* of characteristics, `DispLe φ t P`.
- Energy is unavoidable: the naive bound Q' ≤ ‖E‖∞ ≲ ‖ρ‖∞^{2/3} ≲ (1+Q)² blows up; every 3D global
  proof uses the kinetic-energy bound. Lions–Perthame additionally needs HLS / weak Young (absent
  from Mathlib), moment propagation for k > 3 via Duhamel, and a further argument for ρ ∈ L^∞.
  Batt–Rein is for the torus. Hence Pfaffelmoser is the cheapest rigorous route.
- Cheapening: use only ‖E‖∞ ≤ 4πr‖ρ‖∞ + r⁻²‖ρ‖₁ (A.I3.2) instead of the L^{5/3} interpolation.
  Rates become P^{4/5} log P (instead of P^{16/33}), still sublinear. Hölder/Young enters once,
  in the attractive potential-energy bound.
- Data class: `grad_log_le` gives f(z) ≤ e^B f(z') on unit balls, so the exponential moment
  gives the pointwise tail f_in(x,v) ≤ A e^{-c|v|}, A = e^{B+c}M/vol(B₁^Phase). Hence
  f_s(x,v) ≤ A e^{-c(|v|-P)_+} and ρ_s ≲ P³, ‖E_s‖ ≲ P² (polynomial in P, as for compact support).
  `hess_log_le`, C² are not used.

## Statement check
No STATEMENT_ISSUE, no MISSING_HYPOTHESIS: `IsShortDatum` supplies F = ‖f_in‖∞ ≤ A, mass 1, the tail,
KE₀ ≤ 2M/c², and U₀ (from ρ₀ bounded). Uniformity in the datum is genuinely needed (rev4 L160:
"constants depend only on T and the bounds in eq:data"; `ShortMainStatement` has ∃C before ∀fin).
Gap in the infrastructure (not in statements): Liouville (`measurePreserving_characteristic*`)
needs a *uniform* Lipschitz bound on E_t, unavailable a priori (only ∇E continuous). Piece 28 proves
Liouville for bounded, locally Lipschitz fields by truncation. The `hT` of
`vp_density_apriori_bound` is unused (harmless).

## Lagrangian frame (`IsVPFlowOn ω f fin T₀ G φ`)
G(s,x) = E(clamp_{[0,T₀]} s, x) (`frozenField`): continuous, bounded, locally Lipschitz uniformly
in s. φ: its global flow (group law, continuity, measure preserving); f_t = f_in∘φ_{0,t} on [0,T₀].
`exists_vpFlowOn` builds it from `IsClassicalVPSolutionOn ω J f` (pieces 28–30). Global solutions:
`isClassicalVPSolution_iff_on_univ`; t < 0: `timeReverse`, `IsShortDatum.reflect`,
`selfField_timeReverse` (proved).

## Steps (constants depend on ω, T, c, M, B only)
0. Data: A as above (MVI `Convex.norm_image_sub_le_of_norm_fderiv_le` on `ball z 1` of Phase,
   sup norm); KE₀ ≤ 2M/c² (`Real.quadratic_le_exp_of_nonneg`).
1. Frame: ∫ g f_t = ∫ (g∘φ_{t,0}) f_in (`MeasurePreserving.lintegral_comp_emb`); ∫ρ_t = 1. If
   DispLe φ t P (P ≥ 1): f_s ≤ A e^{-c(|v|-P)_+} and ∫ A e^{-c(|w|-P)_+}dw ≤ C_c A P³
   (1_{|w|≤2P} + e^{-c|w|/2}). ρ_s ≤ C₀P³, ‖E_s‖ ≤ 4πP⁻¹C₀P³ + P² ≤ C₀P² (`norm_kernelConv_le`, r = 1/P).
2. Energy: ½KE(t) + ωU(t) = const, U = ½∫∫ρρ/|x−y| ≥ 0.
   Lagrangian: KE(t) = ∫|V(t;0,z)|² f_in; U_ε(t) = ½∫∫ f_in f_in (|X−X'|²+ε²)^{-1/2}.
   d/dt KE = 2∫⟨V,G(t,X)⟩f_in, and d/dt U_ε = −∫ f_in⟨V, M_ε(t,X)⟩ (antisymmetrise z↔z').
   Both by `hasDerivAt_integral_of_dominated_loc_of_deriv_le`; |∇(|x|²+ε²)^{-1/2}| ≤ ε⁻²; |V| ≤ |v|+C|t|.
   FTC on [0,t], then ε→0: ωM_ε → E by DCT (domination ρ(y)|x−y|^{-2}), U_ε ↑ U by MCT.
   ω = 1: KE(t) ≤ KE₀ + 2U₀. ω = −1: KE(t) ≤ KE₀ + 2U(t), and U ≤ C(F)√(1+KE) from
   ρ ≤ (vol B₁+1)F^{2/5}k^{3/5} (split |v| at (k/F)^{1/5}), U ≤ ½ sup_x ∫ρ/|x−y|, split at R,
   Young k^{3/5}a ≤ (3/5)μk + (2/5)μ^{-3/2}a^{5/2}, ∫_{B_R}|y|^{-5/2} = 8πR^{1/2}, μ = R = (1+KE)^{-1/2}.
   So KE ≤ K uniformly.
3. Pfaffelmoser: fix s₁ ∈ [Δ,t], (X,V)(s) = φ s s₁ z₁. |V(s₁)−V(s₁−Δ)| ≤ ∫|E(s,X(s))|ds and
   |E_s(X)| ≤ Σᵢ∫_{pfSetᵢ} f_s|X−y|^{-2}, with sets (u = w − V(s)):
   S₁ = {|w|<p ∨ |u|<p}; S₂ = {|w|,|u| ≥ p, |y−X| ≤ r/(|w|²|u|)}; S₃ = {|w|,|u| ≥ p, |y−X| > r/(|w|²|u|)}.
   - S₁: g₁(y) ≤ (8π/3)Fp³, ∫g₁ ≤ 1, split at 1/p: ≤ (1 + 32π²F/3)p² per unit time.
   - S₂: ∫_{|y−X|≤R}|y−X|^{-2} = 4πR, so ≤ 4πAr ∫τ_P(w)|w|^{-2}|u|^{-1}dw ≤ 4πAr(8π log(2P/p) + 16π/c³ + 9π/2):
     region |u| ≥ |w|/2 gives 2∫_{|w|≥p}τ|w|^{-3}; region |u| < |w|/2 gives |w| ≥ 2|V|/3 and (9/4)|V|^{-2}∫_{|u|<|V|}|u|^{-1} = 9π/2.
   - S₃ (time-integrated): substitute ζ = φ(s,s₁,z) (Liouville, f_s∘φ_{s,s₁} = f_{s₁}), swap ds dz.
     If Δ·sup|E| ≤ p/8, then for fixed z: |u(s)−u(s₁)| ≤ p/4 ≤ |u(s₁)|/3, |W(s)| ≤ (8/7)|w|, and on S₃
     |Y−X| ≥ δ = r/((64/49)(4/3)|w|²|u(s₁)|). Time lemma: y' = u, |u−u₀| ≤ |u₀|/3 imply
     ∫1_{|y|≥δ}|y|^{-2} ≤ 6/(|u₀|δ) (h = ⟨y,u₀/|u₀|⟩, h' ≥ 2|u₀|/3, `intervalIntegral.integral_comp_mul_deriv`).
     So ≤ 12|w|²/r, and integrating against f_{s₁} gives ≤ 12 KE(s₁)/r ≤ 12K/r.
   Increment ≤ C₁p²Δ + C₂rΔ(1+log(2P/p)) + 12K/r, for Δ ≤ h := p/(8C₀P²).
4. Bootstrap: P := 1 + sup displacement on [0,T₀] (finite: |V−v| ≤ T₀ sup|G|). p = P^{2/5}, r = P^{4/5}.
   Partition [0,s] into ⌈s/h⌉ steps (`dispLe_of_increments`): P − 1 ≤ (T/h+1)Bd ≤ C P^{4/5}(1+log 2P)
   ≤ C' P^{9/10} (`Real.log_le_rpow_div`, ε = 1/10), hence P ≤ (1+C')^{10} =: P₀.
5. Conclusion: ρ_t ≤ C₀P₀³, ‖E_t‖ ≤ C₀P₀² (`vpFlowOn_apriori`, proved). The frozen theorems are proved.

## Pieces (sorry), difficulty, est. lines
Data: `IsShortDatum.exists_le_exp` M 80 · `IsShortDatum.kinetic_le` L 30.
Frame: `lintegral_comp` L 30 · `mass` M 60 · `exists_dispLe` L 30 · `le_exp_of_dispLe` L 25 ·
`integrable_kinetic` L 50 · `integral_le_of_le_exp_tail` M 80 · `density_field_le` M 60.
Energy: `hasDerivAt_kinetic` M 80 · `hasDerivAt_mollifiedEnergy` H 200 · `norm_mollifiedField_le` M 60 ·
`tendsto_mollifiedField` M 120 · `tendsto_mollifiedEnergy` M 150 · `energy_identity` H 150 ·
`coulombEnergy_le_sqrt` M 150 · `kinetic_le` M 60.
Pfaffelmoser: `setIntegral_pfSet₁_le` M 100 · `setIntegral_pfSet₂_le` H 220 ·
`intervalIntegral_inv_sq_le` M 120 · `integral_pfSet₃_le` H 250 · `norm_velocity_sub_le` L 30 ·
`norm_selfField_le_split` M 80 · `pfaffelmoser_increment` M 120.
Bootstrap: `dispLe_of_increments` M 100 · `le_of_le_one_add_mul_rpow` L 25 · `dispLe_bound` M 150.
Reduction: `exists_flow_of_bounded_lipschitzOnBall` H 300 (copy of Characteristics.lean with G, plus
truncation Liouville via `vlasovFlow_measurePreserving`) · `frozenField_props` L 50 · `comp_flow_eq` M 60.
Total: 30 pieces (7 L, 17 M, 6 H), about 3,000 lines (range 2,500–4,000).
External sorried dependencies: `norm_kernelConv_le` (A.I3.2), `isClassicalVPSolution_iff_on_univ`,
`IsClassicalVPSolutionOn.timeReverse`, `IsShortDatum.reflect` (A.I5.4).
Suggested order: reduction (28–30) and frame first (they also serve A.I5.2/A.I5.3), then the
bootstrap skeleton, the Pfaffelmoser lemmas, and energy last (the largest H block).

## Mathlib tools (confirmed names)
`Convex.norm_image_sub_le_of_norm_fderiv_le`, `Real.quadratic_le_exp_of_nonneg`, `Real.log_le_rpow_div`,
`Real.young_inequality_of_nonneg`, `hasDerivAt_integral_of_dominated_loc_of_deriv_le`,
`intervalIntegral.integral_comp_mul_deriv`, `constant_of_has_deriv_right_zero`,
`MeasurePreserving.integral_comp`, `LinearIsometryEquiv.measurePreserving`, `integral_fun_norm_addHaar`,
`integral_mul_le_Lp_mul_Lq_of_nonneg` (alternative to Young); project: `integral_rpow_norm_ball`,
`norm_coulombKernel_eq`, `norm_kernelConv_le`, `exists_truncated_solution`,
`vlasovFlow_measurePreserving`, `norm_le_vlasovRadius`.

## DEVIATIONS
- The paper cites Grass Thm 4.2.1; here we use our own route (displacement Pfaffelmoser with
  exponential tails, energy, a crude field bound). Same conclusion, constants in ω, T, c, M, B.
- Alternative, not recommended: letting the headline constants depend on the solution
  (∀ fin f, ∃ C) would take A.I5.1 off the critical path (qualitative `field_bounded` suffices),
  but it contradicts rev4 L160.
