# Plan 1: exactCoulomb_leading_limits and theorem_soft
Paths relative to lean/RieszChaos. TeX = Coulomb-subcritical-rev1.tex. Read-only audit; nothing was compiled.
Proposed statements are NOT type-checked; adjust binders/instances, keep the mathematics.

## 0. Main conclusions
* exactCoulomb_leading_limits (ProofsB/ExactCoulombLeadingLimits.lean:236 region, `sorry`) is reachable: about 12 jobs below.
  The only essentially new analysis is the two-time asymptotic (jobs L1-L3).
* theorem_soft (Soft/TheoremSoft.lean:99, `sorry`, sigma<1/3) is MUCH further: the operator chain (E3, E3Grad, E4*, ECM1*)
  is stated for `ExactCoulombBase` (sigma<1/6, ONE profile solving the exact Coulomb Vlasov equation, constants `exists C`
  depending on f). theorem_soft needs the family fd N with constants uniform in N. No statement in the tree can be
  instantiated uniformly. This is a refactor, not a set of small lemmas.

## (a) Status table
| item | file:line | status / use |
|---|---|---|
| exists_exactCoulombOperators | Soft/ExactCoulomb.lean:91 | proved |
| exactCoulomb_identity, first_integral, projection, softerror trunc/disc | Soft/ExactCoulomb.lean:105,119,130,147,166 | proved (not needed for leading limits) |
| exists/unique Gaussian model | Soft/GaussianApprox.lean:22,35 | proved |
| continuousOn_softBeta; landauCoefficient_pos | Soft/Coefficient.lean:195,183 | proved; continuity of I_s: ProofsB/SoftBetaContinuity.lean:550 |
| two-time UPPER bound (cross integral <= K/(d+|r-r'|)) | ProofsB/SoftCrossBound.lean:179 regRaw_cross_integral_bound | proved (read exact RHS) |
| short time-integrated HS bound | ProofsB/SoftShortInterval.lean:265,436,659 | proved |
| visit bounds one/two radii | ProofsB/SoftVisitBounds.lean:1522-1700 | proved |
| Taylor of characteristics | ProofsB/SoftVisitBounds.lean:293 | proved |
| row increment R(Q) <= C min(sqrt(D(1+l)), D/sqrt d) | ProofsB/E3/RowPkernel.lean:25, E3/RowProof.lean:43 | proved |
| gradient increment (softgrad) | ProofsB/E3Grad/E3GradClosing.lean:32 | proved (not needed here) |
| |P| <= C/d | ECM1Pbound.lean:487, record field Pkernel_bounded | proved |
| |T^d| <= C/d^2 ; rows of |T^d| in L1 uniformly in R | ECM1KernelBounds.lean:22 m4_Kx_bound; E3/RowMain.lean:122,288 | proved |
| ||T^d_t||op <= C uniform in N | ECM1GradAll.lean:~70, ECM1PValueBound.lean:246 | proved |
| Volterra equation for canonical P | E3/RowMain.lean:147 m6CanonP_volterra_decomp; ECKernelRep.lean:112 (Pkernel = canonP a.e.) | proved |
| S4 algebra: IsSchatten4, comp of two S4 is HS with product bound | Infra/Schatten.lean:300; ProofsB/SchattenReduction.lean:521 | proved |
| S4 of exact T_s and A+J = O(t^2) (EXACT kernel only) | Estimates/Schatten.lean:36; ProofsB/Schatten4Bridge.lean:316, Schatten4Majorant.lean:946 | proved; template for d-kernel |
| |m A - m B| <= (2c)^-1(||A||+||B||)||A-B|| | ProofsB/I1TraceLog/TraceLogPerturb.lean:281 | proved |
| fourth moment of pairKernelAverage (bounded centred H) | ProofsB/M2FourthPair/FourthMain.lean:25 | proved; factor N^{-1/2} L^2 HS^2 (enough only for sigma<1/6) |
| path convergence criterion (modulus + fdd) | ProofsB/VarSup/ProcessRemove.lean:40; ProcessData.lean:22,31 | proved, generic |
| modulus from 2nd moment |t-s|^2 | ProofsB/VarSup/ProcessModulus.lean:16 | proved; need 4th-moment analogue |
| CLT for degenerate pair statistics with N-dependent kernel | -- | MISSING (GaussianCLT* is for finite test families only) |
| two-time asymptotic eq:softcross | -- | MISSING |
| HS asymptotic eq:softHS, mean eq:softmean | -- | MISSING |

## (b) Jobs for exactCoulomb_leading_limits
Notation: mu = vlasovMeasure f 0, d>0, l=log(1/d),
B_r(z,z') := ProofsB.E3.bSourceKernel chi d f Phi r z z' (E3/RowBound.lean:24), J_t := integral_0^t T_r + T_r^* dr,
I_r := landauCoefficient f r. Choose T := min T0 (1/(1+B.field_lipschitz)) (allowed: depends only on B; check in job L0).

### L0 (easy-medium). Taylor constant and T.
exists L <= B.field_lipschitz-explicit such that the hypothesis hTaylor of regRaw_cross_integral_bound holds, and
L*T^2 <= 1 for the T above (change the formula of T to any explicit function of B.field_lipschitz that works).
theorem soft_taylor_of_bounds (h : SoftSetup σ T0 χ B f fd) (hΦ : IsSoftVlasovFrameOn T0 f Φ) :
  ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0, (1+B.field_lipschitz) * |r'-r|^2 ≤ 1 →
   ∀ x v₁ v₂ : Pos, ‖position (Φ r' r (x,v₁)) - position (Φ r' r (x,v₂)) - (r'-r) • (v₁-v₂)‖
     ≤ ((1+B.field_lipschitz)/2) * |r'-r|^3 * ‖v₁-v₂‖
(The constant may need to be bigger, e.g. C0*(1+Lip)^2; anything explicit in B is fine.)

### L1 (easy-medium, self-contained). Gaussian identity for the tensor integral.
theorem softTensorIntegral (q a b : Pos) (hq : q ≠ 0) :
  Integrable (fun y : Pos => ⟪a, rieszKernel 2 y⟫_ℝ * ⟪b, rieszKernel 2 (y+q)⟫_ℝ) ∧
  ∫ y : Pos, ⟪a, rieszKernel 2 y⟫_ℝ * ⟪b, rieszKernel 2 (y+q)⟫_ℝ = 2*Real.pi/‖q‖ * ⟪softPerpProjection q a, b⟫_ℝ
Proof (no Fourier). rieszKernel 2 y = y/|y|^3 = (2/sqrt pi) integral_0^inf s^{1/2} y exp(-s|y|^2) ds.
Absolute integrability for q≠0: |K(y)||K(y+q)| = |y|^-2|y+q|^-2, integrable in R^3 (locally |.|^-2, infinity |y|^-4).
Put m=s+t, r=st/m. s|y|^2+t|y+q|^2 = m|y+(t/m)q|^2 + r|q|^2. With z=y+(t/m)q: y=z-(t/m)q, y+q=z+(s/m)q, so
int y_i(y+q)_j e^{..} dy = (pi/m)^{3/2} e^{-r|q|^2} [delta_ij/(2m) - (st/m^2) q_i q_j].
Change variables s=r/(1-lam), t=r/lam, (r>0, lam in (0,1)): ds dt = r/(lam^2(1-lam)^2) dr dlam, m=r/(lam(1-lam)), st/m^2=lam(1-lam).
Then (4/pi)(st)^{1/2} (pi/m)^{3/2} [..] ds dt = 4 sqrt(pi) r^{1/2} e^{-r|q|^2} (delta_ij/(2r) - q_i q_j) dr dlam.
int r^{-1/2}e^{-r q^2} = sqrt(pi)/|q|; int r^{1/2} e^{-r q^2} = sqrt(pi)/(2|q|^3). Result 4 sqrt(pi)[delta sqrt(pi)/(2|q|) - q_iq_j sqrt(pi)/(2|q|^3)]
= (2 pi/|q|)(delta_ij - q_i q_j/|q|^2). Checked: trace = 4 pi/|q| = int grad(1/|y|).grad(1/|y+q|).
(Verify rieszKernel 2 really is y/‖y‖^3 before starting.)

### L2 (hard). eq:softcross, attraction part.
theorem soft_cross_asymptotic (hb : ExactCoulombBase σ T0 χ f) (hΦ : IsSoftVlasovFrameOn T0 f Φ) :
 ∃ C η : ℝ, 0 ≤ C ∧ 0 < η ∧ ∀ d, 0 < d → d < 1 → ∀ r h : ℝ, 0 ≤ r → d ≤ h → r + h ≤ T0 →
  |h * (∫ p : Phase × Phase, B_r p.1 p.2 * B_{r+h} p.1 p.2 ∂(mu.prod mu)) - 2*Real.pi*I_r| ≤ C*(h^η + (d/h)^η)
TeX 3077-3121. Split into:
 L2a: B = raw + rawTransposed + bounded centring (SoftShellBound.lean:49). Centring cross terms are O(1) (row L1 of raw
      is bounded), so h*(them) <= C h. Since K is odd, raw(z,z')+raw(z',z) = <psi(z_r)-psi(z'_r), K^d(x_r-x'_r)>.
 L2b: change to physical variables at time r (frame preserves measure): h * int f_r(x,v) f_r(x',w) (Delta_r . K^d(x-x'))
      (Delta_{r+h} . K^d(X-X')) with X,X' the positions at r+h. Put x-x'=h y (dx' = h^3 dy). K^d(hy)=h^-2 K^{d/h}(y).
      X-X' = h(y+v-w+O(h)) by boundedness of the field. Prefactors h*h^3*h^-2*h^-2 = 1.
 L2c: rho := max(h^{1/12}, 2d/h). If rho>=1/4 both sides are bounded (use upper bound). Else insert smooth cut-offs
      restricting |y|, |y+q| (q=v-w) to [rho,1/rho]; the omitted part is O(rho) (use L1-type bounds
      int_{|y|<rho} |K(y)||K(y+q)| <= C(rho/|q|^2 + ...) -- note this is singular at q=0; instead split |q|<rho^{1/2}
      or use int |y|^-2|y+q|^-2 dy = c/|q| and Holder: the omitted set has bound C rho^{1/2}/|q|^{3/2}, integrable in q).
      Any positive exponent is enough for eta.
 L2d: on the cut set replace second positions by y+q, Delta_{r+h} by Delta_r, x' by x in the weights: cost O(h rho^{-8}).
      |K|<=rho^-2, |DK|<=C rho^-3, volume rho^-3. Time change of f*psi along characteristics is -grad_x f (decays);
      chi=0 where |y|>=rho>=2d/h.  Hence K^{d/h}=K there.
 L2e: remove cut-offs (same O(rho) bound) and apply L1 with a=b=Delta: 2 pi |Pi_perp Delta|^2/|q| ->
      2 pi int f(x,v)f(x,w)|Pi Delta|^2/|v-w| = 2 pi I_r (match landauIntegrand, Soft/Coefficient.lean:94).
 Because we use the exact profile f here (not f^d) the O(d) profile comparison of TeX 3123-3130 is NOT needed.
 In the paper h<0 also occurs; by symmetry of the integral only r'>r is needed.

### L3 (medium). eq:softHS for J.
theorem soft_HS_J ... : ∃ C ≥ 0, ∀ d∈(0,1), ∀ t u, 0 < t → t ≤ u → u ≤ T →
 |∫ p, (∫_0^t B_r p) * (∫_0^u B_r p) ∂(mu.prod mu) - 4 * Real.log (1/d) * softBeta f t| ≤ C * t * (1 + |Real.log t|)
Proof: Fubini. Square part = 2 int_0^t dr int_0^{t-r} dh <B_r,B_{r+h}>. h<d: |<>|<=C/d, total C t. h>=d: L2 gives
2 pi I_r/h + O(h^{eta-1} + d^eta h^{-1-eta}); errors integrate to C per r. Main: 4 pi int_0^t I_r log((t-r)/d) dr
(if t-r<d the term is absent; bound the difference) = 4 l beta(t) + O(t(1+|log t|)).
Cross part int_0^t int_t^u C/(d+r'-r) <= C t(1+|log t|). (beta = pi int I, so 4 pi l int I = 4 l beta.)

### L4 (medium). Dyadic shells of the kernel.
For a = 2^{-k} >= d/2 (plus one lumped core a~d, plus one bounded part = far field + centring):
 Jk(t) := int_0^t of B_r restricted to |x_r - x'_r| ~ a. Prove  HS(Jk(t)) <= C sqrt t,  sup row L1 (hence op norm) <= C t a.
HS: two-time bound at equal radii: int int min(a^{-4} a^3, a^{-4} a^3 a^3/h^3) dr dr' <= C t (svb_visit_bound_pair_two_radius_ratio,
SoftVisitBounds.lean:1632). Core: a^{-1} min(1,d^3/h^3) with |K^d|<=d^-2, integrates to C t. Op: |K|<=a^-2 on a set of x'-volume a^3.
Bounded part: HS, op <= C t.

### L5 (medium). Schatten-4 bounds, uniform in d.
 (i) S4(T^d_s) <= C: kernel of T*T in physical variables is <= C(1+|x-x'|^-1) since |K^d|<=|K|; copy
     hT4_of_physCompOnly (Schatten4Majorant.lean:946) for the regularised kernel (centring is a bounded extra).
 (ii) S4(U^d_{t,0}-1) <= C t and same for the adjoint (Duhamel U' = ∓T U; needs triangle inequality for S4 under a time
     integral: ||X||_4^2 = ||X*X||_HS; template sd_duhamel_isSchatten4, SchattenDuhamel.lean:1710).
 (iii) S4(Jk) <= C t^{3/4} a^{1/2} (||Jk||_4^2 <= ||Jk||op ||Jk||HS), hence S4(J_t) <= C t^{3/4}; same for T^d_s gives nothing new.
Check the sign convention of U' in IsLinearisedPropagator first.

### L6 (medium-hard). eq:softHS and eq:softmean for A.
E_t := A_t + J_t = -int_0^t [X_s^* b_s + b_s X_s + X_s^* b_s X_s] ds, X_s := U_{s,0}-1, b_s=T_s+T_s^*.
 (i) HS(E_t) <= C t^2 (S4*S4).
 (ii) |<E_t, J_u>_HS| <= C (t+u). Integrate by parts: int X^* b = X_t^* J_t - int (X_s')^* J_s ds, X' = ∓T U.
      <X_t^* J_t, J_u> = sum_{k,l} tr(.. J_k J_l): put the S4 factor X (norm <= Ct) and the shell with the LARGER k in S4
      (norm t^{3/4}2^{-k/2}) and the other shell in HS (sqrt u); sum_{k,l} 2^{-max(k,l)/2} < infinity.
      Same for int (U^* T^*) J_s J_u (S4 norm of T is bounded). The term X^* b X: |tr(X^* b X J_u)| <= S4 S4 S4 S4.
      Cyclicity and self-adjointness of J_k, J_l let you choose which shell goes in S4.
 (iii) conclude |<A_t,A_u> - 4 l beta(min t u)| <= C (t+u)(1+|log min|) and in particular ||A_t||_HS <= C sqrt(t l + 1).
 (iv) |m(A_t) - ||A_t||_HS^2/4| <= C t^2. m = (1/2) sum(lam - log(1+lam)) = sum lam^2/4 - sum lam^3/6 + O(lam^4) for |lam|<=1/2;
      the finitely many |lam|>1/2 (only if t>=c; number <= 16 sum lam^4) give bounded terms since 1+lam >= c (U invertible).
      sum lam^4 <= C t^4. tr A^3 = -tr J^3 + terms containing E: tr J^3 = sum_{klm} tr(Jk Jl Jm) with the largest index in op
      (t 2^{-k}) and the other two in HS (sqrt t each): O(t^2); terms with E: HS(E)*S4(J)^2 <= C t^{7/2}; EEJ, EEE bounded by t^4.
Result: |m(A_{t}) - l beta(t)| <= C t (1+|log t|), uniformly in d. No S3, S_{3/2} or S_{12/5} is needed
(this replaces TeX 3138-3150; only S4 and HS/op of shells).

### L7 (medium, self-contained). CLT for degenerate pair statistics (replaces TeX 3195-3240 by a martingale CLT).
theorem degenerate_pair_clt {μ : Measure Phase} [IsProbabilityMeasure μ] (H : ℕ → Phase → Phase → ℝ) (L : ℕ → ℝ) (v R : ℝ)
 (hm : ∀ N, Measurable (Function.uncurry (H N))) (hs : ∀ N x y, H N x y = H N y x) (hc : ∀ N, IsSeparatelyCentredKernel μ (H N))
 (hb : ∀ N x y, |H N x y| ≤ L N) (hrow : ∀ᶠ N in atTop, ∀ x, ∫ y, H N x y ^ 2 ∂μ ≤ R)
 (hHS : Tendsto (fun N => ∫ x, ∫ y, H N x y ^ 2 ∂μ ∂μ) atTop (𝓝 v))
 (hG : Tendsto (fun N => ∫ x, ∫ y, (∫ w, H N x w * H N w y ∂μ)^2 ∂μ ∂μ) atTop (𝓝 0))
 (hL : Tendsto (fun N => L N ^ 2 / N) atTop (𝓝 0)) (t : ℝ) :
 Tendsto (fun N => ∫ Z, Complex.exp (Complex.I * t * pairKernelAverage (H N) Z) ∂Measure.pi (fun _ : Fin N => μ))
   atTop (𝓝 (Complex.exp (-(t^2 * v/4))))
(variance v/2.) Proof: X_j = N^-1 sum_{i<j} H(z_i,z_j) martingale differences; McLeish/Lindeberg-telescoping.
Conditional variance V = N^-2 sum_j sum_{i,i'<j} G(z_i,z_i'), G = H∘H: E V = (N-1)v_N/(2N); diagonal variance <= C R^2/N;
off-diagonal <= 2||G||^2 -> 0. sum E X_j^4 <= C (L^2 v/N^2 + R^2/N) -> 0 (pairKernelAverage_fourth type computation).
Mathlib has no martingale CLT: the job includes the telescoping argument (use the stopped sum where V_j <= v+1).

### L8 (easy). Uniform increment: |P_{s,t'} - P_{s,t}|(z,z') <= C (t'-t)/d^2.
From the Volterra equation in s (E3/RowMain.lean:147): Q(s) = int_t^{t'} [b - comp(P_{.,t'})] - int_s^t comp(Q);
|b|<=C d^-2, |comp(P)| <= 2 (row L1 of T^d) (C/d), Gronwall on sup. With Pkernel_bounded: |Q| <= C min(1/d, D/d^2) <= C sqrt(D) d^{-3/2}.

### L9 (easy-medium). 4th-moment modulus.
Copy varSup_process_modulus with hypothesis Integrable ((X t - X s)^4) and integral <= L * dist s t ^ 2.

### L10 (medium). Finite-dimensional convergence.
For times t_j in [0,T], u_j in [0,M] and real c_j, c'_j: kernel H_N = sum c_j (-P_{0,t_j})/sqrt l + sum c'_j (-P_{0,u_j/l}).
Apply L7. HS -> 2 v* where limit variance is sum c c 2 beta(min) + sum c' c' 2 kappa min (L6(iii); cross terms
4 l beta(u/l)/sqrt l -> 0). Op norm of H_N -> 0 gives hG (||G||_HS <= ||H||op ||H||HS; ||A_t||op <= Ct).
Rows <= R: E3/RowPkernel.lean:25 with s=0. L <= C/d. Constant terms: (m(A_t)-l beta(t))/sqrt l -> 0 and
m(A_{u/l}) -> pi I_0 u = softKappa f * u (L6, continuity of I).  Cramer-Wold gives the vector law = softGaussianPair at the grid.

### L11 (medium). Tightness and assembly.
Encode one path on [0,T]: s -> (first(s), second(M s/T)) in ℝ×ℝ; apply varSup_process_remove with l := 0.
Modulus: only the B_N part (the constants converge uniformly, L6). pairKernelAverage_fourth_le with Q increment:
first: row^2 <= C D (1+l)/l <= C D, L^2 <= C D d^-3 / l, HS^2 <= C D => E <= C D^2 (N^{-1/2} d^{-3} -> 0 since sigma<1/6).
second: D = |u-u'|/l: row^2 <= C|u-u'|, L^2 <= C D d^-3 => E <= C |u-u'|^2.
Path continuity (so the fallback 0 is not taken): t -> m(A_t) continuous by TraceLogPerturb.lean:281 with
||A_t - A_s||_HS <= C sqrt(D(1+l)) and the gap 1+lam >= c. BN part: continuousOn_exactCoulombLeadingBN (in the target file).
Then TendstoInDistribution of the pair follows by the continuous map back.
Dependencies: L0; L1->L2->L3->L6; L4->L5->L6; L7,L8,L9 independent; L10 <- L6,L7; L11 <- L8,L9,L10.

## theorem_soft: what it needs beyond the above (not small jobs as the tree stands)
 T1 (large refactor) re-prove ECM1*/E3/E3Grad operator facts for a FAMILY g_N solving regularised Vlasov with constants
    from SoftBounds only, sigma<1/3 (today: ExactCoulombBase, sigma<1/6, single exact profile). Includes frame existence for K^d,
    operator data, row/gradient increments, op norm, S4. A good way: a structure bundling (profile, frame, constants) with all
    lemmas stated as "forall data with these bounds"; this is mechanical but touches dozens of modules.
 T2 eq:softerror (TeX 3163-3176) for the regularised flow: sup_t |E_{s,t}| in L2(G_s) <= C(1+l)(N^{-1/2}d^{-3/2}+N^{-1}d^{-3}).
    E4Inc proves a version for the exact flow with truncated force; reuse the algebra.
 T3 stopping and softpath (TeX 3178-3190); template VarSup/ECStopped.lean.
 T4 sharp fourth moment for tightness when sigma in [1/6,1/3): E B_N(H)^4 <= C(R^4 + N^-2 R^2 L^2) (TeX 3244-3249).
    pairKernelAverage_fourth_le (N^{-1/2}) is NOT enough. Small self-contained job (count label coincidences).
 T5 L2 above for the profile g_N and replacement by f_s at cost O(d) (TeX 3123-3130: Gronwall for f^d - f in weighted C^1).
 T6 reversed identity under F_t (eq:softreverse), two-copy Gaussian comparison and truncation (TeX 3262-3352);
    L7 does not cover it (V1 conditional on common marks). Needs its own 4-5 jobs; consider a conditional version of L7.
 T7 assembly (fdd, tightness, stopping via ProcessRemove, TV).
Recommendation: do the leading limits first; do not start theorem_soft until T1 is designed.

## (c) Suspicious / remarks
* No statement found false. exactCoulomb_leading_limits: T is chosen from B only; choose it from B.field_lipschitz (L0),
  all other constants may depend on f. The hypothesis SoftSetup/fd is irrelevant to the conclusion (harmless).
* theorem_soft has sigma<1/3 whereas every available operator lemma assumes sigma<1/6: check before citing any.
* pairKernelAverage_fourth_le has N^{-1/2}, weaker than the paper; fine for sigma<1/6 only.
* Docstring of TheoremSoft.lean refers to B19_AUDIT.md, which is not in the tree.

## REVISION 2026-12-30 (orchestrator): no dyadic shells
L4 is not needed. With b_s = T_s + T_s^*, X = U-1: S4(J_t), S4(A_t) <= C t directly (S4 of T^d uniform). For the mean one needs only o(sqrt l):
split T^d = P + R with HS(P) <= K(delta), S4(R) <= C delta^{1/4} (R = T^d - T^delta), then
|m(A)-|A|^2/4| + |<A+J,J>| <= C(K(delta) t^3 + delta^{1/4} t^2 HS + t^4), HS ~ sqrt(l t). Divide by sqrt l, l->infinity, then delta->0; uniform in t.
Initial layer t=u/l: all errors -> 0 with delta=1. Jobs: FamDefs (interface), Mas* (m), Cov* (covariance), Spl* (splitting, instantiation), then
L6' assembly: (a) |int P_t P_u - 4 l beta(min)| <= C(1+sqrt l) and the sharper form for small times; (b) sup_t |m(A_t)-l beta(t)|/sqrt l -> 0, sup_u |m(A_{u/l}) - kappa u| -> 0.
