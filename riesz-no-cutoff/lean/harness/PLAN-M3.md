<!-- Plan of 30 December, from reading only; proposed Lean statements were not type-checked. Orders take precedence. -->
# Plan 3: lemma_mid = MidResidualM3Data
Paths relative to lean/RieszChaos. Read-only audit; statements not type-checked.

## 0. Main conclusions
* The only gap for Estimates/Mid.lean:23 `lemma_mid` is `hM3` of ProofsB/Mid/MidFrozenM3Closure.lean
  (`lemma_mid_frozen_of_M3`): for every frame Φ, `MidResidualM3Data` (ProofsB/Mid/MidResidualM3Data.lean; outer rows in
  MidOuterM3Rows.lean). I checked every exponent below: all rows follow from ONE pointwise derivative bound plus
  three integration lemmas. No row looks false. It is routine (8 jobs).
* Already proved: of `base`, the conjuncts D-row, G L2-row, weighted r^d row (only 0<d, and with C quantified after d).
  Everything involving 2nd/3rd velocity derivatives, spatial derivatives and the drift is missing.

## Master estimate (the mathematics)
F_u(z,z') := shellSymmetrisedKernel α χ r f (s+u) (Φ (s+u) s z) (Φ (s+u) s z'), 0≤u≤h, r≤h≤h0.
V_u := 1{‖x(Φ_{s+u,s}z) - x(Φ_{s+u,s}z')‖ ≤ 2r}. For kx∈{0,1} spatial derivatives (first variable) and kv velocity
derivatives (any variables), kx+kv≤3 (kx=1 ⇒ kv≤1):
   |D F_u| ≤ C ((r+u)/r)^{kv} r^{-kx} (r^{-α} V_u + r^{3-α}) =: B_{kx,kv}(u).
(kx=0,kv=1 is exactly `varSupGradBound`, VarSup/ProcessGrad.lean:12, proved in ProcessGradPoint.lean for any α∈(1,3).)
Why: flow derivatives: positions under velocity derivatives are O(u) (X = x + ∫V), all others O(1), and O(u) ≤ (r+u)^k/r^{k-1};
score jets bounded (StrongProfile); ‖D^m K_r‖ ≤ C r^{-α-m} on |x|≤2r, ‖D^m E_r‖ ≤ C r^{3-α-m}, (u/r)^m ≤ ((r+u)/r)^kv.

Row consequences (k=kv): one-time visit μ{V_u} ≤ C r^3; two-time E[V_u V_u'] ≤ C r^6/(r+|u-u'|)^3; weighted
E[V_u ‖K(x_j-ζ)‖] ≤ C r^3 (r+u)^{-2}. Hence for G := ∫0^h B_{kx,k}(u) du:
   L1:  ∫G dμ ≤ C h^{k+1} r^{3-α-k-kx}
   L2:  ∫G² dμ ≤ C h^{2k+1} r^{4-2α-2k-2kx}     (∫∫ r^6/(r+|u-u'|)^3 ≤ C h r^4)
   weighted: ∫G‖K(·-ζ)‖ ≤ C r^{3-α-k-kx} ∫0^h (r+u)^{k-2} du + C h^{k+1} r^{3-α-k-kx}
Compare (midD=h²r^d, midG=h^{3/2}r^{-1+d}, M1=h³r^{-1+d}, M2=h^{5/2}r^{-2+d}; use r^{2-α} ≤ r^d since d≤2-α, r≤1):
| row | (kx,k) | result | target |
| D | (0,1) | h² r^{2-α} | D |
| G² | (0,1) | h³ r^{2-2α} | G² |
| weighted base | (0,1) | r^{2-α}(1+log) | r^d·N^η (also covers d=0) |
| M1 | (0,2) | h³ r^{1-α} | M1 |
| M2² | (0,2) | h^5 r^{-2α} | M2² |
| marked weighted | (0,2) | r^{1-α}·h | h r^{-1+d} |
| (h/r)M1 | (0,3) | h^4 r^{-α} | h^4 r^{-2+d} |
| ((h/r)M2)² | (0,3) | h^7 r^{-2-2α} | h^7 r^{-6+2d} |
| spatial (G/h)², (M2/h)², M1/h | (1,0),(1,1) | h r^{2-2α}, h³r^{-2α}, h² r^{1-α} | ok |
| drift | u=0 term + h^{-1}∫ | L1: r^{3-α} ≤ h²r^{-1+d}; L2: r^{3-2α} ≤ h^{2k-1}r^{-2k+2d} (r≤h) | ok |

## (a) Status of the six rows
| field | conjunct | status |
| base | ContDiff 1 of g, H measurable/bounded | missing (needs flow C³) |
| | ‖g‖²≤G² | VarSup/ProcessGradL2.lean:13 `varSup_grad_l2` (via ProcessGradPoint/Deriv) |
| | ‖g‖ row ≤ D | ProcessGradL1.lean `varSup_grad_l1` |
| | ‖g‖·‖K‖ ≤ r^d | ProcessGradW.lean:~84 `varSup_grad_w` (0<d only, C depends on d: NOT uniform over z∈K; redo) |
| | H L2 M2, H column M1 | missing (2nd derivative) |
| spatial | all | missing |
| drift | all | missing (continuity lemmas for micTriDrift: MshC1.lean) |
| marked (both) | all | missing |
| inner (both) | all | missing (3rd derivative) |
| outer (both) | derivative rows | missing; centring of b: MicShellP.lean `mic_tri_centre_first`; sourceJ primitive D row: `varSup_grad_l1` |
Useful: flow C² with bounds S5/Regularity/S5TwoExplicit.lean:113 `characteristicHigherRegularity_two_explicit`;
generic flow jets VarSup/PicardFlowJet.lean:403 `flow_jet` (JetH), StrongProfile/AlphaTwo/TwoLadder.lean:302;
field jets S5/Regularity/S5FieldJets.lean (rieszFieldIter, any order); short-time first derivative
VarSup/ProcessGradFlow.lean `varSup_grad_flow`; visits shlm_/shg_ files, ShlM2.lean:31 `shl_M2_weighted`,
Mid/MidForceWeightedVisit.lean; differentiation under ∫: ProcessGradDeriv.lean, MshPair.lean.

## (b) Jobs
### J1 (medium). Flow jets to order 4.
theorem m3_flow_jets {α T f Φ} (hα : IsRieszExponent α) (hα2 : α ≤ 2) (hf : StrongProfile α T f) (hΦ : IsVlasovFrame α T f Φ) :
  (∀ s∈Icc 0 T, ∀ u∈Icc (0:ℝ) 1, s+u ∈ profileTimeInterval T → ContDiff ℝ 4 (Φ (s+u) s)) ∧
  ∃ C ≥0, ∀ (s u) (same), ∀ k, 1≤k → k≤3 → ∀ x v,
    ‖iteratedFDeriv ℝ k (Φ (s+u) s) (x,v)‖ ≤ C ∧ ‖iteratedFDeriv ℝ k (fun w => (Φ (s+u) s (x,w)).1) v‖ ≤ C*u
(order 4 only for ContDiff; if `ContDiff ℝ 2` of the third derivative is not needed, 3 suffices: inner needs ContDiff 2 of D_v p, i.e. p∈C³.)
Proof: field jets (S5FieldJets, ρ Schwartz) -> flow jets (flow_jet) -> X(u)=x+∫0^u V, differentiate. Use u≤1 and T+1 window.
### J2 (easy-medium). Kernel, centring-field and score jets.
theorem m3_kernel_jets (hα) (hχ : SmoothCutoff χ) : ∃ C, ∀ r>0, ContDiff ℝ 4 (shellRieszKernel α χ r) ∧
  ∀ m ≤ 3, ∀ x, ‖iteratedFDeriv ℝ m (shellRieszKernel α χ r) x‖ ≤ C*r^(-α-(m:ℝ)) * (if ‖x‖≤2*r then 1 else 0)
theorem m3_field_jets (hf : StrongProfile α T f) ... : ∃ C, ∀ r>0, r≤1, ∀ t∈profileTimeInterval T, ContDiff ℝ 4 (shellRieszField α χ r f t) ∧ ∀ m≤3, ∀ x, ‖iteratedFDeriv ℝ m (shellRieszField α χ r f t) x‖ ≤ C*r^(3-α-(m:ℝ))
theorem m3_score_jets : velocityScore f t is C^4 with ‖iteratedFDeriv ℝ m‖ ≤ C for m≤3 (also m=0).
Proof: scaling K_r(x)=r^{-α}K_1(x/r) (template ProcessGradKernel.lean); convolution with bounded ρ over ball r^3; score = ∇_v log f.
### J3 (medium). Master pointwise bound.
def m3B (α C r u : ℝ) (kx kv : ℕ) (V : ℝ) := C*((r+u)/r)^kv * (r^kx)⁻¹ * (r^(-α)*V + r^(3-α))
theorem m3_point : ∃ H>0, ∃ C≥0, ∀ r h s u, 0<r → r≤h → h≤H → s∈Icc 0 T → u∈Icc 0 h → ∀ x y v w,
 ContDiff ℝ 3 (fun q : Pos×Pos => F_u (x,q.1) (y,q.2)) ∧
 (∀ k ≤ 3, ‖iteratedFDeriv ℝ k (fun q : Pos×Pos => F_u (x,q.1) (y,q.2)) (v,w)‖ ≤ m3B α C r u 0 k (V_u (x,v) (y,w))) ∧
 (∀ k ≤ 1, ‖iteratedFDeriv ℝ k (fun q : Pos×Pos => fderiv ℝ (fun x' => F_u (x',q.1) (y,q.2)) x) (v,w)‖ ≤ m3B α C r u 1 k (V_u (x,v) (y,w)))
(k=0 bound: shl_b_pointwise type; for kx=0,kv=0 use (|S-S'| bounded) r^{-α}.) Proof: norm_iteratedFDeriv_comp_le / bilinear
(ContinuousLinearMap.norm_iteratedFDeriv_le_of_bilinear) with J1, J2; decompose F = <S(a)-S(b),K(a1-b1)> - <S(a),E(a1)> - <S(b),E(b1)>.
Note: in composition bounds every factor δX from a velocity derivative gives u, so each D^mK term is ≤ (u/r)^m r^{-α}.
### J4 (medium). Row integrals. (with BaseProfile + frame)
theorem m3_row_L1 : ∫⁻ y, ofReal (∫ u in 0..h, m3B α 1 r u kx k (V_u x y)) ∂μ_s ≤ ofReal (C*h^(k+1)*r^(3-α-k-kx))
theorem m3_row_L2 : ∫⁻ y, ofReal ((∫ u in 0..h, m3B ..)^2) ∂μ_s ≤ ofReal (C*h^(2k+1)*r^(4-2α-2k-2kx))   (k+kx ≥ 0)
theorem m3_row_weighted : (k = 1 or 2, kx=0) ∫⁻ y, ofReal ((∫..)*‖rieszKernel α (position y-ζ)‖) ≤ ofReal (C*r^(3-α-k)*(∫ u in 0..h,(r+u)^(k-2)) + C*h^(k+1)*r^(3-α-k))
for r≤h≤min h0 1, s∈Icc 0 T; and the same with x,y exchanged (V symmetric, column rows).
Proof: templates varSup_grad_l1/l2/w; L2 core: ShgL2Core.shg_L2_core; weighted: shl_M2_weighted with d:=0.
Also pointwise versions at u=0 (for drift): ∫ m3B(0) ≤ C r^{3-α-kx}; ∫ m3B(0)^2 ≤ C r^{3-2α-2kx}.
### J5 (medium). Differentiation under the time integral and joint measurability.
p = shlP, p x y = ∫0^h (1-u/h) F_u. For all x,y: q ↦ p (x.1,q.1) (y.1,q.2) is C³, D^k p = ∫(1-u/h) D^k F_u, hence
‖D^k_{…} p‖ ≤ ∫0^h m3B; analogous for fderiv in x, and for micTriDrift = h^{-1}∫0^h F_u - F_0 (bound h^{-1}∫m3B + m3B(0)).
Measurability of (i,j) ↦ all these derivatives (measurable_fderiv_with_param on jointly continuous functions). Watch micClamp.
### J6 (easy-medium). `base` and `spatial` : theorem m3_base : MidBaseM3Rows (K:=K) sc α T f Φ χ, m3_spatial similarly.
hypotheses: (hα1 : 1<α) (hα2 : α≤2) (hf : StrongProfile α T f) (scData : ShellMidScaleData K sc) (hd : ∀z∈K,(sc z).d≤2-α) (hΦ) (hχ).
Eventually in N uniformly in z: 0<r≤h≤min h0 1 (positive_lengths, r_le_h, h_little), N^{-C0} ≤ r (uniform_power_lower), so
1+|log r| ≤ C N^η. Use the table. Regularity conjuncts from J5; uniform bounds B0 from m3B ≤ C((r+h)/r)^3 r^{-α-1}(2).
### J7 (easy). `drift`. Same, using drift bounds of J5 and u=0 rows of J4.
### J8 (medium, long but mechanical). `marked`, `inner`, `outer` for both sourceJ.
midMarkedGradient false = D_{v_i} p(i,j), true = D_{v_j} p(i,j); midRieszCLM is an isometry (mid_riesz_norm,
MidRieszDerivative) so norms of g,H,M for inner/outer equal those of the k=1,2,3 derivatives of J5. outer extra:
(i) sourceJ=false → ∫ g i j dμ(j)=0: ∫ p (i.1,v) y dμ_s(y) = 0 for all v (mic_tri_centre_first), differentiate under ∫ with J5 bound;
(ii) sourceJ=true block: p bounds, ∫‖D_v p(i,·)‖ ≤ D (L1,k=1), ∫‖D_v² p(i,·)‖ ≤ (h/r)D (L1,k=2). M column: ∫‖M i j‖ dμ(i) by symmetry of V.
### J9 (easy). Assemble MidResidualM3Data, then `lemma_mid := lemma_mid_frozen_of_M3 ... (fun Φ hΦ => ⟨J6,J6,J7,J8,J8,J8⟩)`.
Order: J1,J2 -> J3 -> J4 (parallel with J3) -> J5 -> J6,J7,J8 -> J9.

## (c) Suspicious
* MidResidualM3Data is for arbitrary ShellMidScaleData, so d may vary with z and may be 0: any constant of size 1/d is not
  allowed; use the logarithmic bound. varSup_grad_w / IndM3 therefore cannot be quoted as they stand.
* No conjunct found false. The tightest rows are G, M2 type (equality when d=2-α), so no power may be lost.
* The inner rows need C³ of p in velocity, hence field C⁴-ish for flow ContDiff: fine for StrongProfile (Schwartz), but
  BaseProfile-only lemmas do not give score jets; StrongProfile is required from J2 on.
