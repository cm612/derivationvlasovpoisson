<!-- Plan of 30 December, from reading only; proposed Lean statements were not type-checked. Orders take precedence. -->
# Item 4: Estimates/Micro.lean (TeX 1824-2016). Read-only audit; nothing built.

## Verdict
`lemma_mid` + `lemma_sign` as black boxes are NOT sufficient. None of E1-E9 (harness/PLAN-MICRO.md sec. 5) exists
(no eq:triangle/swcost/twovis/triple/pairsize/discard module in ProofsB; `ProofsB/E3*,E4*` are the unrelated exact-Coulomb E3/E4;
no VarSup/UpperMicro* file). The correction P for radii below R_* is the predicted-pair sum, so the proof also uses the
prediction toolkit (S1-S11, switches), which for alpha=2 is NOT closed (see S0 below / plan_sign.md).

## (a) Status
| item | file | state |
|---|---|---|
| lemma_micro_subcritical, alpha < shortProofThreshold=9-sqrt51 | Estimates/Micro.lean:~36; ProofsB/VarSup/ProcessMicroBelow.lean | proved |
| same, 9-sqrt51 <= alpha <= 1.927 | Estimates/Micro.lean:39 | sorry |
| lemma_micro_coulomb | Estimates/Micro.lean:58 | sorry |
| lemma_micro_symbol | Estimates/Micro.lean:100 | sorry |
| eq:graph (M5) | ProofsB/MicGraph.lean:90,126 `mic_graph_moment(_pairKernel)` | usable |
| truncation (M7) | ProofsB/MicTrunc.lean:85 `mic_trunc_observable` (residual <= e + b sqrt delta, abs P' <= 2 lambda), `mic_exists_lambda` | usable |
| tail Cauchy-Schwarz | ProofsB/Mid/MidTailCS.lean:44 `mid_tail_cs`, `mid_tail_second` | usable |
| lag estimate | ProofsB/MicShellP*, MshLag*, MicLag* | usable |
| short-range micro | ProofsB/IndGFinal.lean:34 `indg_micro_subcritical_short` | proved |
| prediction force/paths, blocks | Estimates/SignDefsPart1-2.lean (`predictionL`, `switchC`, `switchS`, `predictedPath`, `SignBlock`, `signProduct`) | defs |
| switch cut-off eq:switch | ProofsB/Swi*.lean (`swi_C_le_S`, `swi_C_velocity_deriv`, `swi_cutoff_char_bound`) | proved |
| eq:switchweight | ProofsB/Sign/SignSwitch{Geom,Measure,Product,Visit}.lean (`switchS_productLaw_le`) | first half; check the weighted `|d_v C| |K|` half before use |
| transEta, switchCij, transcostLHS/Bound | ProofsB/S11Defs.lean:53,57,110,123 | defs |
| eq:transcost | ProofsB/S11Main01.lean:139 `eq_transcost_StarBound` | conditional on `S11Input` |

## (b) Jobs (order). "SB F G" := `StarBound (fun N => F) (fun N => G)` (N^eta loss).
Common hypotheses (H): `(hα : IsRieszExponent α) (hf : StrongProfile α T f) (hrow : IsSignScaleRow row) (hd : (row.d:ℝ) ≤ 2-α)
(hχ : SmoothCutoff χ) (flow : IndependentVlasovFlow α T f) (s) (hs : s ∈ Set.Icc 0 T)`, n large fixed.

S0. (prerequisite for Coulomb and alpha>1.927) plan_sign.md jobs A1, B*, C1.

E0. [easy-medium] New definitions file `ProofsB/Cut/CutDefs.lean`:
```
noncomputable def cutL (χ) (row) (flow) (n) (s) {N} (i j : Fin N) (u : ℝ) (Z : Config N) : ℝ :=
  (1 - transEta χ row N u * switchCij χ row N i j Z) * predictionL row χ flow n s i j u Z
noncomputable def cutP ... (N) (Z : Config N) : ℝ :=
  (N:ℝ)⁻¹ * ∑ i, ∑ j with i < j, ∫ u in (0:ℝ)..signH row N, (1 - u / signH row N) * cutL χ row flow n s i j u Z
noncomputable def cutA ... := ((N:ℝ) * signH row N)⁻¹ * ∑ i, ∑ j with i < j, ∫ u in (0:ℝ)..signH row N, cutL ...
```
plus measurability in (s,Z), permutation symmetry, and differentiability of s ↦ cutP (S (t-s) Z) at collision-free Z (flow is C^1 in
its start time; the force predictionForce is smooth). The differentiability part is medium; keep it a separate theorem.

E1. [medium] repeated pair: ∀ i≠j,
`SB (∫ Z, (∫ u in 0..signH row N, |predictionL row χ flow n s i j u Z|)^2 ∂productLaw f s N) (signH row N * signRstar row N ^ (2*(row.d:ℝ)))`.
Math: split on PredictionGood (complement: polynomial bound times N^-D). On G the predicted relative path is within o(b') of free
transport; |L| <= C |q(Y*(u))|, |q| <= |Y|^-α on a<=|Y|<=2R_*. Dyadic shell r: visit probability <= C(r^3 + r^2 h U), duration <= r/U;
second moment <= h r^{4-2α} <= h r^{2d} (since d<=2-α); sum over r<=2R_*, N^eta for d=0. Small speeds: U>=w by the velocity cut-off.

E2. eq:triangle. Two jobs.
 E2a [medium, pure geometry] on G and |v|<=N^eta: (predicted encounter ij at u) -> |Y+uW| <= C N^eta (R_* + u h^2); (switchS=1) ->
 exists |τ|<=3 m with |Y+τW| <= 3 B(W).
 E2b [hard] for distinct i j k and each of the three configurations (predictions ij,ik + visit jk; prediction ij + visits ik,jk;
 and the repeated-edge version), the G-probability, sup over offsets in [20m,h], is SB-bounded by
 `Dtri := h^4 + (R_*/m)^2 + b^2 θ^{3-4p}/m^2 + (b/m)^{3/(1+p)}` times the product of the retained edge probabilities,
 p = predictionP row, θ = predictionTheta row N b. Proof TeX 1845-1872 (v_j in a tube of radius h^2+(R_*+B)/m;
 ∫_0^1 U^2 max(U,θ)^{-4p} dU <= C θ^{3-4p}; θ^{1-2p} <= θ^{3-4p}; repeated edge: |W| <= h^2+R_*/m+(b/m)^{1/(1+p)}).

E3. [medium-hard] eq:swcost: first L1 norm of the terms where (D_N - D_0) hits C^ij, times ∫du and 1/N, is
 SB-bounded by N^2 h R_*^{1+d} ((m/b) M N^{-(1+d)/3} + b/N) + N (m/b) M R_*^d h^d, M=signM=m b^2.
 Inputs: conditional mean of force discrepancy omitting j <= C(N^{-(1+d)/3} + |K_ik|/N) (see `mid_N8_conditional_force_actual`,
 harness/REPORTS.md:6476, ProofsB/Mid), eq:switch, eq:switchweight, weighted bound eq:twopred.

E4. [medium] eq:twovis: remainder after first-order expansion of C^ij and m D_0 C^ij in the C_ik,C_jk is <= C N^eta Σ_{e≠e'} S_e S_e'
 (elementary: |1-Π(1-c_e) - Σc_e| <= Σ_{e<e'} c_e c_e' for c∈[0,1]; give this as its own easy lemma), and the sum costs
 N^3 h m R_*^{1+d} b^4 + N^2 h R_*^{1+d} b^2 Dtri. Four-label terms = tree, three-label = triangle (E2b). Needs forest integration (plan_sign C1).

E5. eq:triple, F := (Nm)^{-1} Σ_{i,j,k distinct} ∫_{20m}^h β(u) L_ij(u) Θ_ik du, |β|<=1, Θ∈{C_ik, m D_0 C_ik} with velocity cut-off.
 `SB (∫ F^2) (sum of the six lines)`. Six jobs, one per overlap pattern of two triples; bounds:
  L6 (N^2 b^2 R_*^{2+d})^2            [lemma_sign with r=2 triple blocks; easy given lemma_sign]
  L5 N^3 h^2 R_*^{2+2d} b^4           [tree]
  L4a N^2 h^2 R_*^{2+2d} b^2/m       [distinct predictions]
  L4b N^2 h R_*^{2d} b^4             [equal predictions, E1]
  L3a N h R_*^{2d} b^2/m             [equal; N^3 choices x (Nm)^-2 x h R^{2d} M]
  L3b N h^2 R_*^{2+2d} Dtri/m^2      [distinct; E2b]
 Exponent check: L3a/H^2: N^{-.00073} (d=.073), N^{-.0009} (d=0). These are the tightest: NO lemma used here may lose a fixed power of N.

E6. [medium] eq:pairsize: second norm of cutP-type sums <= C N^eta (sqrt h R_*^d + sqrt N h R_*^{1+d} + N R_*^{2+d})
 (repeated edge E1 / tree on 3 labels / lemma_sign r=2 pairs). Consequence: ‖cutP‖_1 + h‖cutA‖_1 ≪ h (d>0), <= N^eta sqrt h (d=0).

E6b. [medium] assembly: D_N cutP = -N^-1 Σ L_ij(0) + cutA + E with ‖E‖_1 ≪ H, from integration by parts in u, E3,E4,E5 and eq_transcost.

E7. 64th moment.
 E7a [easy, pure combinatorics, can start now]
 `theorem pow64_le {ι} [Fintype ι] (p : ι → ℝ) (B : ι → Finset (Fin N)) (hB : ∀ e, (B e).card = 2 ∨ (B e).card = 3) :
  |∑ e, p e|^64 ≤ (∑ e : Fin 64 → ι with Pairwise (Disjoint on fun k => B (e k)), ∏ k, p (e k))
    + C * ∑ l ∈ Finset.Icc 2 64, (J p B)^((l:ℝ)/2) * |∑ e, p e|^(64-l)`, J := ∑ i, (∑ e with i ∈ B e, |p e|)^2, C absolute.
 E7b [medium] E S_64 <= C N^eta (N R^{2+d})^{64} resp. (N^2 M R^{2+d})^{64} by lemma_sign (r=64).
 E7c [hard] E J^32 <= N^{-.03*64} N^eta by forest integration (TeX 1953-1975); and the positive two-visit remainder.
 Conclusion ‖cutP‖_64 <= N^eta N^{-.03}.

E8a. [easy] truncation: λ=N^{-.005}; initial sum has second norm C(N R^{1+d} + a^{-1/2+d}); Cauchy-Schwarz + Markov with E7 gives
 contribution N^{.49-32(.03-.005)} = N^{-.31}; apply `mic_trunc_observable`.
E8b. [medium] eq:discard (TeX 1548): sqrt N R^{1+d} + N R^{1+d} w^4 ≪ H, and distances below a: N a^{1+d} ≪ H.
E8c. [hard bookkeeping] assemble lemma_micro_coulomb: radii >= h by orthogonality (cost O(H)); shells [R_*, h] by lemma_mid (sum of
 O(log N) corrections); below R_* cutP truncated; bounded+measurable+TransportDifferentiable+MicroIntegrable.
E8d. [medium] upper subcritical range with d=.073: independent lag down to r=N^{-.17} (y interpolating 1 → .88, TeX 956-961),
 then lemma_mid, then cutP; also smoothness and symmetry required by `SmoothSymmetricCorrection`, and the R↓0 limit for the
 regularised part (reuse the structure of ProcessMicroBelow.lean).
E9. [hard, last] general symbol a: centre both variables, weights |z|<=N^eta, correction depends on (f,a) on [0,s+N^{-2ω}] only.
 Prefer restating E0-E8 with a symbol from the start (PLAN-MICRO.md E9 bullet); otherwise everything is redone.

## (c) Suspicious / mismatches
1. lemma_micro_symbol asks `P N f a` for a general family with the locality clause at all r<=s with agreement only up to
   s+N^{-2ω}: cutP uses flows on [r, r+h] with h=N^{-.095}, ω=h-exponent/2, so h=N^{-2ω}: consistent, but `lemma_mid`'s correction must
   satisfy the same locality and lemma_mid's statement gives only existence (no locality). As a black box it is therefore unusable for
   E9: either strengthen an auxiliary version of lemma_mid with the locality clause or rebuild from the explicit mid correction.
2. Same problem for symmetry/C^1: `lemma_micro_subcritical` requires SmoothSymmetricCorrection (ContDiffOn 1 in (s,Z), symmetric);
   lemma_mid gives symmetric, measurable, transport differentiable, but not ContDiffOn 1. Use an explicit mid correction with a
   separate smoothness lemma.
3. switchCij and predictionL involve velocity cut-offs only for the latter; restrict velocities in Θ (E5) as the paper does:
   the pointwise multiplier hypothesis of lemma_sign (|Θ| <= K N^η' S for ALL zi zk) fails for m D_0 C_ik without it.
4. No statement found to be false.
5. `eq_transcost_StarBound` cannot be used as it stands in E6b: the Lean `mathcalT` omits ∂_s (plan_sign.md, D1-D3). Fix first.
