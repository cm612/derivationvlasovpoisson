<!-- Plan of 30 December, from reading only; proposed Lean statements were not type-checked. Orders take precedence. -->
# Item 5: Estimates/Sign.lean `lemma_sign` (TeX 1271-1822). Read-only audit; nothing built.
Paths below are relative to RieszChaos/ProofsB unless said otherwise.

## Three defects in the existing (unfrozen) interfaces. Fix these BEFORE writing more on top.
**D1. `mathcalT` is not the paper's T.** TeX 374: D_N is the SPACE-TIME transport operator (includes ∂_s); TeX 1566: T = D_N - ∂_u.
 Lean `S10/S10Defs.lean:305`: `mathcalT = phaseNewtonGenerator - deriv (in u)`, with NO derivative in s (s is a frozen parameter).
 For the independent path, paper: T Φ(s+u,s,z) = D_zΦ·(0, a - E_s(x)) (pure |Δ|, because ∂_sΦ = -D_zΦ·(v,E_s)).
 Lean: D_zΦ(0,Δ) + [D_zΦ·(v,E_s(x)) - (V,E_{s+u}(X))], nonzero for a time dependent field. This is the source of the
 "pure |Δ| refuted / additive remainder" problem (harness/REPORTS.md ~4385-4400) and, worse, `eq_transcost_StarBound`
 (S11Main01.lean:139) bounds the WRONG operator: integrating D_N of ∫(1-u/h)L(s,u,Z)du by parts needs ∂_s L.
**D2. J has its constant normalised to 1.** `predictionJ` (S10Defs.lean:77-) = N^-1 ∫(uM + ind/(ρB^{2-d})), and `S5VariationInput*`
 (S10Defs.lean:355, S5/Normalization/NormalizedDefs.lean:133) demand delta/tau recurrences with coefficient exactly 1 on J.
 Paper TeX 1575-1585: J = (C/N)∫..., "for a sufficiently large constant C". With C=1 the structure is not derivable for steep χ.
 Also indicator radius: 3B here; `predictionQ_fderiv_split_le` (S5/Tested/DerivSplit.lean:20) gives 2B (compatible).
**D3. α ≤ 1.927 everywhere in S3/S9/S10 closed theorems.** `maxSubcriticalAlpha=1927/1000` enters because `PredictionInputs`
 (S3/GoodAux.lean:259) and S9 shell structures quantify over BOTH rows, and the subcritical row (d=.073) needs d ≤ 2-α.
 lemma_sign allows the Coulomb row for every α∈(1,2], and lemma_micro_coulomb needs α=2. So α∈(1.927,2] is NOT covered.
Also: `S11Input.trpred` (S11Inputs.lean:237-) hardcodes factor 2 and no remainder; `eq_trpred_good_two_of_zero`
 (S5/Normalization/NormalizedTrpred.lean:276) gives factor 4 and needs Rdelta=0, Rtau=0.
 `S5Assembly.eventually_nonempty_S5FiberInput` (S5/Assembly/S5FiberAssembly.lean:62) is VACUOUS (fixed u>0 then u ≤ signH N → 0);
 use `eventually_nonempty_S5FiberInput_uniform` (S5/Uniform/UniformMain.lean:36) instead.

## (a) Status
| step | usable theorems | state |
|---|---|---|
| S1 Q_l | S1/Results.lean, S1/FinalDeriv.lean:40 (constant chosen after N) | done except uniform derivative constant |
| S2 caps/means | S2/S2StatementsProved.lean | done |
| S3 good event | S3/GoodInputsS2.lean:212 `prediction_good_probability` | done, α≤1.927 |
| S4 links | S4/S4S1First.lean:301, S4/S4Step.lean:45 (hypothesis `ScaledPathDerivInput j`) | done conditionally; j≥2 base missing |
| S5(i) closeness | `backgroundPath_coarse_close(_hu)`, `_final_close(_hu)` in S5 | done on good event |
| S5(ii) det 1+O(N^-1000) | S5/Limit/*, `one_particle_det_one_add_le_inv_pow`, S5/FiniteStep | order 1 done; higher derivatives no |
| S5 variation recurrence | S5/Tested/TestedVariationStep.lean:15 (hypothesis: step identity; ∃K after all data); S5/Normalization/NormalizedRecurrence.lean | open (D1,D2) |
| S6 forest | S6/Core, Integration, Piola (abstract det/IBP) | not instantiated; eq of TeX 1440-1466 missing |
| S7 eq:twopred | S7/S7Main.lean:223 `twopred_fiber_bound_uniform` + UniformMain.lean:36 | done |
| S8 switches | Swi*.lean; Sign/SignSwitch*.lean | done (check weighted half of eq:switchweight) |
| S9 eq:J | S10/R1/R1S9Adapter.lean:184 `s9JInput_proved_of_maxSubcriticalAlpha` | done, α≤1.927 |
| S10 rows | S10/S10RowWbpMain.lean:38; S10/R0/S10RowsR0Fields.lean:66; S10/R1/R1Bound03.lean:94; S10/AllR/*; S10Rows.lean:200 `eq_row_of_rowInputs` | rows done (α≤1.927); assembly to `S10RowInputs` not written |
| S11 eq:transcost | S11Main01.lean:139; S11/Adapters (m1 fields proved given S5FiberInput) | conditional, and D1 |
| lemma_sign | Sign/SignZeroCorollary.lean:19 (all offsets 0), SignReduction, SignInitialPair | only zero offsets |
| G1-G4 | none | open |

## (b) Jobs
A1 [easy, definitions] replace T:
```
noncomputable def mathcalTs (α T : ℝ) (N : ℕ) (s u : ℝ) (Z : Config N) (F : ℝ → ℝ → Config N → Phase) : Phase :=
  phaseNewtonGenerator α N Z (F s u) + derivWithin (fun σ => F σ u Z) (profileTimeInterval T) s - deriv (fun r => F s r Z) u
```
and `testedVariation`, `backgroundVariation` through it with F σ r Z' := path ... n σ N ... r Z'. Re-check S10/S11/S5 files that unfold mathcalT.
A2 [easy] add a constant: `predictionJK (K) := K * predictionJ`; replace J by JK in S5VariationInputAddC and S10/S11. Row bounds scale by
 K^m with m ≤ n fixed; contraction J-row ≤ N^{-a0+kappa} still < 1/2 eventually.
A3 [medium, mechanical] restate PredictionInputs / S9 shell fields / S3 / S10 with a single fixed `row` and `hd : (row.d:ℝ) ≤ 2-α`
 (drop `hαmax`). Target: `theorem prediction_good_probability_row (hα)(hrow : IsSignScaleRow row)(hd : (row.d:ℝ) ≤ 2-α)(hbase)(hframe)(hχ)(hs) : ∀ D, ∀ᶠ N in atTop, (productLaw f s N).real {Z | ¬ PredictionGood 1 α T f χ flow s N Z} ≤ (N:ℝ)^(-D)`.
 Check first that PredictionGood itself does not quantify over both rows; if it does, parametrise it by row.
A4 [easy-medium] `theorem isVlasovFrame_of_characteristic (hα)(hf : BaseProfile α T f)(flow : IndependentVlasovFlow α T f) : IsVlasovFrame α T f flow.Φ`
 (lemma_sign's flow is arbitrary; take Ψ from `exists_vlasovFrame_proof` Proofs/VlasovFrame.lean:211, ODE uniqueness gives Φ=Ψ on the
 profile interval, then transfer pushes_measure*).

B1 [medium] uniform S1 derivative: `∃ C, 0≤C ∧ ∀ N, 1≤N → ∀ lval, (lval = signB row N ∨ lval = signBPrime row N) → ∀ Y W v1 v2, ‖fderiv ...‖ ≤ C*(M‖v1‖ + ind/(ρ B^{2-d})‖v2‖)` (statement of DerivSplit with quantifiers moved). Track constants in predictionQLineDeriv_norm_le_transition.
B2 [medium] `∃ C0, 0≤C0 ∧ ∀ s∈Icc 0 T, ∀ u∈Icc 0 1, ∀ N k Z, variationSize (mathcalTs α T N s u Z (fun σ r Z' => flow.Φ (σ+r) σ (Z' k))) u ≤ C0*‖predictionDelta α f s N Z k‖`
 (Z collision free). Math: derivative = D_zΦ(s+u,s,z_k)·(0,Δ_k); free-like bounds |∂_vX| ≤ Cu, |∂_vV| ≤ C (Lipschitz field, Gronwall).
 Needs ∂_sΦ(t,s,z) = -D_zΦ·(v,E_s(x)) (differentiate the semigroup identity).
B3 [medium-hard] step identity: for collision-free Z, all t<n, the paths are differentiable in (σ,Z) and for k∉{i,j}
 T V^{t+1}_k(u) = N^-1 Σ_{p∈I\k}(K(x_k-x_p) - Q(z_k-z_p)) + N^-1(K_ki+K_kj) + ∫_0^u N^-1 Σ_p DQ(Ẑ_k-Ẑ_p)·(T Ẑ_k - T Ẑ_p) dr,
 T X^{t+1}_k(u) = ∫_0^u T V^{t+1}_k. (Since a_k = N^-1Σ_{all} K and T∫_0^u g = ∫_0^u (D_N - ∂_r) g - g(0).) Same for the tested particle.
B4 [medium] construct the structure: `∀ᶠ N, ∀ s i≠j Z, IsCollisionFree Z → PredictionGood .. → Nonempty {h : S5VariationInputAddC 2 (with JK) α T f χ row flow n s N i j Z C0 C0 // h.Rdelta = fun _ => 0 ∧ h.Rtau = 0}`
 Define delta/tau by the recurrence right hand sides and prove the _bounds by induction from B3, B1, B2; perturbed arguments: |M(current)| ≤ K M(independent)
 by S5(i) (`hMcomp,hBhi,hBlo,hYclose` of TestedVariationStep.lean:15). variationSize(V, ∫V) u ≤ 2 sup|V| gives the factor 2.
B5 [easy-medium] restate S11Input.trpred with factor 4; prove row_mean from eq_row_of_rowInputs + an assembly of the four S10 row theorems into
 `S10RowInputs`; prove row_background: E Σ_k J_ik Verr_k ≤ (h²/N)·Σ_k E Verr_k (S9 eqJ_first: integrate the i mark first; V^soft has
 K_ki and Δ without i; keep the K_{ki}/N term separately, cost 1/N).
B6 [easy] instantiate S11Input (m1 via S11/Adapters/Field.lean:196 with UniformMain.lean:36) -> unconditional eq:transcost. Needed by item 4, not by lemma_sign.

C1 [hard] forest integration (TeX 1440-1466): for a forest on a fixed number of labels, edges carrying offsets u_e∈[0,h] and independent or
 predicted relative position, nonneg integrable radial k_e: ∫ 1_G ∏ k_e(Y_e) dG ≤ C ∏ (∫ k_e + ∫... envelope). Injectivity via S7Core `lintegral_le_of_injOn_det_ge` and RadiusOne preimage closeness. State first for one star/edge (leaf induction).
C2 [medium-hard] `theorem characteristicHigherRegularity (hα)(hf : StrongProfile α T f)(flow) (j) : CharacteristicHigherRegularity α T f flow.Φ j`
 (structure S5/Base/S5RegularityReduction.lean:17): E has bounded space derivatives of all orders (convolve derivatives of ρ), then
 ODE smooth dependence + Gronwall.
C3 [medium] ScaledPathDerivInput of order j (≤65) for tested and background paths on the neighbourhood of G: induction with S4Step.lean:45.
 Uniform-in-N constants required (check `scaledForceDerivConstant` of S5/ForceDeriv is bounded in N; signature takes N).

G1 [hard] derivatives w.r.t. external marks: bounded by finite sums of products of H, H'/D, D H (D = N^{a1+2κ}) over connected graphs
 joining the path label to all distinct external labels (induction on updates; chain rule with S4 links). Recommend an inductive type of
 "weighted graph majorants" closed under product/composition.
G2 [hard] IBP: A0 = differential of (z_{j_e}) ↦ (Z*_{j_e}-Z*_{i_e})(u_e) scaled; D_e = Σ_k (A0^{-1})_{ke}∂_k; adjoint via
 S6/Integration.lean:225,398 and S6/Piola.lean:263; regularised inverse by adjugate (S6/Core `adjugate_one_add_ne_zero_imp_hasPath`).
G3 [hard] an isolated block pays b'/h (cofactor/cycle expansion).
G4 [medium] counting: v≥2 blocks, l extra labels: N^l (D h²/N)^{v+l-1} ≤ C (b'/h)^v (pure exponent arithmetic from eq:close;
 write as a standalone lemma now: D h² ≪ 1 and D h²/N ≪ (b'/h)²; verify for both rows). Potential: q=-∇V, ∫|V| ≤ C R^{2+d}; visit O(N^eta M).
F  [hard] assemble lemma_sign: replace Sign.lean:48 sorry; for α,row with d≤2-α (A3).
Note for u_e near 0: (Z*(u)) map in velocity direction degenerates, but lemma_sign integrates by parts in POSITION, so no issue.

## (c) Other checks
- lemma_sign statement: multiplier bound assumed for all zi zk (no velocity cut); applications must truncate Θ. Fine as a hypothesis.
- No evidence that lemma_sign is false. Zero-offset case proved.
- Effort: G1-G3, C1 are the largest; D1-D3 are cheap now and expensive later.
