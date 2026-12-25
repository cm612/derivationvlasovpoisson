# Trajectory and fin_main chain: ChaosData -> BaseData (status)

Worktree: $S/swp/coulomb-below-two-thirds/lean (only Final/Proofs/ files touched; Section*/ untouched).
Overlay for compiles: $S/tbout (symlinks to the main-tree build for untouched modules), script $S/tbc.sh, chain check $S/orch/chain.sh.
Full chain of 52 Trj*/Fin* modules (order in $S/orch/trjorder.txt) compiles with exit 0 after the changes.

## 1. Use of ChaosData in the chain (table)

Score needed = uses `field_score_derivatives` / `score` bound (zero order or the score itself).

| module | ChaosData use | score needed | replacement |
|---|---|---|---|
| TbaA (new) | - | - | `tba_density_bounds` (DensData, copy of repulsive_density_bounds), `tba_field_lipschitz` (BaseData, E-part of the bound, field_derivatives 1), `tba_spatial_{nonneg,le,integrable,measurable}`, `tba_markLaw_facts` (gen_markLaw_prob), `tba_integrable_rho_coul`, `tba_phaseLaw_{integral,mean}`, `tba_xt_marg` |
| TrjFarI1 (tri_*) | `hf.field_score_derivatives 0` for `E` only; `repulsive_density_bounds`, `repulsive_field_lipschitz` | no (E bound only) | `field_derivatives`; `tba_density_bounds hf.toDensData`; `tba_field_lipschitz hf` |
| TrjFarE/E1/B/B0/C/G/H/I | `markLaw_facts`, `spatial_*`, `dens_contDiff`, `integrable_rho_coul`, `xt_marg`, `phaseLaw_mean` (RepulsiveChaos, density only) | no | `tba_*` on `hf.toDensData`; `gen_dens_contDiff` |
| TrjLgA1 (lga_*) | `markLaw_facts`, density (`lga_dens`) | no | `tba_markLaw_facts hf.toDensData` |
| TrjLgA | calls `speed_tail_proof` (Section4, ChaosData) | YES via speed_tail_proof | kept ChaosData; calls `lga_kernel hf.toBaseData` |
| TrjWeight (tw_weight), TrjPair (trj_pair_weight) | density only | no | BaseData statements |
| TrjTopB1 (trt_E_cont, trt_dev, ...) | `reference_clamped_field`, `reference_field_lip` (ll_E_lip) | no | `thd_fl_clamped_field (FlowData.of_base hf)`; `tba_field_lipschitz` |
| TrjTop (trt_gron_det_cut etc.) | calls converted lemmas | depends on hstop | statements kept ChaosData (see blockers) |
| TrjTransfer (trt_transfer, trt_chaosData_mono) | `hstop : fin_stop_prop` (ChaosData) | YES (through fin_stop_prop) | kept ChaosData |
| TrjFarTop, TrjWire | `hE.data` (Env.Good, ChaosData); calls with `hdata.toBaseData` | depends on Section4 | kept ChaosData |
| FinDens (fin_dens_chaos) | `smooth`, positivity, probability | no | BaseData (`hf.smooth` is a BaseData field) |
| FinTail (fin_rate_bound, fin_lik_bound) | `field_score_derivatives 0` for `score` (`hsc`) and `E` (`hE`) | YES (score, order 0) | kept ChaosData (blocker 1) |
| FinMain (fin_main_general, fin_main_result_of, fin_stop_prop) | via FinTail, ChaosData in statements | YES | kept ChaosData; `fin_dens_chaos hf.toBaseData` |

Already BaseData-ready in Gen (no change needed): `gen_markLaw_prob`, `gen_dens_contDiff`, `gen_dens_bounds`, `gen_dens_le_slice`.
Thermal flow library (ChaosF/Final/Proofs/ThdH1,H2,H4,ThdA,ThdG1,ThdDefs copied from main; compile): `FlowData.of_base`, `thd_fl_clamped_field`, `thd_fl_referenceFlow_base` (ThdH2:225), `thd_fl_*` (H4).

## 2. Converted and compiled (BaseData hypotheses)

TbaA, TrjFarI1, TrjFarB0, TrjFarG, TrjFarE1, TrjFarE, TrjFarB, TrjFarC, TrjFarH, TrjFarI, TrjLgA1, TrjWeight, TrjPair, TrjTopB1, FinDens.
Adapted call sites only (statement still ChaosData): TrjLgA, TrjTop, TrjFarTop, TrjTransfer, FinMain.
All 52 chain modules compile (exit 0). No sorry/axiom/native_decide/set_option added. TrjPair is 456 lines (455 before; pre-existing violation of the 450 rule). TrjFarE is 439.

## 3. Blockers (not changed, exact statements)

B1. Likelihood rate (score bound), FinTail.lean L67:
    `fin_rate_bound (hf : ChaosData T pad Cd cd f) (hN : 1 ≤ N) (hC₁ : 0 ≤ C₁) (hK : ∀ x, ‖K x‖ ≤ C₁ * N^2) (ht : t ∈ paddedWindow T pad) (Z : Config N) : |General.likelihoodRate K f t Z| ≤ N * (Cd * (C₁ * N^2 + Cd))`.
    Proof uses `‖score f t z‖ ≤ Cd` pointwise (hsc, from field_score_derivatives 0) and `‖E f t x‖ ≤ Cd`.
    For BaseData this is false in general: `ThermalData` only gives `‖score f t z - γ • z.2‖ ≤ C`, hence `‖score f t z‖ ≤ C + |γ| ‖z.2‖` (unbounded in v).
    Consequences: fin_lik_bound (FinTail L110), fin_main_general (FinMain L19), fin_main_result_of (L199), fin_stop_prop (FinMain L192, a hypothesis on ChaosData f), trt_transfer (TrjTransfer, uses hstop).
    What is needed: a likelihood-rate bound with the weight `1 + ‖z.2‖` (speed tail, exponential density tails) or an integration by parts in v
    (`score_velocity_cancel`, RepulsiveChaos Likelihood/Identity) so that the score enters only through `∫ f score = -∫ ∇_v f`. Not done here.

B2. speed tail (Section4/Proofs/SpeedTail.lean L11), exact statement:
    `speed_tail_proof (T pad Cf cf a : ℝ) (ha : 0 < a) : ∃ C, 0 < C ∧ ∃ N₀, ∀ f, ChaosData T pad Cf cf f → ∀ N, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Icc 0 T, ∃ G, SampleGood a 1 (productLaw f t N) G ∧ ∀ Z ∈ G, ∑ i ∈ filter (logScale N^2 < ‖(Z i).2‖), (1 + ‖(Z i).2‖) ≤ C * likelihoodScale N`.
    It is ChaosData in Section4 (not my area) and uses `RepulsiveChaos.StepRest.speed_tail_moment hf.toRepulsive` (Step/Rest/SpeedTailProduct.lean, RepulsiveData), `oneLaw_finite`, `stop_padded`.
    The speed tail itself has exponential tails for both classes (task remark), so a BaseData copy is expected to go through once the RepulsiveData lemmas of Step/Rest are copied (not done: deeper chain).
    Blocks TrjLgA.lga_time (ChaosData), hence TrjLgA, TrjLarge, TrjTopA-level callers.

B3. Env.Good (Section4/FrameDefs.lean L38): `structure Good (pad Cf cf) where data : ChaosData E.T pad Cf cf E.f; flow : ReferenceFlow ...; cut; beta; core`.
    All top statements of the chain (TrjDefs: TrjSmallStmt, TrjLargeStmt, TrjFarStmt, TrjNearStmt, FrameInnerListsStatement; TrjWire.trw_main, TrjTop) quantify over `E : Env, E.Good`.
    The Section4 lemmas behind them (run_exists, inner_lists, Tested, Run.Valid, free_ball_mass (FreeFlightMass L14, ChaosData), trp_* (TrpBoundsK2), frame_score_sub (FrameStopKernels L55)) use ChaosData and the score (77 uses of field_score_derivatives/toRepulsive in Section4).
    So the Env-based chain cannot become BaseData without the Section4 sweep (Env.Good with data : BaseData and VelData as in sweep.md). Not done (Section4 is another writer's area).

B4. Top statement: `main_trajectories`/`trw_main` (TrjWire L26) and `fin_main_general` (FinMain L19) keep ChaosData. Changing them needs B1 and B2/B3; changing only the hypothesis type would give a weaker or unprovable statement, so not done.

B5. What is already BaseData-compatible for the top: TrajectoryConclusion (Setting/Law.lean L87) needs ReferenceFlow existence for thermal data: `thd_fl_referenceFlow_base` (ThdH2 L225) and `thd_fl_referenceFlow_thermal` (L229) exist.

## 4. Callers needing adaptation (not edited)

Changed declarations (BaseData hypothesis): list in $S/orch/conv_names.txt (46 names; fin_dens_chaos, lga_*, trf_*, trh_row, tri_*, trj_pair_weight, trt_E_cont, trt_dev_one, trt_gron_det_cut, tw_weight, trfE_marg, trfM_measurable).
Callers outside the converted set; each needs `hf.toBaseData` (ChaosData.toBaseData) at the shown argument:
- Final/Proofs/CltWeak.lean:54 `fin_dens_chaos hf h0mem`
- Final/Proofs/FluxEqA.lean:92 `fin_dens_chaos hf (flx_h0 hf)`
- Final/Proofs/FluxF6B.lean:40, :60 `fin_dens_chaos hf ...`
- Final/Proofs/FluxFixA.lean:180, :181 `trf_centred`, `trf_abs` (first hypothesis)
- Final/Proofs/FluxIntg.lean:85 `fin_dens_chaos hf hmem0`
- Final/Proofs/FluxIntgA.lean:67 `trt_E_cont hf hT ...`
- Final/Proofs/FluxLoc.lean:191, :199, :428 `fin_dens_chaos hf h0`
- Final/Proofs/SmcC.lean:24 `fin_dens_chaos hf (t := 0) ...`
- Final/Proofs/TagCore.lean:180 `fin_dens_chaos hf (show ...)`
- Final/Proofs/WeaInt4.lean: comments only.
Final/Statement.lean, Further.lean, Extras.lean: checked, no reference to a changed name; the top statements are unchanged, so no adaptation is needed there yet.
