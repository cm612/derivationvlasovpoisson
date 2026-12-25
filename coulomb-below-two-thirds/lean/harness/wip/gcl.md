# GCL: general (BaseData / class) statements, status

Worktree: $S/swp/coulomb-below-two-thirds/lean, files ChaosF/Final/Proofs/Gcl*.lean. Compile: swc.sh.
Axiom check ($S/gcl/AxCheck.lean, run by $S/gcl/axc.sh): gcl_transfer, gcl_fix, gcl_int, gcl_far depend on [propext, Classical.choice, Quot.sound] only.

| # | statement (Lean name) | file | status | hypotheses (beyond the names) |
|---|---|---|---|---|
| 1 | `gcl_likelihood_transfer` | GclTrans | done | `BaseData T pad C c f`, `Cutoff ζ`, `0<ε`, `0<H`, `1≤N`, `t∈Icc 0 T`, `A`; K = coreForce ζ ε |
| 1 | `gcl_stop_facts` (thc_tr_stop) | GclTrans | done | as above (measurability, range, ≤H before stop, =H at stop) |
| 1 | helpers `gcl_tr_slice_cont`, `gcl_tr_cont`, `gcl_tr_pd_meas`, `gcl_tr_meas`, `gcl_tr_density_bound` | GclTrans | done | BaseData |
| 1* | `gcl_likelihood_derivative` (thc_likelihood_derivative) | GclLik | done | BaseData, Cutoff, 0<ε, 1≤N |
| 2 | `gcl_tested_prob` | GclTested | done | `∀ E : Env, BaseData E.T pad Cf cf E.f → Cutoff E.ζ → BetaRange E.β → ∀ N ≥ N₀, 2≤N → ∀ Q, Tested E a mt Q → productLaw E.f 0 N {…} ≤ exp(-(a-B-1/2)p)`; B>0, B+1≤a |
| 3 | `gcl_StopProp ζ T Cls` (def) | GclStop | done | ∃ C c > 0, ∃ N₀, ∀ β, BetaRange β → ∀ f, Cls f → ∀ N ≥ N₀, 2≤N → productLaw f 0 N (likelihoodBad ζ β T C f) ≤ exp(-c p) |
| 3 | `gcl_transfer` (general trt_transfer) | GclStop | done | `Cutoff ζ`, `BetaRange β`, `hCls : ∀ f, Cls f → BaseData T pad Cf cf f`, `gcl_StopProp ζ T Cls`. Reference flow and CutoffBound dropped (not used by the proof; the Tested quantifier over φ is kept) |
| 4 | `gcl_bad_prob` (flf_bad_prob) | GclFix | done | as gcl_transfer; φ := identity |
| 4 | `gcl_good` (flf_good) | GclFix | done | `Cutoff ζ`, BaseData for each f |
| 4 | `gcl_fix` (general flf_fix) | GclFix | done | `gcl_StopProp ζ T Cls`, `hCls`; conclusion `flx_FixG ζ β T Cls` |
| 5 | `gcl_NearStmt ζ β T Cls a` (def) | GclInt | done (definition) | ∃ C>0, ∃ mt N₀, ∀ E : Env, Cls E.f → E.ζ=ζ → E.β=β → E.T=T → ∀ N≥N₀, 2≤N → Tested E a mt (near integral ≤ C N N^{-1/3}) |
| 5 | `gcl_FarStmt ζ β T Cls a` (def) | GclInt | done (definition) | same shape, far integral |
| 5 | `gcl_int` (general fli_int) | GclInt | done | `0<T`, `Cutoff ζ`, `BetaRange β`, `hCls`, `gcl_StopProp`, `∀ a>0, gcl_NearStmt`, `∀ a>0, gcl_FarStmt`; conclusion `flx_IntG ζ β T Cls` |
| 5 | `fli_gap_le` | FluxIntgA | adapted | now takes `BaseData` (was ChaosData); fli_int caller passes `hfC.toBaseData` |
| 6 | `gcl_far` (general trj_far / trw_far) | GclFar | done (proved) | `Cutoff ζ`, `BetaRange β`, `hCls : ∀ f, Cls f → BaseData T pad Cf cf f`, `0<a`; conclusion `gcl_FarStmt ζ β T Cls a`. No score bound used; velocity input from gcl_speed_tail via lga_time |
| 6 | trj_near inputs | (survey) | not done | see report: trj_near needs E.Good for hsmall (TrjSmallStmt), hrun (FrameRunExistsStatement), contact_lists_proof, and hE.data/beta/cut in TrjNear/TrjNearC |
| 7 | `gcl_density_bound`, `gcl_density_continuous`, `gcl_weight_density_bound`, `gcl_weight_integrable`, `gcl_weight_moment`, `gcl_speed_moment`, `gcl_stop_padded`, `gcl_oneLaw_finite` | GclSpeed | done | DensData (copies of RepulsiveChaos StepRest/Shapes lemmas, density clauses only) |
| 7 | `gcl_speed_tail` (speed_tail_proof, BaseData) | GclSpeed | done | `∀ f, BaseData T pad Cf cf f`, same conclusion as speed_tail_proof |
| 7 | `lga_time` | TrjLgA | converted | BaseData; uses gcl_speed_tail and gen_markLaw_prob; lga_kernel takes hf directly |
| 7 | `trj_large` | TrjLarge | caller adapted only | statement still over E.Good (TrjLargeStmt); calls lga_time with hE.data.toBaseData |

Old statements, unchanged, compile: flf_fix (FluxFix), fli_int (FluxIntg), trw_far (TrjWire), trt_transfer (TrjTransfer), fin_main_result_of (FinMain).
Callers adapted: FluxFixA (flf_good uses hf.toBaseData at the trf_centred/trf_abs calls), FluxIntg (hfC.toBaseData), TrjFarTop (hdata.toBaseData at lga_time users).
Not done: (6) gcl_NearStmt proof (trj_near inputs), (7b) TrjLarge statement over BaseData.
