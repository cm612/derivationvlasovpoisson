# Step C1: `s` (and `h`) become fields of `Env` (plan only, not carried out)

Line numbers are those of the worktree $S/swp at the time of writing (after the sweeps of S3-S6; S7, S9 still running).
Re-run the two greps at the end before starting.

## 0. Preconditions
1. All sweeps (S3, S5, S6, S7, S9) pass `orch/sweeptest.sh`.
2. No use of `Env.s_eq_score` is left (it becomes FALSE after C1; delete it from Section6/Proofs/VelBridge.lean).  Users now:
   - ChaosF/Section6/Proofs/CandWeight.lean
   - ChaosF/Section6/Proofs/CoarseDispField.lean
   - ChaosF/Section6/Proofs/CurrentStepFinal.lean
   - ChaosF/Section6/Proofs/FrozenMeanConcreteField.lean
   - ChaosF/Section6/Proofs/FrozenSpeed.lean
   - ChaosF/Section6/Proofs/PairCapFast.lean
3. New lemma needed (none exists): `PotData.of_chaos : forall T pad Cf cf, exists C', forall f, ChaosData T pad Cf cf f ->
   PotData T pad C' (fun t z => -Real.log (f t z)) (score f)`.  Ingredients: `gen_score_contDiffOn`, `ChaosData.smooth`,
   the field `free` from `wb_scr_free` (Section3/Proofs/WbScore.lean:116 and its use at :385); the thermal analogue is
   Final/Proofs/ThdE2.lean.  The constant C' depends on (T,pad,Cf,cf) only.
4. `BaseData.mono` / `PotData.mono` in the constant (only `CutoffBound.mono`, Setting/CutoffBound.lean:22, and
   `trt_chaosData_mono`, Final/Proofs/TrjTransfer.lean:21, exist).

## 1. The new structures (ChaosF/Section4/FrameDefs.lean)
Already in the worktree (added by another writer while this plan was made): `public import ChaosF.Gen.Defs` in FrameDefs and the
theorems `Env.Good.base : BaseData ...`, `Env.Good.dens : DensData ...` (from `data`), with base/density copies of Part D lemmas
in ChaosF/Gen/DensBasic*.lean.  This is the groundwork of C1b: consumers move from `hE.data` to `hE.base` / `hE.dens` first,
and then `data : BaseData` replaces `data : ChaosData` (`Good.base := hE.data`).

```
structure Env where
  f : R -> Phase -> R
  phi ...  zeta  beta  T          -- unchanged
  s : R -> Phase -> Pos := score f
  h : R -> Phase -> R := fun t z => -Real.log (f t z)

structure Good (pad Cf cf : R) : Prop where
  data : BaseData E.T pad Cf cf E.f
  pot  : PotData E.T pad Cf E.h E.s      -- extends VelData
  logx : LogLipX E.T Cf E.f
  flow, cut, beta, core                  -- unchanged

theorem Env.Good.vel (hE : E.Good pad Cf cf) : VelData E.T pad Cf E.s := hE.pot.toVelData
```
`vel` is a theorem and not a second field, so every swept proof (`hE.vel`) is unchanged.  One constant `Cf` serves all clauses:
constructions take the maximum of the data constant, C' of `PotData.of_chaos` and C1 of `log_lip_x` / `ThermalData.logLipX'`.
`Env.s` of Gen/EnvVel.lean (abbrev) is deleted; `Env.Good.vel` moves to FrameDefs or stays in EnvVel.

### Recommended staging
- C1a (enough for main_weak): add `s`, `h` to `Env`, add `pot` to `Good`, KEEP `data : ChaosData`, no `logx`.  Touches only
  the files of sections 2-4 below.
- C1b (thermal): `data : BaseData`, add `logx`.  ChaosData does not hold for thermal data (score unbounded), so every consumer of
  `hE.data` must accept `BaseData`: about 2000 `.data` occurrences in Sections 3-9 and about 480 `.toRepulsive`; upstream Part D
  lemmas taking `RepulsiveData` (most used: `markLaw_facts`, `stop_padded`, `reference_clamped_field`, `reference_field_lip`,
  `shell_score_lip`, `tp_score_continuousOn`) need base-data versions (genplan job J3; Gen has `gen_stop_padded`,
  `gen_markLaw_prob`).  Uses of `log_lip_x` become `hE.logx`.  This is a large job of its own, not part of one commit.

## 2. Definitions and node statements (file:line, old -> new)
General rule: `score E.f` -> `E.s`; `scoreSum E.f` -> `scoreSumS E.s E.f`; `centredScore E.f` -> `centredS E.s E.f`;
`pairScore E.f` -> `pairS E.s`; `primitiveP/B E.f` -> `primitivePS/BS E.s E.f` (same for `F.E`, `P.E`).
For the default `s` all old and new forms are equal by `rfl` (Gen/Defs.lean:56-66).

### ChaosF/Section4/FrameDefs.lean
- FrameDefs.lean:185 `work`: `centredScore E.f` -> `centredS E.s E.f`
- FrameDefs.lean:239 `Run.scoreWork`: `pairScore E.f` -> `pairS E.s`

### ChaosF/Section4/StepDefs.lean
- StepDefs.lean:108 `signedWork`: `score E.f` -> `E.s`
- StepDefs.lean:116 `Hform`: `score E.f` -> `E.s`

### ChaosF/Section4/Proofs/TrpDefs.lean
- TrpDefs.lean:29 `trpM`: `score E.f` -> `E.s`

### ChaosF/Section5/MidDefs.lean
- MidDefs.lean:62 `P`: `centredScore E.f` -> `centredS E.s E.f`

### ChaosF/Section6/PredDefs.lean
- PredDefs.lean:113 `coef`: `score F.E.f` -> `F.E.s`

### ChaosF/Section9/LongDefs.lean
- LongDefs.lean:385 `setWork`: `pairScore E.f` -> `pairS E.s`

### ChaosF/Section7/Proofs/PredRegular.lean
- PredRegular.lean:230 `predCoefExt`: `score F.E.f` -> `F.E.s`
- PredRegular.lean:231 `predCoefExt`: `score F.E.f` -> `F.E.s`
- PredRegular.lean:240 `predCoefExt_continuous`: `score F.E.f` -> `F.E.s`

### ChaosF/Section4/Frame.lean
- Frame.lean:122 `mid_step`: `primitiveP E.f` -> `primitivePS E.s E.f`
- Frame.lean:158 `omitted_work`: `scoreSum E.f` -> `scoreSumS E.s E.f`
- Frame.lean:169 `near_work`: `scoreSum E.f` -> `scoreSumS E.s E.f`
- Frame.lean:181 `outer_test`: `scoreSum E.f` -> `scoreSumS E.s E.f`
- Frame.lean:189 `outer_work`: `scoreSum E.f` -> `scoreSumS E.s E.f`

### ChaosF/Section5/MidNodes.lean
- MidNodes.lean:64 `mid_split`: `primitiveP E.f` -> `primitivePS E.s E.f`
- MidNodes.lean:85 `mid_split`: `centredScore E.f` -> `centredS E.s E.f`
- MidNodes.lean:92 `mid_split`: `centredScore E.f` -> `centredS E.s E.f`
- MidNodes.lean:127 `piece_derivatives`: `centredScore E.f` -> `centredS E.s E.f`
- MidNodes.lean:166 `avg_sums`: `primitiveP E.f` -> `primitivePS E.s E.f`
- MidNodes.lean:167 `avg_sums`: `primitiveB E.f` -> `primitiveBS E.s E.f`
- MidNodes.lean:175 `canon_rows`: `primitiveB E.f` -> `primitiveBS E.s E.f`; `primitiveP E.f` -> `primitivePS E.s E.f`
- MidNodes.lean:187 `canon_lists`: `primitiveP E.f` -> `primitivePS E.s E.f`
- MidNodes.lean:188 `canon_lists`: `primitiveB E.f` -> `primitiveBS E.s E.f`
- MidNodes.lean:198 `mid_transport`: `primitiveP E.f` -> `primitivePS E.s E.f`
- MidNodes.lean:199 `mid_transport`: `primitiveP E.f` -> `primitivePS E.s E.f`
- MidNodes.lean:200 `mid_transport`: `primitiveB E.f` -> `primitiveBS E.s E.f`
- MidNodes.lean:416 `mid_endpoint`: `primitiveP E.f` -> `primitivePS E.s E.f`

### ChaosF/Section7/SignedNodes.lean
- SignedNodes.lean:253 `cur_slow`: `score F.E.f` -> `F.E.s`
- SignedNodes.lean:258 `cur_projection`: `centredScore F.E.f` -> `centredS F.E.s F.E.f`
- SignedNodes.lean:259 `cur_projection`: `score F.E.f` -> `F.E.s`

### ChaosF/Section9/OmittedNodes.lean
- OmittedNodes.lean:35 `near_projections`: `centredScore E.f` -> `centredS E.s E.f`; `pairScore E.f` -> `pairS E.s`
- OmittedNodes.lean:76 `inner_pairs`: `pairScore E.f` -> `pairS E.s`


Notes on this list:
- Section4/Proofs/FrameStopRemoved.lean:15,22 (`FrameNearWorkStatement`, `FrameOuterWorkStatement`) and `stop_removed`
  (Section4/Frame.lean) compare with the likelihood rate, so they need the TRUE score.  Keep their `scoreSum E.f`, and obtain the
  two inputs from the general `near_work` / `outer_work` applied to `{E with s := score E.f, h := fun t z => -Real.log (E.f t z)}`
  (`Good` of it: replace `pot` by `PotData.of_chaos`; in the thermal case this is not available: genplan T3, thermal
  `stop_removed`).  The same holds for every other consumer of the likelihood identity (LikRate*, FrameStop*, the Final chain).
- TrpDefs `trpM` and the `*_eq_vel` bridges (Gen/EnvVel, Section5/Proofs/VelBridge, Section6/Proofs/VelBridge,
  Section9/Proofs/LongVelBridge) stay true by `rfl` once the definition has `E.s`; bridges can be kept and removed later.
- `thc_A`, `thdS` (Final/Proofs) are the thermal velocity field itself; unchanged.  Section 3 is stated for `f` (not `Env`):
  `crossJ` (RegularDefs.lean:52), `ScoreBumpsUnif`, `signed_score_bumps*` stay; their `Env` callers go through
  `gen_pot_signed` (Section9/Proofs/LngBLongPot.lean), which after C1 takes `hE.pot` directly.

## 3. Proofs files which restate the node expressions (change with the nodes, mechanically; count of occurrences now)
KEEP the true score in Section4/Proofs/FrameStop* (likelihood comparison); TrpDefs' second occurrence is its bridge.
- ChaosF/Section4/Proofs/FrameStopDeterministic.lean (3)
- ChaosF/Section4/Proofs/FrameStopKernels.lean (1)
- ChaosF/Section4/Proofs/FrameStopPath.lean (6)
- ChaosF/Section4/Proofs/FrameStopRemoved.lean (6)
- ChaosF/Section4/Proofs/TrpDefs.lean (2)
- ChaosF/Section6/Proofs/CurrentBias.lean (1)
- ChaosF/Section6/Proofs/CurrentReceiverSpeed.lean (1)
- ChaosF/Section6/Proofs/VelBridge.lean (1)
- ChaosF/Section7/Proofs/CurCapProjection.lean (2)
- ChaosF/Section7/Proofs/CurCapRoot.lean (1)
- ChaosF/Section7/Proofs/CurProjectionEnv.lean (3)
- ChaosF/Section7/Proofs/CurReceiverFarEvent.lean (1)
- ChaosF/Section7/Proofs/CurShiftFrozenShellCap.lean (1)
- ChaosF/Section7/Proofs/CurShiftWorkPred.lean (1)
- ChaosF/Section7/Proofs/CurSlowRoot.lean (14)
- ChaosF/Section7/Proofs/PredRegular.lean (3)
- ChaosF/Section7/Proofs/PthLargeScore.lean (6)
- ChaosF/Section7/Proofs/PthWorkScore.lean (6)
- ChaosF/Section7/Proofs/PthWorkWeight.lean (1)
- ChaosF/Section7/Proofs/SignedIncrKernelMeasurable.lean (2)
- ChaosF/Section7/Proofs/SignedIncrScoreMeasurable.lean (1)
- ChaosF/Section7/Proofs/SignedIncrScoreSupport.lean (4)
- ChaosF/Section7/Proofs/TasmBase.lean (1)
- ChaosF/Section7/Proofs/TasmMore.lean (1)

S7 and S9 are being swept now; their entries should mostly disappear or remain only where a node statement forces them.

## 4. Constructions of `Env` / `Env.Good`
- `Env` (defaults give the headline case; check that the anonymous constructor still elaborates at FrameStopRemoved.lean:53,
  otherwise use `{ f := f, ... }`): Section4/Proofs/FrameStopRemoved.lean:53; Final/Proofs/TrjTop.lean:127,
  TrjTransfer.lean:55,70, CrwTop.lean:110, FluxFix.lean:33, FluxIntg.lean:47, GclStop.lean:47,62, GclFix.lean:29,
  WeaMain.lean:29.  The weak/thermal headline proofs set `s`, `h` explicitly.
- `Env.Good` (anonymous constructor, must supply `pot`, later `logx`): FrameStopRemoved.lean:54, TrjTransfer.lean:71,
  CrwTop.lean:111, and the `hE` proofs at TrjTop.lean:127, FluxIntg.lean:47.

## 5. Order of the changes (one commit; compile in dependency order with `orch/ensure.py`)
1. Preconditions of section 0 (`PotData.of_chaos`, `mono` lemmas, removal of `s_eq_score` users): may be committed before.
2. Section4/FrameDefs (structures, `work`, `Run.scoreWork`), then Gen/EnvVel (delete the abbrev).
3. Section4/StepDefs, Section4/Proofs/TrpDefs.
4. Section5/MidDefs, Section6/PredDefs, Section7/Proofs/PredRegular (`predCoefExt`), Section9/LongDefs.
5. Node files: Section4/Frame, Section5/MidNodes, Section7/SignedNodes, Section9/OmittedNodes; with each, its files of section 3.
6. Constructions (section 4); then the full build.  `orch/dependents.py` gives the order; FrameDefs has about 2500 dependents,
   so this is one full rebuild.

## Check greps (run in $S/swp/coulomb-below-two-thirds/lean/ChaosF)
```
grep -rnE '\b(centredScore|pairScore|scoreSum|primitiveP|primitiveB|score) +\(?([A-Za-z_]+\.)*E\.f\b' --include=*.lean .
grep -rnw 's_eq_score' --include=*.lean .
```
