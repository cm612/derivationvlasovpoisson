# Section 7 sweep: done (score -> general velocity field s)

Worktree: $S/swp/coulomb-below-two-thirds/lean

## Changed files (ChaosF/Section7/Proofs unless noted)
Mechanical and light group (sweep test PASS unless noted):
- CurCapProjection, CurCapRoot, CurReceiverFarEvent (no s_eq_score; uses hE.vel), CurShiftFrozenShellCap, CurShiftWorkPred, CurSlowRoot
- PredRegular (imports EnvVel, DensBasic; predCoefExt_eq uses coef_eq_vel)
- PthLargeScore, PthWorkScore, PthWorkWeight
- SignedIncrKernelMeasurable, SignedIncrScoreMeasurable, SignedIncrScoreSupport
- TasmBase, TasmMore, OutImpModulus (PASS)
- OutFarSpeed (BaseData field bound, no score; sweep test FAIL only "Unknown constant ChaosF.Env.s": file does not import Env, so the test is inapplicable; compiles)
- CurProjectionPaths: converted (see below); sweep FAIL only "Unknown constant ChaosF.Env.s" (no Env import; inapplicable); compiles
- CurProjectionEnv: converted; sweep PASS
- ChaosF/Section7/SignedNodes.lean: cur_projection proof only (statement unchanged, still centredScore/score; compiles)

Not mine in this worktree (git diff shows them modified; not in my record): ArrVisitBallMean, ArrVisitGrid, ArrVisitMean, OutLongGrid, Section7/ArrayNodes, Section7/OuterNodes.

Zero-change files of the 78-list verified (compile; sweep test applicable only where Env is imported).

## New files
- ChaosF/Section7/Proofs/VelBridge.lean: Pred.coef_fun_eq_vel (bridge from Section6 Pred.coef_eq_vel)
- ChaosF/Section7/Proofs/CurForceDens.lean: fd_cur_forceMean_bound (DensData version of the forceMean bound)
- ChaosF/Gen/VelMeanR2.lean: vmr_velMean_norm_le, ||velMean s f K t y|| <= 16 pi C Cs I D R^2 (I = int exp(-c|v|))

## CurProjectionPaths and constants
- New statement: DensData hf, VelData hs, centredS s f K, s t; bound q N^2 (3(|Cs| D0 + W0) R^2) H,
  D0 = 2 pi B (|C| I), W0 = 16 pi (C Cs I) B.
- CurProjectionEnv: A0 = 3(|Cf| D0 + W0) with C = Cs = Cf, c = cf. The constant enters cur_projection_scale and
  then only through the existential constant of cur_projection (SignedNodes); absorbed.

## Places outside Section7/Proofs where `score` remains in a definition or statement
- ChaosF/Section6/PredDefs.lean:112: Pred.coef defined with score E.f (bridged by Pred.coef_eq_vel)
- ChaosF/Section5/MidDefs.lean: Piece.P uses centredScore E.f (bridged by Piece.P_eq_vel)
- ChaosF/Section7/SignedNodes.lean:253: cur_slow statement uses score F.E.f
- ChaosF/Section7/SignedNodes.lean:258-259: cur_projection statement uses centredScore F.E.f and score F.E.f

## Main tree (cc50654d..HEAD), Section7/Proofs files with score uses not yet converted (not converted here)
- TasmMore.lean:116-118: field_score_derivatives and score F.E.f in a linarith (score use)
- OutImpModulus.lean:43: field_score_derivatives (score bound from ChaosData); converted in the worktree
- ChaosData hypotheses (score bounds included, no direct score term): ArrRepeatKernel, ArrRepeatOccupation,
  ArrRepeatShell, ArrVisitBallMean, OutContactGrid, OutImpMoment, OutODrow, OutOPastMean, OutORepeatMean, PincFullFlowJets
- MatrixSumDense.lean:26 is a comment only.
