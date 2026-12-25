# Thermal closing terms, bridge test, and the Section 4 inputs

## 1. Bridge test (scratch, outside the tree)

Scratch sources: `$S/brtsrc/ChaosF/Final/BrtStatement.lean` and `$S/brtsrc/ChaosF/Final/BrtFurther.lean`
(`$S` = `/tmp/claude-0/s/147997387005/scratchpad`). Compiled by `$S/orch/brt.sh ChaosF/Final/BrtStatement` and
`$S/orch/brt.sh ChaosF/Final/BrtFurther` into `$S/brtout`; `$S/brtout/ChaosF` is a symlink overlay onto `$S/swout`
(no copies). Both compile with no errors and no sorry. Axioms of `ChaosF.main_thermal`, `ChaosF.main_thermal_further`,
`ChaosF.main_thermal_clt` (scratch): [propext, Classical.choice, Quot.sound].

Frozen conclusions are unchanged. Only hypotheses were added to the scratch theorems.

### main_thermal (Statement.lean, scratch BrtStatement)
Extra hypotheses: `(hW : ThcWork ζ γ T pad C₀ c₀)`, `(hsmall : ∀ a, 0 < a → ChaosF.Proofs.gcl_SmallStmt ζ β T (ThermalData γ T pad C₀ c₀) a)`,
`(hnear : ∀ a, 0 < a → ChaosF.Proofs.gcl_NearStmt ζ β T (ThermalData γ T pad C₀ c₀) a)`.
Closing term (works):
```
ChaosF.Proofs.thf_main_thermal ζ hζ β hβ γ T pad C₀ c₀ hγ hT hpad hC hc hW hsmall hnear
```

### main_thermal_further (Further.lean, scratch BrtFurther)
Extra hypotheses: `(hW : ChaosF.Proofs.ThcWork ζ γ T pad C₀ c₀)`,
`(hWP : ∀ Cs, 0 < Cs → ChaosF.Proofs.WorkPotG ζ β T pad (fun f => ThermalData γ T pad C₀ c₀ f) Cs)`,
`(hnear : ∀ a, 0 < a → ChaosF.Proofs.gcl_NearStmt ζ β T (fun f => ThermalData γ T pad C₀ c₀ f) a)`.
Closing term (works; the signed clause is accepted by definitional unfolding of `thg_SignedFluxConclusion`):
```
ChaosF.Proofs.thg_main_thermal_further ζ hζ β hβ γ T pad C₀ c₀ K₀ hγ hT hpad hC hc hK₀ hW hWP hnear
```

### main_thermal_clt (Further.lean, scratch BrtFurther)
Extra hypotheses: `(hT : 0 < T)`,
`(hWP : ∀ p, 0 < p → p ≤ pad → ∀ Cs, 0 < Cs → WorkPotG ζ β T p (fun f => ThermalData γ T p C₀ c₀ f) Cs)`.
Closing term (works, same pattern as `main_clt`; `he` is the `adj_WeakTest = WeakTest` equality):
```
have he : ChaosF.Proofs.adj_WeakTest = WeakTest := by
  funext T pad K φ
  exact propext ⟨fun h => { h with }, fun h => { h with }⟩
have h := ChaosF.Proofs.thg_main_thermal_clt ζ hζ β hβ γ T pad C₀ c₀ hT hWP f hf hf'
unfold ChaosF.Proofs.clt_Conclusion ChaosF.Proofs.adj_AdjointSolution at h
rw [he] at h
exact h
```

### Imports for the real files
Statement side: `public import ChaosF.Final.Proofs.ThfD` (added to Statement.lean; ThfD does not import Final.Statement).
Further side: `ChaosF.Final.Proofs.ThgB`, `ChaosF.Final.Proofs.ThgC`, `ChaosF.Final.Proofs.ThgD`, `ChaosF.Final.ExtrasDefs`.
Must not import `Final.Extras`, `Final.Proofs.SmcStmt` (both import Final/Statement, which clashes with the copy),
and `TheExample`, `ExaFinal` were dropped in the scratch (not needed by the thermal statements).

In the scratch Further, `main_example`, `main_tagged_core`, `main_smooth_core`, `main_signed_flux`, `main_clt` were removed
(they need Extras: `main_weak`, `main_flux`). The thermal definitions (`SignedFluxConclusion`, `CltConclusion`,
`ExtraRegularity`, `AdjointSolution`, `CbFour`) are unchanged.

The scratch Statement and the scratch Further are the only places where `ChaosF.main_thermal` etc. are re-declared;
they are not in the tree.

## 2. Master reduction (ThgE, compiled, axioms standard)

`ChaosF.Proofs.thg_all_inputs` in `ChaosF/Final/Proofs/ThgE.lean` (file in the worktree; 0 errors, no sorry).
Hypotheses: `hζ`, `hχ`, `hβ`, positivity of γ, T, pad, C₀, c₀, K₀; `hN`, `hO` for all `p ∈ (0, pad]`, `Cs > 0`
(`gwk_Near`, `gwk_Outer` for the class `ThermalData ∧ ∃ h, PotData T p Cs h s`); `hnear`, `hsmall` at `pad`.
Conclusion: ThcWork at pad, WorkPotG for all windows and all Cs, `thf_main_thermal` conclusion,
`thg_main_thermal_further` conclusion (with `thg_SignedFluxConclusion`), and the `thg_main_thermal_clt` conclusion
(`clt_Conclusion` for every ThermalData with `adj_ExtraRegularity`).
The potential of ThcWork is `pts_pot_of_thermal` with `Cs₀ = pts_C (C₀ + |γ|) C₀`, which depends only on γ and C₀.
The same Cs₀ serves all windows.

## 3. Where hN, hO, hnear, hsmall come from (Section 4 and Final/Proofs)

Current status: the Section 4 theorems are stated for `Env`, whose `Good` predicate still carries `ChaosData`.

- hN (gwk_Near for the thermal class): from `S4.near_work` (`Section4/Frame.lean` line 167, `near_work`), which gives
  `∀ E : Env, E.Good pad Cf cf → ...` with the `Tested` conclusion. Once `Env.Good` is stated with `BaseData` and
  `PotData` (instead of `ChaosData`), the `Good` antecedent of `gwk_Near` (ReferenceFlow, BetaRange, E.ζ = ζ, E.T = T,
  Cutoff) matches. Still mentioning ChaosData: `Env.Good.data : ChaosData E.T pad Cf cf E.f` (FrameDefs.lean line 40
  region) and the Section 4 proof inputs `run_exists`, `step_comparison`, `mid_step`, `fine_work`, `omitted_work`
  (Section 9, `Frame.lean` ~line 175 onward): not checked whether these use ChaosData or the true score.
- hO (gwk_Outer): from `S4.outer_work` (`Frame.lean` line 185). Same `Env.Good` issue. The `outer_test` input,
  `frame_outer_test_proof`, is the same class.
- hnear (gcl_NearStmt for ThermalData): from `trj_near` (`Final/Proofs/TrjNear.lean` line 99), which needs
  `hsmall : ∀ a' > 0, TrjSmallStmt ζ T pad Cf cf a'` and `hrun : FrameRunExistsStatement`. The thermal class is
  converted (Task A: `hE.dens`, `hE.base`) but `TrjNearStmtZ` and `FrameRunExistsStatement` are still stated on
  `Env.Good`/ChaosData: they will need the `BaseData`/`PotData` restatement.
- hsmall (gcl_SmallStmt for ThermalData): from `trj_small` (`Final/Proofs/TrjSmall.lean` line 46), which needs
  `hrun : FrameRunExistsStatement` and `hlists : FrameInnerListsStatement`. The same two statements are still on ChaosData.

Hypotheses that still mention ChaosData or the true score (to be removed for the final statement):
- `Env.Good.data` (ChaosData);
- `FrameRunExistsStatement`, `FrameInnerListsStatement`, `TrjSmallStmt`, `TrjNearStmtZ`: not inspected in detail;
  they are the places where ChaosData or the true score may enter;
- `scoreSum E.f` in the `Tested` conclusions of `near_work` and `outer_work` (apparently the true score of `E.f`; not verified in the proofs), which is the
  quantity that `thc_A` replaces in the thermal class (`ThcWork` uses `scoreSumS (thc_A γ f)`), so the conversion
  of `near_work` into `gwk_Near` needs the thermal score variant (`scoreSumS`) in `Tested`.

The Section 4 statements themselves (`near_work`, `outer_work`, `trj_near`, `trj_small`) were read; their proofs
(`frame_near_work_proof`, `frame_outer_work_proof`, ...) were not read in this step.
