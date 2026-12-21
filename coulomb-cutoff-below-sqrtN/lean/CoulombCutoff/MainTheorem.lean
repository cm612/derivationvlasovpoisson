module

public import CoulombCutoff.Main
public import CoulombCutoff.Short.S4Average.Assembly
public import CoulombCutoff.Short.S2Log.Assembly
public import CoulombCutoff.Setting.DatumExample
public import CoulombCutoff.Infra.VP.NonVacuity
public import CoulombCutoff.Infra.Flow.Existence

/-!
# Statement layer: the main theorems

States `shortMainStatement_holds : ShortMainStatement` (rev4 Theorem 1, A.S1.1), proved from the
fixed-time estimate (`fixed_time_of_averaging`, A.S4.23) by `main_of_fixedTime` (A.S2.16), and
`shortMainNonVacuity_holds`. The scoped rev4 audit checks that neither declaration depends on
unfinished proofs.
-/

@[expose] public section

namespace CoulombCutoff

/-- rev4 Theorem 1 (`theo:main`; A.S1.1): `main_of_fixedTime` applied to
`fixed_time_of_averaging`. -/
theorem shortMainStatement_holds : ShortMainStatement :=
  main_of_fixedTime fixed_time_of_averaging

/-- Non-vacuity of Theorem 1 (A.I5.5, A.I1.1). -/
theorem shortMainNonVacuity_holds : ShortMainNonVacuity := by
  refine ⟨exists_isShortDatum, fun ω hω c M B fin hfin => ?_, fun ω hω N hN => ?_⟩
  · have hω' : ω = 1 ∨ ω = -1 := by simpa using hω
    exact exists_vpSolution_of_isShortDatum hω' c M B fin hfin
  · have hε : 0 < shortCutoff N := shortCutoff_pos (by omega)
    obtain ⟨C₀, hC₀, hK⟩ := isCutoffKernel_maxCutoffKernel_of_pos (ω := ω) hε
    exact exists_particleFlow hε hC₀ hK

end CoulombCutoff
