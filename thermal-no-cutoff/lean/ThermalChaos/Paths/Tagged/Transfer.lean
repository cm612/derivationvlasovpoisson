module
public import ThermalChaos.Paths.Tagged.Crossing
public import ThermalChaos.Paths.Encounters.Moments
public import ThermalChaos.Stop.Transfer
public import ThermalChaos.Stop.Moments
public import ThermalChaos.Stop.Maxwell
public import ThermalChaos.Chaos.Defs
public import ThermalChaos.Infra.Flow.Probability

/-! Transfer estimate for the encounter speed (plan lemmas `tt_decomp`, `tt_J0`, `tt_Jpos`; TeX L881-886, T7b).
`tt_decomp`: the mean is subtracted on the true law, `∫_G ofReal Y(Z(t)) ≤ ofReal(E_Q Y) + ∫_G ofReal|Y(Z(t)) - E_Q Y|`,
with `μ(G) ≤ 1`.  Helpers carry the prefix `tt_`/`tg_`. -/

@[expose] public section
namespace ThermalChaos.PathsProofs
open ThermalChaos MeasureTheory Set ProbabilityTheory
open scoped ENNReal

/-- Mean subtraction on the true law (plan lemma `tt_decomp`). -/
theorem tt_decomp (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (ρ : Position g → ℝ) (heq : Equilibrium g s β Cρ ρ) (N : ℕ) (hN : 2 ≤ N) (A T M : ℝ)
    (t b : ℝ) :
    ∫⁻ Z in commonLevel g s a ρ A T N M, ENNReal.ofReal (encounterSpeed g b (liveFlow g s t Z))
        ∂initialLaw g β ρ N ≤
      ENNReal.ofReal (∫ Z, encounterSpeed g b Z ∂initialLaw g β ρ N) +
      ∫⁻ Z in commonLevel g s a ρ A T N M, ENNReal.ofReal
        |encounterSpeed g b (liveFlow g s t Z) - ∫ Z', encounterSpeed g b Z' ∂initialLaw g β ρ N|
        ∂initialLaw g β ρ N := by
  set c := ∫ Z', encounterSpeed g b Z' ∂initialLaw g β ρ N with hc
  have hpt : ∀ Z : Config g N, ENNReal.ofReal (encounterSpeed g b (liveFlow g s t Z)) ≤
      ENNReal.ofReal c + ENNReal.ofReal |encounterSpeed g b (liveFlow g s t Z) - c| := by
    intro Z
    have habs : encounterSpeed g b (liveFlow g s t Z) - c ≤
        |encounterSpeed g b (liveFlow g s t Z) - c| := le_abs_self _
    have hle : encounterSpeed g b (liveFlow g s t Z) ≤
        c + |encounterSpeed g b (liveFlow g s t Z) - c| := by linarith
    exact le_trans (ENNReal.ofReal_le_ofReal hle) ENNReal.ofReal_add_le
  have hprob : IsProbabilityMeasure (initialLaw g β ρ N) := by
    have hph : IsProbabilityMeasure (phaseLaw g β ρ) :=
      FlowProofs.fe_phase_probability g hg s β Cρ hβ hCρ ρ heq
    unfold initialLaw
    infer_instance
  calc ∫⁻ Z in commonLevel g s a ρ A T N M, ENNReal.ofReal (encounterSpeed g b (liveFlow g s t Z))
        ∂initialLaw g β ρ N
      ≤ ∫⁻ Z in commonLevel g s a ρ A T N M, (ENNReal.ofReal c + ENNReal.ofReal
          |encounterSpeed g b (liveFlow g s t Z) - c|) ∂initialLaw g β ρ N := lintegral_mono (fun Z => hpt Z)
    _ = ENNReal.ofReal c * initialLaw g β ρ N (commonLevel g s a ρ A T N M) +
          ∫⁻ Z in commonLevel g s a ρ A T N M, ENNReal.ofReal
            |encounterSpeed g b (liveFlow g s t Z) - c| ∂initialLaw g β ρ N := by
        rw [lintegral_add_left measurable_const, setLIntegral_const]
    _ ≤ ENNReal.ofReal c + ∫⁻ Z in commonLevel g s a ρ A T N M, ENNReal.ofReal
            |encounterSpeed g b (liveFlow g s t Z) - c| ∂initialLaw g β ρ N := by
        gcongr
        · exact mul_le_of_le_one_right' prob_le_one

end ThermalChaos.PathsProofs
