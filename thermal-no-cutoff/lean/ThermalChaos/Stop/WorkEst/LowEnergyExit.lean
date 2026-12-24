module
public import ThermalChaos.Stop.WorkEst.WorkEstimate
public import ThermalChaos.Stop.WorkEst.LowEnergy
public import ThermalChaos.Stop.Shared.ExitMarkov
public import ThermalChaos.Stop.Shared.Arithmetic

/-! Step C: `lowEnergy_exit_proof` (frozen statement `lowEnergy_exit`, `Stop/Work.lean`).
Markov/Tonelli for exits (`exit_markov_of`), the deterministic work bound on the low-energy exit
(`lowEnergy_work_proof`, whose `N₀` is uniform in `ρ`), and `work_estimate_proof`. -/

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem lowEnergy_exit_proof (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ T : ℝ, 0 ≤ T → ∀ ρ : Position g → ℝ,
      Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M : ℝ, 1 ≤ M →
        initialLaw g β ρ N (exitEvent g s a ρ M A T N (fun _ Y => LowEnergy g s Y)) ≤
          ENNReal.ofReal (timeWeight C M A T / N) := by
  obtain ⟨C₁, hC₁, N₁, hw⟩ := work_estimate_proof g hg s β Cρ a hβ hCρ hrow A hA
  obtain ⟨N₂, hlw⟩ := lowEnergy_work_proof g hg s a
  refine ⟨C₁, hC₁, max N₁ N₂, fun T hT ρ heq N hN hN2 M hM => ?_⟩
  have ha : 0 < a := hrow.1
  have ha' : a < 1/16 := hrow.2.1
  have h1 := exit_markov_of g hg s β Cρ a hCρ hβ ha ha' ρ heq N hN2 M A T hA
    (fun _ => workDensity g s)
    ((workDensity_measurable g hg s N).comp measurable_snd)
    (exitEvent g s a ρ M A T N (fun _ Y => LowEnergy g s Y)) 1
    ((stopTime_facts g hg s Cρ a hCρ ha ha' ρ heq.density N hN2 A hA).2.2.2.1 M)
    (fun Z hZ => by
      obtain ⟨t, h0, hT', hτ, hI⟩ := hlw ρ N (le_trans (le_max_right _ _) hN) hN2 M A T Z hZ
      exact ⟨t, h0, hT', hτ.ge, hI⟩)
  have h2 := hw T hT ρ heq N (le_trans (le_max_left _ _) hN) hN2 M hM
  rw [one_mul] at h1
  refine h1.trans (h2.trans (le_of_eq ?_))
  congr 1
  rw [mul_assoc, N2q3 N hN2, div_eq_mul_inv]

end ThermalChaos.StopProofs
