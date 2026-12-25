module

public import ChaosF.Final.Proofs.SmcXLocB

/-! # Part F, `main_smooth_core` by coupling: `smc_F5` for the core-type forces (step 2 of the flux chain).

`smc_F5` is `SmcStmt.smc_F5` with the hypothesis `hζ : Cutoff ζ` added: the flow kernel of the force (needed for the
translation invariance) is obtained from `smc_Core` through `smc_flowKernel`, which needs `Cutoff ζ`. -/

@[expose] public section

namespace ChaosF.Proofs.SmcX

open MeasureTheory Set

theorem smc_F5 (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β C₁ T pad C₀ c₀ : ℝ) (hT : 0 < T) (hpad : 0 < pad) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
      ∀ (N : ℕ) (hN : 2 ≤ N) (K : Pos → Pos), smc_Core ζ β C₁ N K → ∀ t ∈ Icc 0 T, ∀ᵐ x ∂(volume : Measure Pos),
      smx_rhoN K f N hN t x ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (3 / 2 : ℝ)) *
          ∫⁻ z in Metric.closedBall x ((N : ℝ) ^ (-(1 / 2 : ℝ))), smx_rhoN K f N hN t z := by
  obtain ⟨C, hC, h⟩ := smx_F5_proof β T pad C₀ c₀ C₁
  exact ⟨C, hC, fun f hf N hN K hK =>
    h f hf N hN K (smx_force_of_core ζ hζ β C₁ N (by omega) K hK)⟩

end ChaosF.Proofs.SmcX
