module

public import ChaosF.Final.Proofs.SmcXDual

/-! # Part F, flux correction (F3): the `L¹` bound of the flux, with the bound of the marginal field taken from the
density bound F6 (`smx_r_field_bound`). -/

@[expose] public section

namespace ChaosF.Proofs.SmcX

open MeasureTheory Set
open scoped ENNReal

theorem smx_F3_proof (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β T pad C₀ c₀ C₁ : ℝ) (hF6 : smx_F6Stmt ζ β T pad C₀ c₀ C₁) (N : ℕ) (hN : 2 ≤ N)
    {K : Pos → Pos} (hKc : smc_Core ζ β C₁ N K) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad C₀ c₀ f)
    (t : ℝ) (ht : t ∈ Icc 0 T) (J : Phase → Pos) (hJ : smx_Rep K f N hN t J) :
    ∫⁻ z, ((‖J z‖₊ : NNReal) : ENNReal) ≤
      ENNReal.ofReal ((N : ℝ)⁻¹) * smx_A K f N t + smx_B K f N hN t := by
  obtain ⟨C, hC, hbound⟩ := hF6
  have hK := smx_force_of_core ζ hζ β C₁ N (by omega) K hKc
  have hp : 0 ≤ likelihoodScale N := by
    unfold likelihoodScale
    positivity
  have hM : 0 ≤ C * (1 + (N : ℝ) ^ (1 / 2 : ℝ) * likelihoodScale N) :=
    mul_nonneg hC.le (add_nonneg zero_le_one (mul_nonneg (by positivity) hp))
  haveI := smx_r_fin1 β hK hf hN ht
  have hac : (General.firstMarginal (N := N) K f t (by omega)).map Prod.fst ≪ (volume : Measure Pos) :=
    ((smx_r_first_ac β hK hf hN t).map measurable_fst).trans Measure.quasiMeasurePreserving_fst.absolutelyContinuous
  exact smx_F3_of_bound β hK T pad C₀ c₀ f hf N hN t ht J hJ
    (smx_r_field_bound _ hM hac (hbound f hf N hN K hKc t ht).2)

end ChaosF.Proofs.SmcX
