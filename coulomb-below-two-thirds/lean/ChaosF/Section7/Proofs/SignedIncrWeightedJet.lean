module
public import ChaosF.Section6.Proofs.FrozenMeanIntegralJets

@[expose] public section
namespace ChaosF.S7
open MeasureTheory Set

/-- Integrating a force difference preserves the weighted kernel
bounds on its spatial jets. The weight is integrated, not replaced by
a time or segment-parameter supremum. -/
theorem signed_incr_weighted_spatial_jets {X Y Ω : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Set X) (hS : IsOpen S)
    (n : ℕ) (F : X → Ω → Y) (P : X → Ω → FormalMultilinearSeries ℝ X Y)
    (C : ℕ → ℝ) (W : Ω → ℝ) (hW : Integrable W μ)
    (hMeas : ∀ x ∈ S, ∀ j ≤ n, AEStronglyMeasurable (fun u => P x u j) μ)
    (hBound : ∀ᵐ u ∂μ, ∀ x ∈ S, ∀ j ≤ n, ‖P x u j‖ ≤ C j*W u)
    (hTaylor : ∀ᵐ u ∂μ, HasFTaylorSeriesUpToOn n (F · u) (P · u) S) :
    let G : X → Y := fun x => ∫ u, F x u ∂μ
    ContDiffOn ℝ n G S ∧ ∀ x ∈ S, ∀ j ≤ n,
      iteratedFDeriv ℝ j G x = ∫ u, P x u j ∂μ ∧
      ‖iteratedFDeriv ℝ j G x‖ ≤ C j*(∫ u,W u ∂μ) := by
  let G : X → Y := fun x => ∫ u, F x u ∂μ
  have hG : HasFTaylorSeriesUpToOn n G (fun x j => ∫ u, P x u j ∂μ) S := by
    apply hasFTaylorSeriesUpToOn_integral_of_le_bound (bound := fun j u => C j*W u) hS
    · intro x hx j hj
      exact hMeas x hx j (by exact_mod_cast hj)
    · exact hBound.mono fun u hu x hx j hj => hu x hx j (by exact_mod_cast hj)
    · exact fun j _ => hW.const_mul _
    · exact hTaylor
  refine ⟨hG.contDiffOn,?_⟩
  intro x hx j hj
  have he := hG.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hj) hS.uniqueDiffOn hx
  rw [iteratedFDerivWithin_of_isOpen j hS hx] at he
  refine ⟨he.symm,?_⟩
  rw [←he,←integral_const_mul]
  exact norm_integral_le_of_norm_le (hW.const_mul _)
    (hBound.mono fun u hu => hu x hx j hj)

end ChaosF.S7
