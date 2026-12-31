module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.Proofs.BeApplyCent
public import RieszChaos.ProofsB.TwoLaw.ProofsBeApplyKer

/-! Version for two laws of
`RieszChaos.Proofs.BeApplyCent`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.Proofs

section Pairs

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

theorem be_K_norm_bound_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ} (h : GPack α T f lawN lawD) (hα : IsRieszExponent α) :
    ∃ Kr : ℝ, 0 ≤ Kr ∧ ∀ s ∈ profileTimeInterval T, ∀ x : Pos,
      Integrable (fun w : Phase => ‖rieszKernel α (w.1 - x)‖) (vlasovMeasure lawD s) ∧
      ∫ w, ‖rieszKernel α (w.1 - x)‖ ∂(vlasovMeasure lawD s) ≤ Kr := by
  obtain ⟨CK, hCK, hrow⟩ := be_full_row_gen h hα
  refine ⟨CK.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro s hs x
  have hm : AEStronglyMeasurable (fun w : Phase => ‖rieszKernel α (w.1 - x)‖)
      (vlasovMeasure lawD s) :=
    ((pr_rieszKernel_measurable α).comp (measurable_fst.sub measurable_const)).norm.aestronglyMeasurable
  have hw := hrow s hs x
  have e : ∀ w : Phase, ‖rieszKernel α (w.1 - x)‖ = ‖rieszKernel α (x - w.1)‖ :=
    fun w => be_K_norm_comm α w.1 x
  have hw' : ∫⁻ w, ENNReal.ofReal ‖rieszKernel α (w.1 - x)‖ ∂(vlasovMeasure lawD s) ≤ CK := by
    simpa only [e] using hw
  exact be_integral_le_of_lintegral (fun w => norm_nonneg _) hm hCK hw'

end Pairs

end RieszChaos.Proofs
