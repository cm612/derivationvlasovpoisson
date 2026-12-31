module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.Proofs.BeApplyKer
public import RieszChaos.ProofsB.TwoLaw.ProofsBeKernel

/-! Version for two laws of
`RieszChaos.Proofs.BeApplyKer`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.Proofs

theorem be_full_row_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ} {α T : ℝ} {f : ℝ → Phase → ℝ} (h : GPack α T f lawN lawD)
    (hα : IsRieszExponent α) :
    ∃ CK : ℝ≥0∞, CK ≠ ⊤ ∧ ∀ s ∈ profileTimeInterval T, ∀ x : Pos,
      ∫⁻ w, ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ ∂(vlasovMeasure lawD s) ≤ CK := by
  obtain ⟨c, hc, hw⟩ := bk_weight_gen h
  refine ⟨c * ((∫⁻ y, ENNReal.ofReal (pr_q α y)) + ∫⁻ y, ENNReal.ofReal (bkA y)), ?_, ?_⟩
  · refine ENNReal.mul_ne_top hc.ne (ENNReal.add_ne_top.2 ⟨?_, ?_⟩)
    · exact (pr_q_integrable hα).lintegral_lt_top.ne
    · exact bkA_integral_lt_top.ne
  · intro s hs x
    have hm : Measurable (fun u : Pos => ENNReal.ofReal ‖rieszKernel α u‖) :=
      (pr_rieszKernel_measurable α).norm.ennreal_ofReal
    refine (hw s hs _ hm x).trans ?_
    gcongr
    have := pr_row_yintegral hα zero_le_one x
    simpa [bkA] using this

end RieszChaos.Proofs
