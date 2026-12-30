module

public import RieszChaos.Estimates.SignDefsPart1
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.PeakFunction
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology

namespace RieszChaos

/-- Change both phase variables `x ↦ ξ₁ - Y`, `v ↦ ξ₂ - W` in a Bochner
integral over `Phase = ℝ³ × ℝ³`. -/
lemma s2_integral_phase_shift (g : Phase → ℝ) (ξ : Phase)
    (hg : Integrable g (volume : Measure Phase)) :
    ∫ z : Phase, g z ∂(volume : Measure Phase)
      = ∫ Y : Pos, ∫ W : Pos, g (ξ.1 - Y, ξ.2 - W)
          ∂(volume : Measure Pos) ∂(volume : Measure Pos) := by
  rw [Measure.volume_eq_prod Pos Pos]
  rw [MeasureTheory.integral_prod g hg]
  -- inner velocity shift
  have hinner : ∀ x : Pos,
      (∫ v : Pos, g (x, v) ∂(volume : Measure Pos))
        = ∫ W : Pos, g (x, ξ.2 - W) ∂(volume : Measure Pos) := by
    intro x
    have h := MeasureTheory.integral_sub_left_eq_self
      (fun v : Pos => g (x, v)) (volume : Measure Pos) ξ.2
    exact h.symm
  simp_rw [hinner]
  -- outer position shift
  have houter := MeasureTheory.integral_sub_left_eq_self
    (fun y : Pos => ∫ W : Pos, g (y, ξ.2 - W) ∂(volume : Measure Pos))
    (volume : Measure Pos) ξ.1
  exact houter.symm

end RieszChaos
