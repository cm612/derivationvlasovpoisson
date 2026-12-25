module

public import RieszChaos.Setting.Linearised

/-! # Radial Coulomb envelope in a two-particle frame -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory

noncomputable def denseRadial (d : ℝ) (p : Phase×Phase) : ℝ := ((d+‖p.1.1-p.2.1‖)^2)⁻¹
def densePairFlow (Φ : ℝ→ℝ→Phase→Phase) (a b : ℝ) (p : Phase×Phase) : Phase×Phase :=
  (Φ a b p.1,Φ a b p.2)

theorem dense_radial_measurable (d : ℝ) : Measurable (denseRadial d) := by
  unfold denseRadial
  fun_prop

end RieszChaos.ProofsB
