module
public import ChaosF.Level1.Defs
public import Mathlib.MeasureTheory.Integral.PeakFunction
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory
open CoulombCutoff (Pos)

/-- A frozen launch offset may be moved from the time supremum to the
smooth marker bump by one translation of Lebesgue measure. -/
theorem signed_incr_marker_translate (Em : ℝ → ℝ) (X : ℝ → Pos)
    (R : ℝ) (ω : ℝ → ℝ) (ψ : Pos → ℝ) (a b : ℝ) (x : Pos) :
    let m := fun z => ⨆ u : Icc a b, Em u*ω (R⁻¹*‖X u+R • z‖)
    PartF.Level1.markerW Em (fun u => X u+R • x) R ω ψ a b =
      ∫ z,m z*ψ (z-x) := by
  let m := fun z => ⨆ u : Icc a b, Em u*ω (R⁻¹*‖X u+R • z‖)
  change (∫ z,ψ z*(⨆ u : Icc a b,Em u*ω (R⁻¹*‖X u+R • x+R • z‖))) = _
  rw [←integral_add_right_eq_self (fun z => m z*ψ (z-x)) x]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  change ψ z*(⨆ u : Icc a b,Em u*ω (R⁻¹*‖X u+R • x+R • z‖)) = m (z+x)*ψ (z+x-x)
  rw [add_sub_cancel_right,mul_comm]
  unfold m
  simp only [smul_add,add_assoc,add_comm (R • x) (R • z)]

end ChaosF.S7
