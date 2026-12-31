module

public import RieszChaos.ProofsB.SignCore.SgeEndpointCap

/-! # Passing directional bounds to the coordinate difference of two paths -/
@[expose] public section
namespace RieszChaos.ProofsB
open scoped ContDiff

theorem sge_coordinate_sub {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : Y →L[ℝ] ℝ)
    {F G : X → Y} {x : X} (hf : ContDiffAt ℝ ∞ F x) (hg : ContDiffAt ℝ ∞ G x)
    {j : ℕ} (v : Fin j → X) {B A : ℝ} (hA : ‖L‖ ≤ A)
    (h₁ : ‖iteratedFDeriv ℝ j F x v‖ ≤ B) (h₂ : ‖iteratedFDeriv ℝ j G x v‖ ≤ B) :
    |iteratedFDeriv ℝ j (fun y => L (F y - G y)) x v| ≤ 2 * A * B := by
  change |iteratedFDeriv ℝ j (L ∘ (F - G)) x v| ≤ _
  have hs : ContDiffAt ℝ ∞ (F - G) x := hf.sub hg
  rw [L.iteratedFDeriv_comp_left hs (by simp),
    iteratedFDeriv_sub_apply (hf.of_le (by simp)) (hg.of_le (by simp)),
    ← Real.norm_eq_abs]
  change ‖L (iteratedFDeriv ℝ j F x v - iteratedFDeriv ℝ j G x v)‖ ≤ _
  apply (L.le_opNorm _).trans
  rw [show 2 * A * B = A * (B + B) by ring]
  exact mul_le_mul hA ((norm_sub_le _ _).trans (add_le_add h₁ h₂))
    (norm_nonneg _) ((norm_nonneg L).trans hA)

#print axioms sge_coordinate_sub
end RieszChaos.ProofsB
