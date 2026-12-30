module

public import RieszChaos.ProofsB.VarSup.LossModel
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

namespace RieszChaos.ProofsB

open Filter MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace Topology

/-- The full-line encounter integral retains the strictly positive lower bound
from symmetric intervals. -/
theorem varSup_loss_model_pos (α : ℝ) (e W A : Pos)
    (he : ‖e‖ = 1) (heW : ⟪e, W⟫_ℝ = 0) (hA : 0 < ⟪A, e⟫_ℝ)
    (hi : Integrable (fun u : ℝ => ⟪A, rieszKernel α (e + u • W)⟫_ℝ) volume) :
    0 < ∫ u : ℝ, ⟪A, rieszKernel α (e + u • W)⟫_ℝ := by
  obtain ⟨c, hc, hbound⟩ := varSup_loss_model_integral_lower α e W A he heW hA
  have hlim := intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id
  exact hc.trans_le (ge_of_tendsto hlim ((eventually_ge_atTop (1 : ℝ)).mono hbound))

/-- The rescaled encounter majorant is integrable for exponents greater than one. -/
theorem varSup_loss_majorant {α : ℝ} (hα : 1 < α) (C : ℝ) :
    Integrable (fun u : ℝ => C * ((1 + |u|) / 2) ^ (-α)) volume := by
  have hi : Integrable (fun u : ℝ => (1 + ‖u‖) ^ (-α)) volume :=
    integrable_one_add_norm (by simpa using hα)
  refine ((hi.mul_const ((2 : ℝ) ^ (-α))⁻¹).const_mul C).congr (ae_of_all _ fun u => ?_)
  dsimp only
  rw [Real.div_rpow (by positivity) (by norm_num), Real.norm_eq_abs, div_eq_mul_inv]

end RieszChaos.ProofsB
