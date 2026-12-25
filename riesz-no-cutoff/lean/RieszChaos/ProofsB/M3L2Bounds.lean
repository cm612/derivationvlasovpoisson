module

public import RieszChaos.Setting.Prelude
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

open MeasureTheory
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

lemma m3_norm_sq_eq_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (x : Lp ℝ 2 μ) :
    ‖x‖ ^ 2 = ∫ z : α, ((x : α → ℝ) z) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp [sq]

lemma m3_sqrt_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (x : Lp ℝ 2 μ) :
    Real.sqrt (∫ z : α, ((x : α → ℝ) z) ^ 2 ∂μ) = ‖x‖ := by
  rw [← m3_norm_sq_eq_integral_sq x, Real.sqrt_sq (norm_nonneg x)]

lemma m3_L2_prod_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (ψ x : Lp ℝ 2 μ) :
    ∫ z : α, ‖(ψ : α → ℝ) z * (x : α → ℝ) z‖ ∂μ ≤ ‖ψ‖ * ‖x‖ := by
  have hpq : Real.HolderConjugate 2 2 := Real.HolderConjugate.two_two
  have hholder := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (p := (2 : ℝ)) (q := (2 : ℝ))
    hpq (by simpa using Lp.memLp ψ) (by simpa using Lp.memLp x)
  have hnormψ : (∫ z : α, ‖(ψ : α → ℝ) z‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = ‖ψ‖ := by
    have hsq : (∫ z : α, ‖(ψ : α → ℝ) z‖ ^ (2 : ℝ) ∂μ) =
        ∫ z : α, ((ψ : α → ℝ) z) ^ 2 ∂μ := by
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp [Real.norm_eq_abs, sq_abs]
    rw [hsq, ← Real.sqrt_eq_rpow, m3_sqrt_integral_sq ψ]
  have hnormx : (∫ z : α, ‖(x : α → ℝ) z‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = ‖x‖ := by
    have hsq : (∫ z : α, ‖(x : α → ℝ) z‖ ^ (2 : ℝ) ∂μ) =
        ∫ z : α, ((x : α → ℝ) z) ^ 2 ∂μ := by
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp [Real.norm_eq_abs, sq_abs]
    rw [hsq, ← Real.sqrt_eq_rpow, m3_sqrt_integral_sq x]
  have hprodnorm : (fun z : α => ‖(ψ : α → ℝ) z‖ * ‖(x : α → ℝ) z‖) =
      fun z : α => ‖(ψ : α → ℝ) z * (x : α → ℝ) z‖ := by
    funext z
    rw [norm_mul]
  rw [hprodnorm, hnormψ, hnormx] at hholder
  exact hholder

end RieszChaos.ProofsB
