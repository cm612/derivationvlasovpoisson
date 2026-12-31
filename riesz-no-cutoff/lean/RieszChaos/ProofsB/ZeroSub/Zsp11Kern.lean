module

public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import RieszChaos.Setting.Prelude
public import RieszChaos.Proofs.BeKernel
public import RieszChaos.Proofs.Centring

/-!
# zsp_11: row bound of the Riesz kernel against the weight `(1+|y|)^(-4)`

For `0 < α < 3`: `‖K(x-y)‖ (1+|y|)^(-4)` is integrable in `y` and its integral is bounded
uniformly in `x`, where `K = rieszKernel α`. Here `‖K u‖ = ‖u‖^(-α)`.
-/

@[expose] public section

open MeasureTheory Set Metric

namespace RieszChaos.ProofsB

/-- The norm of the Riesz kernel is a negative power of the norm. -/
theorem zsp11_norm_rieszKernel {α : ℝ} (hα : α ≠ 0) (u : Pos) :
    ‖RieszChaos.rieszKernel α u‖ = ‖u‖ ^ (-α) := by
  by_cases hu : u = 0
  · subst hu
    simp only [RieszChaos.rieszKernel_zero, norm_zero]
    rw [Real.zero_rpow (neg_ne_zero.mpr hα)]
  · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    unfold RieszChaos.rieszKernel
    rw [if_neg hu, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
    conv_rhs => rw [show -α = -(1 + α) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]

/-- The localised power `‖u‖^(-α)` on the ball of radius `2`. -/
noncomputable def zsp11_k (α : ℝ) (u : Pos) : ℝ :=
  (ball (0 : Pos) 2).indicator (fun v => ‖v‖ ^ (-α)) u

theorem zsp11_k_nonneg (α : ℝ) (u : Pos) : 0 ≤ zsp11_k α u := by
  unfold zsp11_k
  by_cases hu : u ∈ ball (0 : Pos) 2
  · rw [indicator_of_mem hu]; exact Real.rpow_nonneg (norm_nonneg _) _
  · rw [indicator_of_notMem hu]

theorem zsp11_k_integrable {α : ℝ} (hα3 : α < 3) :
    Integrable (zsp11_k α) := by
  have hfin : (Module.finrank ℝ Pos : ℝ) = 3 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have hI : IntegrableOn (fun v : Pos => ‖v‖ ^ (-α)) (ball (0 : Pos) 2) := by
    refine integrableOn_ball_of_norm_le_rpow (μ := volume) (C := 1) (α := α) (r := 2)
      (by rw [finrank_euclideanSpace_fin]; norm_num) (by rw [hfin]; exact hα3) ?_ ?_
    · exact Filter.Eventually.of_forall fun v => by
        rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    · exact (by fun_prop : Measurable fun v : Pos => ‖v‖ ^ (-α)).aestronglyMeasurable
  have hk : zsp11_k α = (ball (0 : Pos) 2).indicator (fun v => ‖v‖ ^ (-α)) := rfl
  rw [hk]
  exact hI.integrable_indicator measurableSet_ball

/-- Pointwise domination: `‖K(u)‖ w(y) ≤ k(x - y) + w(y)` with `u = x - y`, `w(y) = (1+|y|)^(-4)`. -/
theorem zsp11_pointwise {α : ℝ} (hα0 : 0 < α) (x y : Pos) :
    ‖RieszChaos.rieszKernel α (x - y)‖ * (1 + ‖y‖) ^ (-(4 : ℝ))
      ≤ zsp11_k α (x - y) + (1 + ‖y‖) ^ (-(4 : ℝ)) := by
  have hw0 : 0 ≤ (1 + ‖y‖) ^ (-(4 : ℝ)) := Real.rpow_nonneg (by positivity) _
  have hw1 : (1 + ‖y‖) ^ (-(4 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by norm_num)
  have hk0 := zsp11_k_nonneg α (x - y)
  rw [zsp11_norm_rieszKernel hα0.ne' (x - y)]
  by_cases hu : ‖x - y‖ < 2
  · have hmem : x - y ∈ ball (0 : Pos) 2 := by simpa [mem_ball, dist_zero_right] using hu
    have hk : zsp11_k α (x - y) = ‖x - y‖ ^ (-α) := by
      unfold zsp11_k; rw [indicator_of_mem hmem]
    rw [← hk]
    nlinarith [hw0, hw1, hk0]
  · have hge : (1 : ℝ) ≤ ‖x - y‖ := by linarith [not_lt.mp hu]
    have hle : ‖x - y‖ ^ (-α) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hge (by linarith)
    have hk : zsp11_k α (x - y) = 0 := by
      unfold zsp11_k
      exact indicator_of_notMem (fun h => hu (by simpa [mem_ball, dist_zero_right] using h)) _
    rw [hk]
    nlinarith [hw0, hk0, hle]

/-- Uniform row bound: `∫_y ‖K(x-y)‖ (1+|y|)^(-4) dy ≤ C`, integrable in `y`. -/
theorem zsp11_row {α : ℝ} (hα0 : 0 < α) (hα3 : α < 3) (x : Pos) :
    Integrable (fun y : Pos => ‖RieszChaos.rieszKernel α (x - y)‖ * (1 + ‖y‖) ^ (-(4 : ℝ)))
        volume ∧
      ∫ y : Pos, ‖RieszChaos.rieszKernel α (x - y)‖ * (1 + ‖y‖) ^ (-(4 : ℝ))
        ≤ (∫ u : Pos, zsp11_k α u) + ∫ y : Pos, (1 + ‖y‖) ^ (-(4 : ℝ)) := by
  have hwI : Integrable (fun y : Pos => (1 + ‖y‖) ^ (-(4 : ℝ))) volume := by
    apply integrable_one_add_norm
    rw [finrank_euclideanSpace_fin]; norm_num
  have hkI : Integrable (fun y : Pos => zsp11_k α (x - y)) volume :=
    (zsp11_k_integrable hα3).comp_sub_left x
  have hgm : Measurable (fun y : Pos => ‖RieszChaos.rieszKernel α (x - y)‖ * (1 + ‖y‖) ^ (-(4 : ℝ))) := by
    apply Measurable.mul
    · exact ((RieszChaos.Proofs.pr_rieszKernel_measurable α).comp (measurable_const.sub measurable_id)).norm
    · exact (measurable_const.add measurable_norm).pow_const _
  have hgI : Integrable (fun y : Pos => ‖RieszChaos.rieszKernel α (x - y)‖ * (1 + ‖y‖) ^ (-(4 : ℝ)))
      volume := by
    refine Integrable.mono' (hkI.add hwI) hgm.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun y => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by positivity) _))]
    exact zsp11_pointwise hα0 x y
  refine ⟨hgI, ?_⟩
  have hmono := integral_mono hgI (hkI.add hwI) (fun y => zsp11_pointwise hα0 x y)
  simp only [Pi.add_apply] at hmono
  rw [integral_add hkI hwI, integral_sub_left_eq_self (fun u : Pos => zsp11_k α u) volume x] at hmono
  exact hmono

end RieszChaos.ProofsB
