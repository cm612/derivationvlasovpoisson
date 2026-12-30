module

public import RieszChaos.ProofsB.Lead.SfnD
public import RieszChaos.ProofsB.ExactCoulombCutoffL1
public import RieszChaos.ProofsB.ECM1UniformOpNorm
public import RieszChaos.ProofsB.SoftPositivity
public import RieszChaos.ProofsB.Schatten4Majorant

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-- Radial integral `∫_{B_r} |u|^{-2} = 4π r` in `ℝ³`. -/
lemma spl_ball_rpow_two {r : ℝ} (hr : 0 < r) :
    ∫ u in Metric.ball (0 : Pos) r, ‖u‖ ^ (-(2 : ℝ)) = 4 * Real.pi * r := by
  rw [CoulombCutoff.integral_rpow_norm_ball (s := 2) (r := r) (by norm_num) hr]
  norm_num

/-- Pointwise difference of two cutoff kernels: vanishes outside `B_{2δ}`. -/
lemma spl_kernel_diff_ball {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {d δ : ℝ}
    (hd : 0 < d) (hdδ : d ≤ δ) (x : Pos) :
    ‖regularisedKernel 2 χ d x - regularisedKernel 2 χ δ x‖ ≤
      2 * (Metric.ball (0 : Pos) (2 * δ)).indicator
        (fun u : Pos => ‖u‖ ^ (-(2 : ℝ))) x := by
  have hδ : 0 < δ := lt_of_lt_of_le hd hdδ
  by_cases hx : x ∈ Metric.ball (0 : Pos) (2 * δ)
  · rw [indicator_of_mem hx]
    have h1 := ecm1_regKernel_le_riesz (α := 2) hχ d x
    have h2 := ecm1_regKernel_le_riesz (α := 2) hχ δ x
    rw [norm_rieszKernel_two] at h1 h2
    calc ‖regularisedKernel 2 χ d x - regularisedKernel 2 χ δ x‖
        ≤ ‖regularisedKernel 2 χ d x‖ + ‖regularisedKernel 2 χ δ x‖ := norm_sub_le _ _
      _ ≤ ‖x‖ ^ (-(2 : ℝ)) + ‖x‖ ^ (-(2 : ℝ)) := add_le_add h1 h2
      _ = 2 * ‖x‖ ^ (-(2 : ℝ)) := by ring
  · rw [indicator_of_notMem hx, mul_zero]
    have hxn : 2 * δ ≤ ‖x‖ := by simpa [mem_ball_zero_iff, not_lt] using hx
    rw [regularisedKernel_eq_rieszKernel_of_two_mul_le hχ hd (by linarith),
      regularisedKernel_eq_rieszKernel_of_two_mul_le hχ hδ hxn, sub_self, norm_zero]

/-- Field difference: `‖E^d(x) - E^δ(x)‖ ≤ F · 16 π δ` for `0 < d ≤ δ`. -/
lemma spl_field_diff {T0 t : ℝ} {f : ℝ → Phase → ℝ} (hf : SoftProfileCoulomb T0 f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {F : ℝ}
    (hF : ∀ y : Pos, |spatialDensity f t y| ≤ F)
    (ht : t ∈ softTimeInterval T0) {d δ : ℝ} (hd : 0 < d) (hdδ : d ≤ δ) (x : Pos) :
    ‖regularisedRieszField 2 χ d f t x - regularisedRieszField 2 χ δ f t x‖ ≤
      F * (16 * Real.pi * δ) := by
  have hδ : 0 < δ := lt_of_lt_of_le hd hdδ
  have hg_int : Integrable ((Metric.ball (0 : Pos) (2 * δ)).indicator
      (fun u : Pos => ‖u‖ ^ (-(2 : ℝ)))) := by
    have h1 : IntegrableOn (fun u : Pos => ‖u‖ ^ (-(2 : ℝ))) (Metric.ball (0 : Pos) (2 * δ))
        volume :=
      CoulombCutoff.integrableOn_rpow_norm_ball (s := 2) (r := 2 * δ) (by norm_num)
        (by linarith)
    exact h1.integrable_indicator measurableSet_ball
  have hint : ∀ R : ℝ, 0 < R → Integrable
      (fun y : Pos => spatialDensity f t y • regularisedKernel 2 χ R (x - y)) := fun R hR =>
    integrable_spatialDensity_mul_regularisedKernel_sub hχ hR hf ht x
  unfold regularisedRieszField
  rw [← integral_sub (hint d hd) (hint δ hδ)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpt : ∀ y : Pos,
      ‖spatialDensity f t y • regularisedKernel 2 χ d (x - y) -
        spatialDensity f t y • regularisedKernel 2 χ δ (x - y)‖ ≤
      F * (2 * (Metric.ball (0 : Pos) (2 * δ)).indicator
        (fun u : Pos => ‖u‖ ^ (-(2 : ℝ))) (x - y)) := by
    intro y
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hF y) (spl_kernel_diff_ball hχ hd hdδ (x - y)) (norm_nonneg _)
      ((abs_nonneg _).trans (hF y))
  refine (integral_mono_of_nonneg (Eventually.of_forall fun y => norm_nonneg _)
    (((hg_int.comp_sub_left x).const_mul 2).const_mul F) (Eventually.of_forall hpt)).trans_eq ?_
  rw [integral_const_mul, integral_const_mul,
    integral_sub_left_eq_self ((Metric.ball (0 : Pos) (2 * δ)).indicator
      (fun u : Pos => ‖u‖ ^ (-(2 : ℝ)))) volume x]
  rw [integral_indicator measurableSet_ball, spl_ball_rpow_two (by linarith)]
  ring

/-- Pointwise bound of the difference of two regularised linearised kernels. -/
theorem spl_kernel_diff_bound {T0 : ℝ} {f : ℝ → Phase → ℝ} (hf : SoftProfileCoulomb T0 f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ d δ : ℝ, 0 < d → d ≤ δ → ∀ t ∈ softTimeInterval T0, ∀ w p : Phase,
      |regularisedLinearisedKernel 2 χ d f t w p -
          regularisedLinearisedKernel 2 χ δ f t w p| ≤
        B * ((Metric.ball (0 : Pos) (2 * δ)).indicator
          (fun u : Pos => ‖u‖ ^ (-(2 : ℝ))) (w.1 - p.1) + δ) := by
  obtain ⟨Bs, hBs0, hBs⟩ := ecm1_score_bound hf
  obtain ⟨F, hF0, hF⟩ := sfn_density_cap hf
  have hpi := Real.pi_pos
  have hK0 : 0 ≤ 16 * Real.pi * F := by nlinarith
  refine ⟨Bs * (2 + 16 * Real.pi * F), mul_nonneg hBs0 (by linarith), fun d δ hd hdδ t ht w p => ?_⟩
  have hδ : 0 < δ := lt_of_lt_of_le hd hdδ
  set ind := (Metric.ball (0 : Pos) (2 * δ)).indicator
    (fun u : Pos => ‖u‖ ^ (-(2 : ℝ))) (w.1 - p.1) with hind
  have hind0 : 0 ≤ ind := indicator_nonneg (fun u _ => Real.rpow_nonneg (norm_nonneg u) _) _
  have hsplit : regularisedLinearisedKernel 2 χ d f t w p -
      regularisedLinearisedKernel 2 χ δ f t w p =
      ⟪velocityScore f t w,
        (regularisedKernel 2 χ d (w.1 - p.1) - regularisedKernel 2 χ δ (w.1 - p.1)) -
        (regularisedRieszField 2 χ d f t w.1 - regularisedRieszField 2 χ δ f t w.1)⟫_ℝ := by
    unfold regularisedLinearisedKernel regularisedForceKernel position
    simp only [inner_sub_right]
    ring
  have hG : ‖(regularisedKernel 2 χ d (w.1 - p.1) - regularisedKernel 2 χ δ (w.1 - p.1)) -
        (regularisedRieszField 2 χ d f t w.1 - regularisedRieszField 2 χ δ f t w.1)‖ ≤
      2 * ind + F * (16 * Real.pi * δ) := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact spl_kernel_diff_ball hχ hd hdδ (w.1 - p.1)
    · exact spl_field_diff hf hχ (fun y => hF t ht y) ht hd hdδ w.1
  have h1 : 0 ≤ Bs * (16 * Real.pi * F) * ind :=
    mul_nonneg (mul_nonneg hBs0 hK0) hind0
  have h2 : 0 ≤ Bs * δ := mul_nonneg hBs0 hδ.le
  rw [hsplit]
  calc |⟪velocityScore f t w,
        (regularisedKernel 2 χ d (w.1 - p.1) - regularisedKernel 2 χ δ (w.1 - p.1)) -
        (regularisedRieszField 2 χ d f t w.1 - regularisedRieszField 2 χ δ f t w.1)⟫_ℝ|
      ≤ ‖velocityScore f t w‖ * ‖(regularisedKernel 2 χ d (w.1 - p.1) -
          regularisedKernel 2 χ δ (w.1 - p.1)) -
        (regularisedRieszField 2 χ d f t w.1 - regularisedRieszField 2 χ δ f t w.1)‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ Bs * (2 * ind + F * (16 * Real.pi * δ)) :=
        mul_le_mul (hBs t ht w) hG (norm_nonneg _) hBs0
    _ ≤ Bs * (2 + 16 * Real.pi * F) * (ind + δ) := by nlinarith [h1, h2]

end RieszChaos.ProofsB
