module

public import RieszChaos.ProofsB.MaxwellLayer.MxkD2
public import RieszChaos.ProofsB.MaxwellLayer.MxkV0
public import RieszChaos.ProofsB.MaxwellLayer.MxkY
public import RieszChaos.ProofsB.KernelGeometry

/-! # Envelopes for the velocity kernel: short ball, tail, and pointwise bounds -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw

/-- The velocity kernel vanishes at the origin, since the truncated potential is locally zero. -/
lemma mxk_L_zero_point {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {τ r : ℝ} (hr : 0 < r) (h2r : 2 * r ≤ τ) :
    rieszKernel 2 (0 : Pos) + gradient (Y χ τ r) 0 = 0 := by
  have hev : Y χ τ r =ᶠ[𝓝 (0 : Pos)] fun _ => (0 : ℝ) := by
    filter_upwards [Metric.ball_mem_nhds (0 : Pos) hr] with y hy
    exact mxk_Y_eq_zero hχ hr h2r (by rw [Metric.mem_ball, dist_zero_right] at hy; exact hy)
  have hf : fderiv ℝ (Y χ τ r) 0 = 0 := by
    rw [hev.fderiv_eq]; simp
  unfold gradient
  rw [hf, map_zero, rieszKernel_zero, zero_add]

/-- Uniform pointwise bound for the velocity kernel `L = K + ∇Y`. -/
lemma mxk_L_bound {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ CL : ℝ, 0 ≤ CL ∧ ∀ (τ r : ℝ), 0 < r → 2 * r ≤ τ → ∀ y : Pos,
      ‖rieszKernel 2 y + gradient (Y χ τ r) y‖ ≤ CL * ‖y‖ ^ (-(2 : ℝ)) := by
  obtain ⟨Cg, hCg, hg⟩ := mxk_grad_bound hχ
  refine ⟨1 + Cg, by positivity, fun τ r hr h2r y => ?_⟩
  by_cases hy : y = 0
  · subst hy
    rw [mxk_L_zero_point hχ hr h2r]
    simp
  · have hτ : 0 < τ := by linarith
    have h1 := norm_add_le (rieszKernel 2 y) (gradient (Y χ τ r) y)
    rw [mxk_rieszKernel_two_norm hy] at h1
    have h2 := hg τ r hτ hr y hy
    have hp : 0 ≤ ‖y‖ ^ (-(2 : ℝ)) := by positivity
    have e : (1 + Cg) * ‖y‖ ^ (-(2 : ℝ)) = ‖y‖ ^ (-(2 : ℝ)) + Cg * ‖y‖ ^ (-(2 : ℝ)) := by ring
    rw [e]
    linarith

/-- The Bochner integral of `|x|^(-2)` over a ball, with its integrability. -/
lemma mxk_ball_kernel_lintegral {R : ℝ} (hR : 0 < R) :
    ∫⁻ u, ENNReal.ofReal ((Metric.ball (0 : Pos) R).indicator (fun u => ‖u‖ ^ (-(2 : ℝ))) u)
      = ENNReal.ofReal (4 * Real.pi * R) := by
  have hval : ∫ u, (Metric.ball (0 : Pos) R).indicator (fun u => ‖u‖ ^ (-(2 : ℝ))) u
      = 4 * Real.pi * R := by
    rw [integral_indicator measurableSet_ball,
      RieszChaos.Geometry.integral_ball_rpow_norm (q := 2) (r := R) (by norm_num) (by norm_num) hR]
    norm_num
  have hint : Integrable ((Metric.ball (0 : Pos) R).indicator (fun u => ‖u‖ ^ (-(2 : ℝ)))) := by
    by_contra hn
    rw [integral_undef hn] at hval
    nlinarith [Real.pi_pos]
  have hnn : 0 ≤ᵐ[volume] (Metric.ball (0 : Pos) R).indicator (fun u => ‖u‖ ^ (-(2 : ℝ))) :=
    ae_of_all _ fun u => Set.indicator_nonneg (fun u _ => by positivity) u
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, hval]

/-- The short-range envelope of the velocity kernel. -/
noncomputable def mxkKS (r : ℝ) (u : Pos) : ℝ :=
  (Metric.closedBall (0 : Pos) (2 * r)).indicator (fun u => ‖u‖ ^ (-(2 : ℝ))) u

lemma mxk_KS_lintegral {r : ℝ} (hr : 0 < r) :
    ∫⁻ u, ENNReal.ofReal (mxkKS r u) ≤ ENNReal.ofReal (12 * Real.pi * r) := by
  calc ∫⁻ u, ENNReal.ofReal (mxkKS r u)
      ≤ ∫⁻ u, ENNReal.ofReal ((Metric.ball (0 : Pos) (3 * r)).indicator
          (fun u => ‖u‖ ^ (-(2 : ℝ))) u) := by
        apply lintegral_mono
        intro u
        apply ENNReal.ofReal_le_ofReal
        unfold mxkKS
        exact Set.indicator_le_indicator_of_subset
          (Metric.closedBall_subset_ball (by linarith)) (fun u => by positivity) u
    _ = ENNReal.ofReal (4 * Real.pi * (3 * r)) := mxk_ball_kernel_lintegral (by linarith)
    _ = ENNReal.ofReal (12 * Real.pi * r) := by congr 1; ring

/-- The long-range envelope of the velocity kernel. -/
noncomputable def mxkKL (τ : ℝ) (u : Pos) : ℝ :=
  {u : Pos | τ ≤ ‖u‖}.indicator (fun u => ‖u‖ ^ (-(4 : ℝ))) u

lemma mxk_KL_one_le (u : Pos) : |mxkKL 1 u| ≤ 4 * mxkPhi u := by
  unfold mxkKL
  by_cases hu : u ∈ {u : Pos | (1:ℝ) ≤ ‖u‖}
  · rw [Set.indicator_of_mem hu]
    have hu1 : (1 : ℝ) ≤ ‖u‖ := hu
    have ha : 1 ≤ ‖u‖ ^ 2 := by nlinarith
    have hpow : ‖u‖ ^ (-(4 : ℝ)) = (‖u‖ ^ 4)⁻¹ := by
      rw [Real.rpow_neg (norm_nonneg _)]
      norm_num
    have hq : (1 + ‖u‖ ^ 2) ^ 2 ≤ 4 * (‖u‖ ^ 2) ^ 2 := by nlinarith
    rw [hpow, mxkPhi_eq, abs_of_nonneg (by positivity)]
    have hpos : (0 : ℝ) < (‖u‖ ^ 2) ^ 2 := by positivity
    calc (‖u‖ ^ 4)⁻¹ = ((‖u‖ ^ 2) ^ 2)⁻¹ := by ring_nf
      _ = (4 * (‖u‖ ^ 2) ^ 2)⁻¹ * 4 := by field_simp
      _ ≤ ((1 + ‖u‖ ^ 2) ^ 2)⁻¹ * 4 := by
          gcongr
      _ = 4 * ((1 + ‖u‖ ^ 2) ^ 2)⁻¹ := by ring
  · rw [Set.indicator_of_notMem hu, abs_zero]
    exact mul_nonneg (by norm_num) (mxkPhi_nonneg u)

lemma mxk_KL_one_integrable : Integrable (mxkKL 1) := by
  have hm : Measurable (mxkKL 1) := by
    unfold mxkKL
    apply Measurable.indicator _ (measurableSet_le measurable_const measurable_norm)
    exact (measurable_norm.pow_const _)
  refine Integrable.mono' (mxkPhi_integrable.const_mul 4) hm.aestronglyMeasurable
    (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs]
  exact mxk_KL_one_le u

end RieszChaos.ProofsB.Mxw
