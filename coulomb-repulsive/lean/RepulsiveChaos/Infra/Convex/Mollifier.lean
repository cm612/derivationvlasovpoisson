module

public import RepulsiveChaos.Infra.Convex.Defs
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! A fixed unit bump and averaging at an arbitrary scale. -/

@[expose] public section
namespace RepulsiveChaos.ConvexProof

open Set Filter MeasureTheory ContinuousLinearMap Metric
open scoped Topology Convolution

noncomputable def unitBump (d : ℕ) : ContDiffBump (0 : Space d) :=
  ⟨1/2,1,by norm_num,by norm_num⟩

noncomputable def smoothingKernel (d : ℕ) : Space d → ℝ :=
  (unitBump d).normed volume

theorem smoothingKernel_nonneg (d : ℕ) (z : Space d) : 0 ≤ smoothingKernel d z :=
  (unitBump d).nonneg_normed z

theorem smoothingKernel_integral (d : ℕ) : ∫ z, smoothingKernel d z = 1 :=
  (unitBump d).integral_normed

theorem smoothingKernel_smooth (d : ℕ) {n : ℕ∞} : ContDiff ℝ n (smoothingKernel d) :=
  (unitBump d).contDiff_normed

theorem smoothingKernel_support (d : ℕ) : tsupport (smoothingKernel d) = closedBall 0 1 :=
  (unitBump d).tsupport_normed_eq

theorem smoothingKernel_compact (d : ℕ) : HasCompactSupport (smoothingKernel d) :=
  (unitBump d).hasCompactSupport_normed

noncomputable def mollify {d : ℕ} (t : ℝ) (φ : Space d → ℝ) (x : Space d) : ℝ :=
  ∫ z, φ (x-t • z) * smoothingKernel d z

theorem mollify_integrand_integrable {d : ℕ} {φ : Space d → ℝ} (hφ : Continuous φ)
    (t : ℝ) (x : Space d) : Integrable (fun z => φ (x-t • z) * smoothingKernel d z) volume := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact (hφ.comp (show Continuous (fun z : Space d => x-t • z) by fun_prop)).mul
      (smoothingKernel_smooth d (n := 0)).continuous
  · exact (smoothingKernel_compact d).mul_left

theorem mollify_convexLip {d : ℕ} {φ : Space d → ℝ} (hφ : ConvexLip φ) (t : ℝ) :
    ConvexLip (mollify t φ) := by
  have hi := mollify_integrand_integrable hφ.2.continuous t
  constructor
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [mollify, smul_eq_mul]
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hi x).const_mul a) ((hi y).const_mul b)]
    refine integral_mono (hi _) (((hi x).const_mul a).add ((hi y).const_mul b)) ?_
    intro z
    have h := hφ.1.2 (mem_univ (x-t • z)) (mem_univ (y-t • z)) ha hb hab
    have he : a • x + b • y - t • z = a • (x-t • z) + b • (y-t • z) := by
      calc
        _ = a • x + b • y - (a • (t • z) + b • (t • z)) := by rw [← add_smul, hab, one_smul]
        _ = _ := by simp only [smul_sub]; abel
    dsimp only
    rw [he]
    simp only [smul_eq_mul] at h
    calc
      _ ≤ (a * φ (x-t • z) + b * φ (y-t • z)) * smoothingKernel d z :=
        mul_le_mul_of_nonneg_right h (smoothingKernel_nonneg d z)
      _ = _ := by ring
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    unfold mollify
    rw [← integral_sub (hi x) (hi y), ← Real.norm_eq_abs]
    have hk : Integrable (fun z => dist x y * smoothingKernel d z) volume :=
      ((unitBump d).integrable_normed (μ := volume)).const_mul _
    calc
      _ ≤ ∫ z, dist x y * smoothingKernel d z := by
        apply norm_integral_le_of_norm_le hk
        filter_upwards with z
        rw [← sub_mul, norm_mul, Real.norm_eq_abs (smoothingKernel d z),
          abs_of_nonneg (smoothingKernel_nonneg d z)]
        apply mul_le_mul_of_nonneg_right _ (smoothingKernel_nonneg d z)
        have h := hφ.2.dist_le_mul (x-t • z) (y-t • z)
        simpa [Real.dist_eq, dist_sub_right] using h
      _ = _ := by rw [integral_const_mul, smoothingKernel_integral, mul_one]

theorem mollify_eq_rescaled_convolution {d : ℕ} {t : ℝ} (ht : t ≠ 0)
    (φ : Space d → ℝ) (x : Space d) :
    mollify t φ x =
      ((fun u : Space d => φ (t • u)) ⋆[lsmul ℝ ℝ, volume] smoothingKernel d) (t⁻¹ • x) := by
  rw [convolution_lsmul_swap]
  simp [mollify, smul_sub, smul_smul, ht, smul_eq_mul]

theorem mollify_smooth {d : ℕ} {t : ℝ} (ht : t ≠ 0)
    {φ : Space d → ℝ} (hφ : Continuous φ) {n : ℕ∞} :
    ContDiff ℝ n (mollify t φ) := by
  let f (u : Space d) := φ (t • u)
  have hf : LocallyIntegrable f volume :=
    (hφ.comp (show Continuous (fun u : Space d => t • u) by fun_prop)).locallyIntegrable
  have h := (smoothingKernel_compact d).contDiff_convolution_right (lsmul ℝ ℝ) hf
    (smoothingKernel_smooth d (n := n))
  rw [show mollify t φ = (f ⋆[lsmul ℝ ℝ, volume] smoothingKernel d) ∘ (fun x => t⁻¹ • x)
    from funext (mollify_eq_rescaled_convolution ht φ)]
  exact h.comp (show ContDiff ℝ n (fun x : Space d => t⁻¹ • x) by fun_prop)

end RepulsiveChaos.ConvexProof
