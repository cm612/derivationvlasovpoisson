module

public import RepulsiveChaos.Infra.Convex.MollifierHessian
public import RepulsiveChaos.Infra.Convex.MollifierQuadratic
public import RepulsiveChaos.Infra.Convex.ProxTaylor

/-! Hessian bounds and convergence of the smooth convex tests. -/
@[expose] public section
namespace RepulsiveChaos.ConvexProof

open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped Topology Convolution InnerProductSpace

private theorem scaled_selfAdjointNonneg {d : ℕ} (L : Space d →L[ℝ] Space d)
    (hL : SelfAdjointNonneg L) {s : ℝ} (hs : 0 ≤ s) : SelfAdjointNonneg (s • L) := by
  constructor
  · intro v w
    simp [real_inner_smul_left, real_inner_smul_right, hL.1]
  · intro v
    simpa [real_inner_smul_left] using mul_nonneg hs (hL.2 v)

private theorem mollify_hessian_scaled_estimate {d : ℕ} {φ : Space d → ℝ}
    (hφ : Continuous φ) (x : Space d) {t : ℝ} (ht : 0 < t)
    (a : ℝ) (b : Space d) (L : Space d →L[ℝ] Space d) (hL : SelfAdjointNonneg L)
    {B : ℝ} (hB : 0 ≤ B)
    (he : ∀ z ∈ closedBall (0 : Space d) 1,
      ‖φ (x+t • z)-quadraticModel a b L z‖ ≤ t^2*B) :
    ‖fderiv ℝ (gradient (mollify t φ)) x - (t^2)⁻¹ • L‖ ≤ B*kernelHessianMass d := by
  let f (z : Space d) := φ (x+t • z)
  have hf : Continuous f := hφ.comp (show Continuous (fun z : Space d => x+t • z) by fun_prop)
  have hh := fixed_convolution_hessian_bound hf (quadraticModel_continuous a b L)
    (mul_nonneg (sq_nonneg t) hB) he
  rw [hessian_convolution_quadraticModel a b L hL, ← mollify_translate_rescale, hessian_translate_rescale] at hh
  have ht2 : 0 < t^2 := sq_pos_of_pos ht
  have h := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr ht2.le)
  rw [show (t^2)⁻¹ * ((t^2 * B) * kernelHessianMass d) = B*kernelHessianMass d by
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ ht2.ne', one_mul]] at h
  rw [← abs_of_nonneg (inv_nonneg.mpr ht2.le), ← Real.norm_eq_abs, ← norm_smul, smul_sub,
    smul_smul, inv_mul_cancel₀ ht2.ne', one_smul] at h
  exact h

theorem mollify_admissible {d : ℕ} {φ : Space d → ℝ} (hφ : ConvexLip φ)
    {t : ℝ} (ht : 0 < t) : AdmissibleTest (mollify t φ) := by
  refine ⟨mollify_convexLip hφ t, mollify_smooth ht.ne' hφ.2.continuous,
    t⁻¹ * kernelHessianMass d, mul_nonneg (inv_nonneg.mpr ht.le) (kernelHessianMass_nonneg d), ?_⟩
  intro x
  have he : ∀ z ∈ closedBall (0 : Space d) 1,
      ‖φ (x+t • z)-quadraticModel (φ x) 0 0 z‖ ≤ t^2*t⁻¹ := by
    intro z hz
    have hz' : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have h := hφ.2.dist_le_mul (x+t • z) x
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul] at h
    rw [show ‖t‖ = t by exact Real.norm_of_nonneg ht.le] at h
    simp only [NNReal.coe_one, one_mul] at h
    have ht' : t^2*t⁻¹ = t := by field_simp
    simpa [quadraticModel, ht'] using h.trans (mul_le_of_le_one_right ht.le hz')
  have h := mollify_hessian_scaled_estimate hφ.2.continuous x ht (φ x) 0 0
    (by simp [SelfAdjointNonneg]) (inv_nonneg.mpr ht.le) he
  have hz0 : (t^2)⁻¹ • (0 : Space d →L[ℝ] Space d) = 0 := by ext w; simp only [smul_apply, zero_apply, smul_zero]
  rwa [hz0, sub_zero] at h

private theorem mollify_hessian_error {d : ℕ} {φ : Space d → ℝ} (hφ : Continuous φ)
    (x ξ : Space d) (L : Space d →L[ℝ] Space d) (hL : SelfAdjointNonneg L)
    {ε r t : ℝ} (hε : 0 < ε) (ht : 0 < t) (htr : t ≤ r)
    (he : ∀ y, ‖y-x‖ ≤ r →
      |φ y-φ x-inner ℝ ξ (y-x)-(1/2:ℝ)*inner ℝ (L (y-x)) (y-x)| ≤ ε*‖y-x‖^2) :
    ‖fderiv ℝ (gradient (mollify t φ)) x-L‖ ≤ ε*kernelHessianMass d := by
  have hclose : ∀ z ∈ closedBall (0 : Space d) 1,
      ‖φ (x+t • z)-quadraticModel (φ x) (t • ξ) ((t^2) • L) z‖ ≤ t^2*ε := by
    intro z hz
    have hz' : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hnorm : ‖t • z‖ ≤ t := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      exact mul_le_of_le_one_right ht.le hz'
    have H := he (x+t • z) (by rw [add_sub_cancel_left]; exact hnorm.trans htr)
    rw [add_sub_cancel_left, map_smul, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right] at H
    have H' := H.trans (by gcongr : ε*‖t • z‖^2 ≤ ε*t^2)
    rw [Real.norm_eq_abs, quadraticModel, real_inner_smul_left, smul_apply, real_inner_smul_left]
    convert H' using 1
    · congr 1
      ring
    · ring
  have h := mollify_hessian_scaled_estimate hφ x ht (φ x) (t • ξ) ((t^2) • L)
    (scaled_selfAdjointNonneg L hL (sq_nonneg t)) hε.le hclose
  simpa [smul_smul, inv_mul_cancel₀ (sq_pos_of_pos ht).ne'] using h

private theorem mapMatrix_continuous {d : ℕ} : Continuous (mapMatrix (d := d)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp
    (ContinuousLinearMap.apply ℝ (Space d) (EuclideanSpace.single j 1)).continuous

theorem smooth_hessian_approx {d : ℕ} (φ : Space d → ℝ) (hφ : ConvexLip φ) :
    ∃ φn : ℕ → Space d → ℝ, (∀ n, AdmissibleTest (φn n)) ∧
      ∀ᵐ x ∂(volume : Measure (Space d)),
        ∃ ξ : Space d, ∃ L : Space d →L[ℝ] Space d,
          SelfAdjointNonneg L ∧
          (∀ ε > 0, ∃ r₀ > 0, ∀ y, ‖y-x‖ ≤ r₀ →
            ∀ ζ ∈ supportSlopes φ y, ‖ζ-ξ-L (y-x)‖ ≤ ε * ‖y-x‖) ∧
          Tendsto (fun n => hessianMatrix (φn n) x) atTop (𝓝 (mapMatrix L)) := by
  let t (n : ℕ) := ((n:ℝ)+1)⁻¹
  have ht (n : ℕ) : 0 < t n := by dsimp [t]; positivity
  have htn : Tendsto t atTop (𝓝 0) := by
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (1:ℝ) tendsto_natCast_atTop_atTop)
  refine ⟨fun n => mollify (t n) φ, fun n => mollify_admissible hφ (ht n), ?_⟩
  filter_upwards [subgradient_ae_expansion φ hφ] with x hx
  obtain ⟨ξ,L,_,hL,he,hq⟩ := hx
  refine ⟨ξ,L,hL,he,?_⟩
  apply (mapMatrix_continuous.tendsto L).comp
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  let ε := δ/(2*(kernelHessianMass d+1))
  have hε : 0 < ε := div_pos hδ (by have := kernelHessianMass_nonneg d; positivity)
  obtain ⟨r,hr,hq'⟩ := hq ε hε
  filter_upwards [htn.eventually_lt_const hr] with n hn
  rw [dist_eq_norm]
  apply (mollify_hessian_error hφ.2.continuous x ξ L hL hε (ht n) hn.le hq').trans_lt
  have hK := kernelHessianMass_nonneg d
  calc
    ε*kernelHessianMass d ≤ ε*(kernelHessianMass d+1) := by gcongr; linarith
    _ = δ/2 := by dsimp [ε]; field_simp
    _ < δ := by linarith

end RepulsiveChaos.ConvexProof
