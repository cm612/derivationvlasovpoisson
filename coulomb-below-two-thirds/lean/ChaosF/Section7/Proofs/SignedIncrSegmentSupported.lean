module

public import ChaosF.Section7.Proofs.SignedIncrSegmentCapAssembly
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory
open scoped ENNReal RealInnerProductSpace

/-- The segment cap only needs score control at nonzero differences,
and uses the extended norm to avoid pointwise slice integrability
assumptions at singular segment crossings. -/
theorem signed_incr_segment_cap_supported
    (μ : Measure ℝ) [SigmaFinite μ] (Y Q V D : ℝ → Pos) (K : Pos → Pos)
    (B H J : ℝ) (hB : 0≤B) (hH : 0≤H) (hJ : 0≤J)
    (hq : ∀ᵐ t ∂μ, ‖Q t‖≤B) (hv : ∀ᵐ t ∂μ, D t≠0 → ‖V t‖≤H)
    (hseg : ∀ᵐ t ∂μ, D t = ∫ θ in Icc (0:ℝ) 1, fderiv ℝ K (Y t+θ • Q t) (Q t))
    (hI : Integrable (fun t => inner ℝ (D t) (V t)) μ)
    (hmeas : AEMeasurable (fun p : ℝ×ℝ => ENNReal.ofReal ‖fderiv ℝ K (Y p.1+p.2 • Q p.1)‖)
      (μ.prod (volume.restrict (Icc (0:ℝ) 1))))
    (hinner : ∀ θ∈Icc (0:ℝ) 1, (∫⁻ t, ENNReal.ofReal ‖fderiv ℝ K (Y t+θ • Q t)‖ ∂μ) ≤ ENNReal.ofReal J) :
    |∫ t, inner ℝ (D t) (V t) ∂μ| ≤ H*B*J := by
  let I := Icc (0:ℝ) 1
  let ν := volume.restrict I
  let G := fun (t θ : ℝ) => ENNReal.ofReal ‖fderiv ℝ K (Y t+θ • Q t)‖
  have hP : ∀ᵐ t ∂μ, ENNReal.ofReal |inner ℝ (D t) (V t)| ≤
      ENNReal.ofReal (H*B)*(∫⁻ θ,G t θ ∂ν) := by
    filter_upwards [hq,hv,hseg] with t hqt hvt hst
    by_cases hz : D t=0
    · simp only [hz,inner_zero_left,abs_zero,ENNReal.ofReal_zero,zero_le]
    calc
      _ ≤ ENNReal.ofReal (H*‖D t‖) :=
        ENNReal.ofReal_le_ofReal ((abs_real_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_left (hvt hz) (norm_nonneg _)).trans_eq (mul_comm _ _)))
      _ = ENNReal.ofReal H * ‖D t‖ₑ := by rw [ENNReal.ofReal_mul hH,ofReal_norm]
      _ ≤ ENNReal.ofReal H*(∫⁻ θ,ENNReal.ofReal ‖fderiv ℝ K (Y t+θ • Q t) (Q t)‖ ∂ν) := by
        rw [hst]
        simp only [ofReal_norm]
        gcongr
        exact eNorm_integral_le_lintegral_eNorm _
      _ ≤ ENNReal.ofReal H*(∫⁻ θ,ENNReal.ofReal B*G t θ ∂ν) := by
        gcongr with θ
        rw [←ENNReal.ofReal_mul hB]
        exact ENNReal.ofReal_le_ofReal (((fderiv ℝ K (Y t+θ • Q t)).le_opNorm (Q t)).trans
          ((mul_le_mul_of_nonneg_left hqt (norm_nonneg _)).trans_eq (mul_comm _ _)))
      _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,←mul_assoc,←ENNReal.ofReal_mul hH]
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0≤H*B*J)).mp
  calc
    _ ≤ ENNReal.ofReal (∫ t,|inner ℝ (D t) (V t)| ∂μ) := ENNReal.ofReal_le_ofReal (abs_integral_le_integral_abs)
    _ = ∫⁻ t,ENNReal.ofReal |inner ℝ (D t) (V t)| ∂μ :=
      ofReal_integral_eq_lintegral_ofReal hI.abs (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
    _ ≤ ∫⁻ t,ENNReal.ofReal (H*B)*(∫⁻ θ,G t θ ∂ν) ∂μ := lintegral_mono_ae hP
    _ = ENNReal.ofReal (H*B)*(∫⁻ θ,∫⁻ t,G t θ ∂μ ∂ν) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_lintegral_swap hmeas]
    _ ≤ ENNReal.ofReal (H*B)*(∫⁻ _ : ℝ,ENNReal.ofReal J ∂ν) := by
      apply mul_le_mul' le_rfl
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
      exact hinner θ hθ
    _ = _ := by
      have hν : ν univ = 1 := by simp [ν,I,Real.volume_Icc]
      rw [lintegral_const,hν,mul_one,←ENNReal.ofReal_mul (by positivity : 0≤H*B)]

end ChaosF.S7
