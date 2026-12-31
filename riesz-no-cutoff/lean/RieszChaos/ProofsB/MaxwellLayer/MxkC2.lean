module

public import RieszChaos.ProofsB.MaxwellLayer.MxkC
public import RieszChaos.ProofsB.MaxwellLayer.MxeB

/-! # Step C: the bound `StepC` for the centred pair average of `c(x) - c(x')` against `K` -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw

theorem mxk_c : StepC := by
  unfold StepC
  intro T f h c hc hk
  obtain ⟨k, C, hC, hbd⟩ := hk
  obtain ⟨Cm, hCm, hM2⟩ := mxk_M2 h k
  refine ⟨(1 + (ENNReal.ofReal (C ^ 2) * Cm).toReal) / 2, by positivity, ?_⟩
  intro N hN s hs
  have hsT : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2, h.hT]⟩
  obtain ⟨Φ, hΦ⟩ := mxe_frame h
  have : IsProbabilityMeasure (vlasovMeasure f s) := mxe_prob h hΦ hsT
  have hPm := mxkKerC_measurable hc.continuous
  have hPs := mxkKerC_symm c
  have hpt := mxkKerC_sq_le_ennreal hc hC hbd
  have hmass : ∫⁻ p : Phase × Phase, ENNReal.ofReal (C ^ 2) *
      (ENNReal.ofReal ((1 + ‖p.1.1‖) ^ (2 * k)) * (ENNReal.ofReal ((1 + ‖p.2.1‖) ^ (2 * k)) *
        ENNReal.ofReal (‖p.1.1 - p.2.1‖ ^ (-(2 : ℝ)))))
        ∂((vlasovMeasure f s).prod (vlasovMeasure f s)) ≤ ENNReal.ofReal (C ^ 2) * Cm := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul' le_rfl (hM2 s hsT)
  have hP2 : Integrable (fun p : Phase × Phase => mxkKerC c p.1 p.2 ^ 2)
      ((vlasovMeasure f s).prod (vlasovMeasure f s)) := by
    refine ⟨(hPm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p => sq_nonneg _)]
    calc ∫⁻ p, ENNReal.ofReal (mxkKerC c p.1 p.2 ^ 2) ∂((vlasovMeasure f s).prod (vlasovMeasure f s))
        ≤ ∫⁻ p, ENNReal.ofReal (C ^ 2) * (ENNReal.ofReal ((1 + ‖p.1.1‖) ^ (2 * k)) *
            (ENNReal.ofReal ((1 + ‖p.2.1‖) ^ (2 * k)) *
              ENNReal.ofReal (‖p.1.1 - p.2.1‖ ^ (-(2 : ℝ)))))
            ∂((vlasovMeasure f s).prod (vlasovMeasure f s)) :=
          lintegral_mono (fun p => hpt p.1 p.2)
      _ ≤ ENNReal.ofReal (C ^ 2) * Cm := hmass
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hCm
  have hsec2 : ∀ z : Phase, Integrable (fun w => mxkKerC c z w ^ 2) (vlasovMeasure f s) := by
    intro z
    have hm1 : Measurable (fun w : Phase => mxkKerC c z w ^ 2) :=
      (hPm.comp (measurable_const.prodMk measurable_id)).pow_const 2
    refine ⟨hm1.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun w => sq_nonneg _)]
    obtain ⟨C1, hC1, hM1⟩ := mxk_M1 h k
    have hpt1 : ∀ w : Phase, ENNReal.ofReal (mxkKerC c z w ^ 2) ≤
        ENNReal.ofReal (C ^ 2 * (1 + ‖z.1‖) ^ (2 * k)) *
          (ENNReal.ofReal ((1 + ‖w.1‖) ^ (2 * k)) * ENNReal.ofReal (‖z.1 - w.1‖ ^ (-(2 : ℝ)))) := by
      intro w
      refine (hpt z w).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_mul (by positivity)]
      ring
    calc ∫⁻ w, ENNReal.ofReal (mxkKerC c z w ^ 2) ∂(vlasovMeasure f s)
        ≤ ∫⁻ w, ENNReal.ofReal (C ^ 2 * (1 + ‖z.1‖) ^ (2 * k)) *
            (ENNReal.ofReal ((1 + ‖w.1‖) ^ (2 * k)) * ENNReal.ofReal (‖z.1 - w.1‖ ^ (-(2 : ℝ))))
            ∂(vlasovMeasure f s) := lintegral_mono hpt1
      _ = ENNReal.ofReal (C ^ 2 * (1 + ‖z.1‖) ^ (2 * k)) * ∫⁻ w,
            (ENNReal.ofReal ((1 + ‖w.1‖) ^ (2 * k)) * ENNReal.ofReal (‖z.1 - w.1‖ ^ (-(2 : ℝ))))
            ∂(vlasovMeasure f s) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (C ^ 2 * (1 + ‖z.1‖) ^ (2 * k)) * C1 :=
          mul_le_mul' le_rfl (hM1 s hsT z.1)
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC1
  have hrow : ∀ z : Phase, Integrable (fun w => mxkKerC c z w) (vlasovMeasure f s) := by
    intro z
    refine Integrable.mono' (((hsec2 z).add (integrable_const (1 : ℝ))).div_const 2)
      (hPm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs]
    exact mxk_abs_le_sq _
  have hcol : ∀ z' : Phase, Integrable (fun w => mxkKerC c w z') (vlasovMeasure f s) := by
    intro z'
    refine (hrow z').congr (ae_of_all _ fun w => ?_)
    exact hPs z' w
  have hP : Integrable (Function.uncurry (mxkKerC c)) ((vlasovMeasure f s).prod (vlasovMeasure f s)) :=
    mxk_L1_of_L2 hPm hP2
  have hB2 := mxk_second_integrable (μ := vlasovMeasure f s) hN hPm hsec2 hPs hP2
  have hBint := (mxk_first (μ := vlasovMeasure f s) hN hPm hP hrow hcol).1
  have hsec := mxk_second (μ := vlasovMeasure f s) hN hPm hPs hsec2 hP2
  have hD : ∫ p : Phase × Phase, mxkKerC c p.1 p.2 ^ 2 ∂((vlasovMeasure f s).prod (vlasovMeasure f s))
      ≤ (ENNReal.ofReal (C ^ 2) * Cm).toReal := by
    have hm2 : Measurable (fun p : Phase × Phase => mxkKerC c p.1 p.2 ^ 2) := hPm.pow_const 2
    have hnn : 0 ≤ᵐ[(vlasovMeasure f s).prod (vlasovMeasure f s)]
        (fun p : Phase × Phase => mxkKerC c p.1 p.2 ^ 2) :=
      ae_of_all _ fun p => sq_nonneg _
    rw [integral_eq_lintegral_of_nonneg_ae hnn hm2.aestronglyMeasurable]
    apply ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hCm).ne
    calc ∫⁻ p, ENNReal.ofReal (mxkKerC c p.1 p.2 ^ 2) ∂((vlasovMeasure f s).prod (vlasovMeasure f s))
        ≤ _ := lintegral_mono (fun p => hpt p.1 p.2)
      _ ≤ ENNReal.ofReal (C ^ 2) * Cm := hmass
  have hlaw : productLaw f s N = Measure.pi (fun _ : Fin N => vlasovMeasure f s) := rfl
  rw [hlaw]
  change Integrable (fun Z : Config N => pairKernelAverage
      (separatelyCentredKernel (vlasovMeasure f s) (mxkKerC c)) Z)
      (Measure.pi fun _ : Fin N => vlasovMeasure f s) ∧
    ∫ Z : Config N, |pairKernelAverage (separatelyCentredKernel (vlasovMeasure f s) (mxkKerC c)) Z|
      ∂(Measure.pi fun _ : Fin N => vlasovMeasure f s) ≤ _
  refine ⟨hBint, ?_⟩
  have h1 : ∫ Z : Config N, |pairKernelAverage (separatelyCentredKernel (vlasovMeasure f s) (mxkKerC c)) Z|
      ∂(Measure.pi fun _ : Fin N => vlasovMeasure f s)
      ≤ ∫ Z : Config N, (pairKernelAverage (separatelyCentredKernel (vlasovMeasure f s) (mxkKerC c)) Z ^ 2 + 1) / 2
      ∂(Measure.pi fun _ : Fin N => vlasovMeasure f s) :=
    integral_mono hBint.abs ((hB2.add (integrable_const (1 : ℝ))).div_const 2) (fun Z => mxk_abs_le_sq _)
  have h2 : ∫ Z : Config N, (pairKernelAverage (separatelyCentredKernel (vlasovMeasure f s) (mxkKerC c)) Z ^ 2 + 1) / 2
      ∂(Measure.pi fun _ : Fin N => vlasovMeasure f s)
      = ((∫ Z : Config N, pairKernelAverage (separatelyCentredKernel (vlasovMeasure f s) (mxkKerC c)) Z ^ 2
          ∂(Measure.pi fun _ : Fin N => vlasovMeasure f s)) + 1) / 2 := by
    rw [integral_div, integral_add hB2 (integrable_const _)]
    simp
  linarith [h1, h2, hsec, hD]

end RieszChaos.ProofsB.Mxw
