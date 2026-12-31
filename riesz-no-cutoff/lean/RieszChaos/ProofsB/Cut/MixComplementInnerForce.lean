module

public import RieszChaos.ProofsB.Cut.SwcMixForceMoment
public import RieszChaos.ProofsB.Mid.MidForceSplitMeas

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory RieszChaos.Proofs
open scoped ENNReal

set_option maxHeartbeats 650000 in
theorem cut_mix_complement_inner_force (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) :
    ∃ C ≥ 0, ∀ N ≥ 1, ∀ s ∈ Icc 0 D.T, ∀ e : ℝ, 0 < e → e ≤ 1 →
    ∀ d : ℝ, d ≤ 2-D.α → ∀ i : Phase,
      (∫⁻ j, ENNReal.ofReal ‖midInnerForce D.α e (vlasovMeasure (D.F N) s) i j‖
          ∂vlasovMeasure (D.F N) s) ≤ ENNReal.ofReal (C*e^(1+d)) := by
  obtain ⟨C,hC,HC⟩ := cut_swc_mix_kin_bound D hm
  refine ⟨2*C,by positivity,?_⟩
  intro N hN s hs e he he1 d hd i
  let μ := vlasovMeasure (D.F N) s
  let _ : IsProbabilityMeasure μ := D.prob N hN s (profileTimeInterval_subset hs)
  let F (j : Phase) := ind_Kin D.α e (position i-position j)
  let B := C*e^(3-D.α)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hf := HC N hN s hs e he (position i)
  have hmean : ‖∫ j,F j ∂μ‖ ≤ B :=
    (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_le_of_le_ofReal hB hf)
  have hFm : Measurable F := (indd_Kin_meas D.α e).comp (measurable_const.sub measurable_fst)
  calc
    _ ≤ ∫⁻ j, (ENNReal.ofReal ‖F j‖ + ENNReal.ofReal B) ∂μ := by
      refine lintegral_mono fun j => ?_
      rw [← ENNReal.ofReal_add (norm_nonneg _) hB]
      exact ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans (add_le_add le_rfl hmean))
    _ ≤ ENNReal.ofReal B + ENNReal.ofReal B := by
      rw [lintegral_add_left hFm.norm.ennreal_ofReal,lintegral_const,measure_univ,mul_one]
      exact add_le_add hf le_rfl
    _ ≤ _ := by
      rw [← ENNReal.ofReal_add hB hB]
      apply ENNReal.ofReal_le_ofReal
      have hp := Real.rpow_le_rpow_of_exponent_ge he he1 (show 1+d ≤ 3-D.α by linarith)
      unfold B
      nlinarith only [mul_le_mul_of_nonneg_left hp hC]

end RieszChaos.ProofsB
