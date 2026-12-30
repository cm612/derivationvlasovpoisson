module

public import RieszChaos.ProofsB.Cut.TriOrdinaryTail
public import RieszChaos.ProofsB.Cut.TriTwoUniform
public import RieszChaos.ProofsB.Cut.TriMixedUniform

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory Filter
open scoped ENNReal

/-- Uniform E2 chart and complement bounds for the ordinary score. -/
theorem cut_tri_ordinary_E2 (D : CutTrial) (hD : cut_is_score D) :
    cut_tri_restriction_input D := by
  unfold cut_tri_restriction_input cut_uniform
  filter_upwards [cut_tri_two_good_uniform D hD, cut_tri_mixed_good_uniform D hD] with n htwo hmixed
  intro η hη
  obtain ⟨C₀,hC₀,h₀⟩ := htwo η hη
  obtain ⟨C₁,hC₁,h₁⟩ := hmixed η hη
  have hδ : 0 < η/5 := by positivity
  obtain ⟨C₂,hC₂,h₂⟩ := cut_tri_ordinary_tail D hD hδ
  let C := C₀+C₁+C₂
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [h₀,h₁,h₂,eventually_ge_atTop (1:ℕ)] with N h₀ h₁ h₂ hN
  intro s hs
  let G := cut_tri_good_marks D s N (η/5)
  have hG : MeasurableSet G := cut_tri_good_marks_measurable D hD.1.toBaseProfile s hs N _
  refine ⟨G,hG,?_⟩
  intro i j k hij hk u hu v hv a μ F B
  have hscale : 0 ≤ cut_tri_scale D.row N := by
    have hb := signB_pos D.row hN
    have hm := signm_pos D.row hN
    have hθ := predictionTheta_pos D.row hN hb
    unfold cut_tri_scale
    exact add_nonneg (add_nonneg (add_nonneg (pow_nonneg (signH_pos D.row hN).le 4) (sq_nonneg _))
      (div_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hθ.le _)) (sq_nonneg _)))
      (Real.rpow_nonneg (div_nonneg hb.le hm.le) _)
  have hfactor := cut_tri_factor_nonneg D.row N hN a
  have hpow : 1 ≤ (N : ℝ)^η := Real.one_le_rpow (by exact_mod_cast hN) hη.le
  have hstep {B : ℝ} (hB : B ≤ C) :
      ENNReal.ofReal (B * (N : ℝ)^η * cut_tri_scale D.row N * cut_tri_factor D.row N a) ≤
        ENNReal.ofReal (C * (N : ℝ)^η * cut_tri_scale D.row N * cut_tri_factor D.row N a) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hB (zero_le_one.trans hpow)) hscale) hfactor)
  have hu' : u ∈ Icc 0 (signH D.row N) :=
    ⟨(mul_nonneg (by norm_num) (signm_pos D.row hN).le).trans hu.1,hu.2⟩
  have hv' : v ∈ Icc 0 (signH D.row N) :=
    ⟨(mul_nonneg (by norm_num) (signm_pos D.row hN).le).trans hv.1,hv.2⟩
  refine ⟨?_,?_⟩
  · by_cases ha : a < 2
    · exact (h₀ s hs i j k hij hk u hu v hv a ha).trans (hstep (by dsimp [C]; linarith))
    · have he : a = 2 := by fin_cases a <;> first | rfl | exact (ha (by decide)).elim
      subst a
      exact (h₁ s hs i j k hij hk u hu v hv).trans (hstep (by dsimp [C]; linarith))
  · refine (h₂ s hs n u hu' v hv' i j k a).trans ?_
    apply ENNReal.ofReal_le_ofReal
    change C₂ * _ ≤ C * (N : ℝ)^η * cut_tri_scale D.row N * cut_tri_factor D.row N a
    rw [mul_assoc (C * (N : ℝ)^η)]
    exact mul_le_mul_of_nonneg_right
      ((show C₂ ≤ C by dsimp [C]; linarith).trans
        (by simpa using mul_le_mul_of_nonneg_left hpow hC))
      (mul_nonneg hscale hfactor)

end RieszChaos.ProofsB
