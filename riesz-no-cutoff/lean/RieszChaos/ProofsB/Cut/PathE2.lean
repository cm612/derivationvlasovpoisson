module
public import RieszChaos.ProofsB.Cut.PathTriangleTail
public import RieszChaos.ProofsB.Cut.PathTwoUniform
public import RieszChaos.ProofsB.Cut.PathMixedUniform

public import RieszChaos.ProofsB.Cut.ForestSymbolLocal
public import RieszChaos.ProofsB.Cut.TriPolynomialTail
public import RieszChaos.ProofsB.Cut.TriPolyTwoUniform
public import RieszChaos.ProofsB.Cut.TriPolyMixedUniform

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory Filter
open scoped ENNReal

/-- Uniform E2 chart and complement bounds for a polynomial symbol under
the ordinary sampling law. -/
theorem cut_path_tri_polynomial_E2 (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (hloc : cut_path_local_at D) (hamp0 : cut_path_amplitude_at D) (htail : cut_path_tail_at D) : cut_tri_restriction_input D := by
  unfold cut_tri_restriction_input cut_uniform
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  intro η hη
  let ε := η / 5
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨δ,hδ,hδε,Ca,hCa,hamp⟩ := hloc hε
  have ha' : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ i j : Fin N, i ≠ j →
      ∀ Z ∈ cut_tri_good_marks D s N δ, ∀ t ∈ Icc 0 (signH D.row N),
        ENNReal.ofReal |cut_raw D n N s i j t Z| ≤ ENNReal.ofReal (Ca * (N : ℝ)^ε) *
          cut_tree_radial (signRstar D.row N) D.row.d (cut_tree_position D n N s i j t Z) := by
    filter_upwards [hamp] with N H
    intro s hs i j hij Z hZ t ht
    exact H s hs n hn i j Z hij hZ t ht
  obtain ⟨C₀,hC₀,h₀⟩ := cut_path_tri_two_poly_uniform D hm hn hδ hCa ha'
  obtain ⟨C₁,hC₁,h₁⟩ := cut_path_tri_mixed_poly_uniform D hm hn hδ hCa ha'
  obtain ⟨C₂,hC₂,h₂⟩ := cut_path_tri_polynomial_tail D hamp0 htail hδ
  let C := C₀+C₁+C₂
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [h₀,h₁,h₂,eventually_ge_atTop (1:ℕ)] with N h₀ h₁ h₂ hN
  intro s hs
  let G := cut_tri_good_marks D s N δ
  have hG : MeasurableSet G := cut_path_marks_measurable D (cut_path_trial D) s hs N _
  refine ⟨G,hG,?_⟩
  intro i j k hij hk u hu v hv ℓ μ F B
  have hscale : 0 ≤ cut_tri_scale D.row N := by
    have hb := signB_pos D.row hN
    have hm := signm_pos D.row hN
    have hθ := predictionTheta_pos D.row hN hb
    unfold cut_tri_scale
    exact add_nonneg (add_nonneg (add_nonneg (pow_nonneg (signH_pos D.row hN).le 4) (sq_nonneg _))
      (div_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hθ.le _)) (sq_nonneg _)))
      (Real.rpow_nonneg (div_nonneg hb.le hm.le) _)
  have hfactor := cut_tri_factor_nonneg D.row N hN ℓ
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpow : 1 ≤ (N : ℝ)^η := Real.one_le_rpow hN1 hη.le
  have hstep {B e : ℝ} (hB₀ : 0 ≤ B) (hB : B ≤ C) (he : e ≤ η) :
      ENNReal.ofReal (B * (N : ℝ)^e * cut_tri_scale D.row N * cut_tri_factor D.row N ℓ) ≤
        ENNReal.ofReal (C * (N : ℝ)^η * cut_tri_scale D.row N * cut_tri_factor D.row N ℓ) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul hB (Real.rpow_le_rpow_of_exponent_le hN1 he) (by positivity) hC) hscale) hfactor)
  have hu' : u ∈ Icc 0 (signH D.row N) :=
    ⟨(mul_nonneg (by norm_num) (signm_pos D.row hN).le).trans hu.1,hu.2⟩
  have hv' : v ∈ Icc 0 (signH D.row N) :=
    ⟨(mul_nonneg (by norm_num) (signm_pos D.row hN).le).trans hv.1,hv.2⟩
  refine ⟨?_,?_⟩
  · by_cases hℓ : ℓ < 2
    · exact (h₀ s hs i j k hij hk u hu v hv ℓ hℓ).trans
        (hstep hC₀ (by dsimp [C]; linarith) (by dsimp [ε] at hδε ⊢; linarith))
    · have he : ℓ = 2 := by fin_cases ℓ <;> first | rfl | exact (hℓ (by decide)).elim
      subst ℓ
      exact (h₁ s hs i j k hij hk u hu v hv).trans
        (hstep hC₁ (by dsimp [C]; linarith) (by dsimp [ε] at hδε ⊢; linarith))
  · refine (h₂ s hs n hn i j k hij hk u hu' v hv' ℓ).trans ?_
    apply ENNReal.ofReal_le_ofReal
    change C₂ * _ ≤ C * (N : ℝ)^η * cut_tri_scale D.row N * cut_tri_factor D.row N ℓ
    rw [mul_assoc (C * (N : ℝ)^η)]
    exact mul_le_mul_of_nonneg_right
      ((show C₂ ≤ C by dsimp [C]; linarith).trans
        (by simpa using mul_le_mul_of_nonneg_left hpow hC))
      (mul_nonneg hscale hfactor)

end RieszChaos.ProofsB
