module

public import RieszChaos.ProofsB.Cut.TriChart
public import RieszChaos.ProofsB.Cut.ChartSpatial

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped ENNReal

/-- Two-prediction estimate in terms of the actual local radial majorants.
This form accepts polynomial symbols on the marked good restriction. -/
theorem cut_tri_two_radial_chart {V : Type*} [MeasurableSpace V]
    (D : CutTrial) (n N : ℕ) (s : ℝ) (i j k a b : Fin N) (u v : ℝ)
    (μ : Measure (Config N)) (ν : Measure V) (w : Config N → V) (hw : Measurable w)
    (J : V → ℝ≥0∞) (hJ : Measurable J) (q A : ℝ≥0∞) (hN : 1 ≤ N) :
    let Y := fun Z => (w Z, cut_tree_position D n N s i j u Z, cut_tree_position D n N s i k v Z)
    let L₀ := fun Z => cut_raw D n N s i j u Z
    let L₁ := fun Z => cut_raw D n N s i k v Z
    let K := cut_tree_radial (signRstar D.row N) D.row.d
    (∀ᵐ Z ∂μ, ENNReal.ofReal |L₀ Z| ≤ A * K (Y Z).2.1) →
    (∀ᵐ Z ∂μ, ENNReal.ofReal |L₁ Z| ≤ A * K (Y Z).2.2) →
    (∀ᵐ Z ∂μ, L₀ Z ≠ 0 → L₁ Z ≠ 0 → ENNReal.ofReal (switchS D.row N (Z a) (Z b)) ≤ J (w Z)) →
    (μ.map Y ≤ q • ν.prod ((volume : Measure Pos).prod volume)) →
    let d : ℝ := D.row.d
    (∫⁻ Z, ENNReal.ofReal (|L₀ Z| * |L₁ Z| * switchS D.row N (Z a) (Z b)) ∂μ) ≤
      (q * ∫⁻ w, J w ∂ν) *
        (A * ENNReal.ofReal ((4 * Real.pi * (2 : ℝ)^(1+d) / (1+d)) * signRstar D.row N ^ (1+d)))^2 := by
  intro Y L₀ L₁ K h₀ h₁ hJb hchart d
  have hY : Measurable Y := hw.prodMk ((cut_chart_Y_meas D n N s i j u).prodMk
    (cut_chart_Y_meas D n N s i k v))
  have hK : Measurable K :=
    (measurable_norm.pow_const _).ennreal_ofReal.indicator Metric.isOpen_ball.measurableSet
  have hKp : Measurable (fun p : Pos × Pos => K p.1 * K p.2) :=
    (hK.comp measurable_fst).mul (hK.comp measurable_snd)
  have hpoint : ∀ᵐ Z ∂μ,
      ENNReal.ofReal (|L₀ Z| * |L₁ Z| * switchS D.row N (Z a) (Z b)) ≤
        A^2 * (J (Y Z).1 * (K (Y Z).2.1 * K (Y Z).2.2)) := by
    filter_upwards [h₀,h₁,hJb] with Z h₀ h₁ hJb
    by_cases hZ₀ : L₀ Z = 0
    · simp [hZ₀]
    by_cases hZ₁ : L₁ Z = 0
    · simp [hZ₁]
    rw [ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (abs_nonneg _)), ENNReal.ofReal_mul (abs_nonneg _)]
    exact (mul_le_mul' (mul_le_mul' h₀ h₁) (hJb hZ₀ hZ₁)).trans_eq (by rw [pow_two]; ac_rfl)
  refine (cut_tri_chart_product μ ν _ Y hY J _ hJ hKp hchart hpoint).trans_eq ?_
  rw [lintegral_prod_mul hK.aemeasurable hK.aemeasurable,
    cut_tree_radial_integral (signRstar_pos D.row hN) (row_d_nonneg_of_isSignScaleRow D.hrow),
    pow_two, pow_two]
  dsimp [d]
  ac_rfl

end RieszChaos.ProofsB
