module

public import RieszChaos.ProofsB.Cut.ChartTrial
public import RieszChaos.ProofsB.S2.S2CondMCore

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

noncomputable def cut_chart_weight (C : ℝ) (v : Pos) :=
  ENNReal.ofReal (C * (1 + ‖v‖^2)^(-4:ℝ))

theorem cut_chart_weight_meas (C : ℝ) : Measurable (cut_chart_weight C) := by
  unfold cut_chart_weight
  fun_prop

theorem cut_chart_weight_bound {C : ℝ} (hC : 0 ≤ C) (v : Pos) :
    cut_chart_weight C v ≤ ENNReal.ofReal C := by
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_of_le_one_right hC (Real.rpow_le_one_of_one_le_of_nonpos
    (le_add_of_nonneg_right (sq_nonneg _)) (by norm_num))

theorem cut_chart_weight_finite (C : ℝ) :
    IsFiniteMeasure ((volume : Measure Pos).withDensity (cut_chart_weight C)) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  refine lt_of_le_of_lt (lintegral_mono ?_) (s2_integrable_vel_majorant.const_mul C).2
  intro v
  simp only [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

theorem cut_chart_ordinary_weight (D : CutTrial) (hf : BaseProfile D.α D.T D.g)
    (hF : ∀ N, D.F N = D.g) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ N s, s ∈ Icc 0 D.T → ∀ z, ENNReal.ofReal (D.F N s z) ≤ cut_chart_weight C (velocity z) := by
  obtain ⟨C,hC,h⟩ := s2_f_velocity_bound hf
  refine ⟨C,hC,fun N s hs z => ?_⟩
  rw [hF]
  have hs' : s ∈ profileTimeInterval D.T := ⟨hs.1, by linarith [hs.2]⟩
  exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans
    (by simpa only [Real.norm_eq_abs,velocity] using h s hs' z.1 z.2))

end RieszChaos.ProofsB
