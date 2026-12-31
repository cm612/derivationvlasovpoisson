module

public import RieszChaos.ProofsB.Cut.CoulSliceField
public import RieszChaos.ProofsB.Cut.CoulOuterRows

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory Filter RieszChaos.Proofs
open scoped ENNReal

theorem cut_coul_spatial_lintegral_le {μ : Measure Phase} {ν : Measure Pos}
    [IsFiniteMeasure ν] (hμ : μ ≤ (volume : Measure Pos).prod ν)
    {q : Pos → ℝ≥0∞} (hq : Measurable q) :
    (∫⁻ z : Phase, q (position z) ∂μ) ≤ (∫⁻ x, q x) * ν univ := by
  refine (lintegral_mono' hμ le_rfl).trans_eq ?_
  change (∫⁻ z : Pos × Pos, q z.1 ∂(volume.prod ν)) = _
  have hm : Measurable (fun z : Pos × Pos => q z.1) := hq.comp measurable_fst
  rw [lintegral_prod _ hm.aemeasurable]
  simp only [lintegral_const]
  rw [lintegral_mul_const'' _ hq.aemeasurable, mul_comm]

theorem cut_coul_mixture_pair_rows (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) :
    ∃ C E : ℝ≥0∞, C < ⊤ ∧ E < ⊤ ∧ ∀ N, 1 ≤ N → ∀ s ∈ Icc 0 D.T, ∀ x : Pos,
      (∫⁻ w, ENNReal.ofReal ‖rieszKernel 2 (x-position w)‖ ∂vlasovMeasure (D.F N) s) ≤ C ∧
      ∀ R : ℝ, 0 < R → R ≤ 1 →
      (∫⁻ w, ENNReal.ofReal (‖regularisedKernel 2 D.χ R (x-position w)‖^2)
        ∂vlasovMeasure (D.F N) s) ≤ E * ENNReal.ofReal R⁻¹ := by
  obtain ⟨_,ν,_,hν,_,H⟩ := cut_mix_forest_envelope D hm
  let _ := hν
  have hα : IsRieszExponent (2:ℝ) := by constructor <;> norm_num
  let B := ∫⁻ x in Metric.ball (0:Pos) 2, ENNReal.ofReal (‖x‖^(-(2:ℝ)))
  let W := ∫⁻ x, bkOutW x
  have hB : B < ⊤ := bk_ball_integral_lt_top hα
  have hW : W < ⊤ := bk_outW_integral_lt_top
  refine ⟨B*ν univ+1,W*ν univ+1,?_,?_,?_⟩
  · exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top hB (measure_lt_top _ _),ENNReal.one_lt_top⟩
  · exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top hW (measure_lt_top _ _),ENNReal.one_lt_top⟩
  intro N hN s hs x
  let μ := vlasovMeasure (D.F N) s
  let _ : IsProbabilityMeasure μ := D.prob N hN s (profileTimeInterval_subset hs)
  have hμ : μ ≤ volume.prod ν := H N hN s hs
  constructor
  · let q := fun y => ENNReal.ofReal ‖bkKs 2 1 (x-y)‖
    have hq : Measurable q := (bk_Ks_measurable 2 1).comp (measurable_const.sub measurable_id)
    have hqB : (∫⁻ w, q (position w) ∂μ) ≤ B*ν univ := by
      refine (cut_coul_spatial_lintegral_le hμ hq).trans (mul_le_mul' ?_ le_rfl)
      calc
        _ ≤ ∫⁻ y, bkBall 2 1 (x-y) := lintegral_mono fun y => bk_Ks_le_ball hα 1 (x-y)
        _ = ∫⁻ y, bkBall 2 1 y := lintegral_sub_left_eq_self (μ := volume) _ _
        _ ≤ B := by
          simpa only [ENNReal.ofReal_one,one_mul] using
            (bk_ball_lintegral hα le_rfl (by norm_num : (0:ℝ)<1) le_rfl)
    calc
      _ ≤ ∫⁻ w, q (position w)+1 ∂μ := by
        apply lintegral_mono
        intro w
        let y := x-position w
        by_cases hy : ‖y‖ ≤ 1
        · apply le_add_right
          change ENNReal.ofReal ‖rieszKernel 2 y‖ ≤ ENNReal.ofReal ‖bkKs 2 1 y‖
          simp [bkKs,ite_eq_left hy]
        · apply le_add_left
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal ((pr_norm_riesz_le hα y).trans
            (Real.rpow_le_one_of_one_le_of_nonpos (le_of_not_ge hy) (by norm_num)))
      _ ≤ _ := by
        have hp : Measurable (fun w : Phase => q (position w)) := hq.comp measurable_fst
        rw [lintegral_add_left hp]
        simpa using add_le_add hqB (le_refl (1:ℝ≥0∞))
  · intro R hR hR₁
    let q := fun y => bkAnn R (x-y)
    have hq : Measurable q := (bkAnn_measurable R).comp (measurable_const.sub measurable_id)
    have hqB : (∫⁻ w, q (position w) ∂μ) ≤ (W*ν univ)*ENNReal.ofReal R⁻¹ := by
      have hi := cut_coul_spatial_lintegral_le hμ hq
      have hQ : (∫⁻ y, q y) ≤ ENNReal.ofReal R⁻¹ * W := by
        unfold q W
        rw [lintegral_sub_left_eq_self (μ := volume) (bkAnn R) x]
        exact bk_annulus_lintegral hR hR₁
      exact hi.trans ((mul_le_mul' hQ le_rfl).trans_eq (by ring))
    have hI : (1:ℝ≥0∞) ≤ ENNReal.ofReal R⁻¹ := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by rw [← one_div]; exact (one_le_div hR).2 hR₁)
    calc
      _ ≤ ∫⁻ w, q (position w)+1 ∂μ := by
        apply lintegral_mono
        intro w
        let y := x-position w
        have hb : ‖regularisedKernel 2 D.χ R y‖ ≤ ‖bkKb 2 R y‖ := by
          by_cases hy : R < ‖y‖
          · simpa only [bkKb,ite_eq_left hy] using cut_coul_reg_le D.χ D.hχ hR y
          · rw [regularisedKernel_eq_zero_of_norm_le D.hχ hR (le_of_not_gt hy),norm_zero]
            exact norm_nonneg _
        have hh := ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hb 2)
        exact hh.trans ((bk_Kb_sq_le hα le_rfl hR y).trans
          (add_le_add le_rfl (bkOut_le_one _)))
      _ ≤ (W*ν univ)*ENNReal.ofReal R⁻¹ + ENNReal.ofReal R⁻¹ := by
        have hp : Measurable (fun w : Phase => q (position w)) := hq.comp measurable_fst
        rw [lintegral_add_left hp]
        simpa using add_le_add hqB hI
      _ = _ := by rw [add_mul,one_mul]

end RieszChaos.ProofsB
