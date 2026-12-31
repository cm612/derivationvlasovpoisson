module

public import RieszChaos.ProofsB.Cut.SubReadyMixture
public import RieszChaos.ProofsB.Cut.MixJetVisit

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory RieszChaos.Proofs
open scoped InnerProductSpace ENNReal

set_option maxHeartbeats 520000 in
theorem cut_mix_bare_row_all (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ N, 1 ≤ N → ∀ s ∈ profileTimeInterval D.T, ∀ x : Pos,
      (∫⁻ w, ENNReal.ofReal ‖rieszKernel D.α (x-position w)‖ ∂vlasovMeasure (D.F N) s) ≤ C := by
  obtain ⟨_,ν,_,hν,_,H⟩ := cut_mix_profile_envelope D hm
  let _ := hν
  have hα := D.hα
  have hα2 : D.α ≤ 2 := by linarith [D.hd,row_d_nonneg_of_isSignScaleRow D.hrow]
  let B := ∫⁻ x in Metric.ball (0:Pos) 2, ENNReal.ofReal (‖x‖^(-D.α))
  have hB : B < ⊤ := bk_ball_integral_lt_top hα
  refine ⟨B*ν univ+1,ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top hB
    (measure_lt_top _ _),ENNReal.one_lt_top⟩,?_⟩
  intro N hN s hs x
  let μ := vlasovMeasure (D.F N) s
  let _ : IsProbabilityMeasure μ := D.prob N hN s hs
  have hμ : μ ≤ volume.prod ν := H N hN s hs
  let q := fun y => ENNReal.ofReal ‖bkKs D.α 1 (x-y)‖
  have hq : Measurable q := (bk_Ks_measurable D.α 1).comp (measurable_const.sub measurable_id)
  have hqB : (∫⁻ w, q (position w) ∂μ) ≤ B*ν univ := by
    refine (cut_coul_spatial_lintegral_le hμ hq).trans (mul_le_mul' ?_ le_rfl)
    calc
      _ ≤ ∫⁻ y, bkBall D.α 1 (x-y) := lintegral_mono fun y => bk_Ks_le_ball hα 1 (x-y)
      _ = ∫⁻ y, bkBall D.α 1 y := lintegral_sub_left_eq_self (μ := volume) _ _
      _ ≤ B := by
        simpa only [ENNReal.ofReal_one,one_mul] using
          (bk_ball_lintegral hα hα2 (by norm_num : (0:ℝ)<1) le_rfl)
  calc
    _ ≤ ∫⁻ w, q (position w)+1 ∂μ := by
      apply lintegral_mono
      intro w
      let y := x-position w
      by_cases hy : ‖y‖ ≤ 1
      · apply le_add_right
        change ENNReal.ofReal ‖rieszKernel D.α y‖ ≤ ENNReal.ofReal ‖bkKs D.α 1 y‖
        simp [bkKs,ite_eq_left hy]
      · apply le_add_left
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal ((pr_norm_riesz_le hα y).trans
          (Real.rpow_le_one_of_one_le_of_nonpos (le_of_not_ge hy) (neg_nonpos.mpr hα.pos.le)))
    _ ≤ _ := by
      have hp : Measurable (fun w : Phase => q (position w)) := hq.comp measurable_fst
      rw [lintegral_add_left hp]
      simpa using add_le_add hqB (le_refl (1:ℝ≥0∞))

end RieszChaos.ProofsB
