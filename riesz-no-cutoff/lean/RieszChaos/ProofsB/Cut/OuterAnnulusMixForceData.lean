module

public import RieszChaos.ProofsB.IndDbMeas
public import RieszChaos.ProofsB.VarSup.ProcessOuterRad

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory RieszChaos.Proofs

set_option maxHeartbeats 630000 in
theorem cut_outer_mix_kout_fixed {α b s : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hb : 0 < b) [IsProbabilityMeasure (vlasovMeasure f s)] :
    let U := ind_kout α f b s
    (∀ x : Pos, ∀ k : Phase, Differentiable ℝ (fun v : Pos => U (x,v) k)) ∧
      Measurable (Function.uncurry U) ∧
      (∀ q : Phase × Phase, fderiv ℝ (fun v : Pos => U (q.1.1,v) q.2) q.1.2 = 0) ∧
      (∀ i k, ‖U i k‖ ≤ b^(-α)+b^(-α)) ∧
      ∀ i, Integrable (U i) (vlasovMeasure f s) ∧
        (∫ k, U i k ∂vlasovMeasure f s) = 0 := by
  intro U
  let μ := vlasovMeasure f s
  let F (i k : Phase) := ind_Kout α b (position i-position k)
  let B := b^(-α)
  have hB : 0 ≤ B := Real.rpow_nonneg hb.le _
  have hF (i k : Phase) : ‖F i k‖ ≤ B := by
    unfold F ind_Kout ind_Kin
    split_ifs with hz
    · rw [sub_self,norm_zero]
      exact hB
    · rw [sub_zero,norm_rieszKernel α (norm_pos_iff.mp (hb.trans (lt_of_not_ge hz)))]
      exact Real.rpow_le_rpow_of_nonpos hb (le_of_not_ge hz) (by linarith [hα.one_lt])
  have hFi (i : Phase) : Integrable (F i) μ :=
    Integrable.of_bound ((inddb_Kout_meas α b).comp (measurable_const.sub measurable_fst)).aestronglyMeasurable
      B (ae_of_all _ (hF i))
  refine ⟨fun x k => ?_,inddb_ind_kout_meas α b,fun q => ?_,fun i k => ?_,fun i => ?_⟩
  · change Differentiable ℝ (fun _ : Pos => U (x,0) k)
    exact differentiable_const _
  · change fderiv ℝ (fun _ : Pos => U q.1 q.2) q.1.2 = 0
    simp
  · have havg : ‖∫ w, F i w ∂μ‖ ≤ B := by
      refine (norm_integral_le_integral_norm _).trans ?_
      simpa only [integral_const,probReal_univ,one_smul] using
        integral_mono (hFi i).norm (integrable_const B) (hF i)
    exact (norm_sub_le (F i k) (∫ w, F i w ∂μ)).trans (add_le_add (hF i k) havg)
  · change Integrable (fun k => F i k - (∫ w, F i w ∂μ)) μ ∧ _
    refine ⟨(hFi i).sub (integrable_const _),?_⟩
    change (∫ k, F i k - (∫ w, F i w ∂μ) ∂μ) = 0
    rw [integral_sub (hFi i) (integrable_const _),integral_const,probReal_univ,one_smul,sub_self]

end RieszChaos.ProofsB
