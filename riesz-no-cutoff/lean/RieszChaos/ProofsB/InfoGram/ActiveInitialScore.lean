module

public import RieszChaos.ProofsB.InfoGram.InitialScore
public import RieszChaos.ProofsB.InfoData.PerturbPartition
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The actual normalised active block has the centered bump score -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Topology

set_option maxHeartbeats 800000 in
/-- The active initial profile's score is given by the actual derivative
of its partition function, including at the closed doubled-box faces. -/
theorem infoGram_active_initial_score {M m ell : ℕ} {a : ℝ} {C : ℕ→ℝ}
    {B : Phase→ℝ} {h : Fin ell→Phase→ℝ}
    (H : W1PerturbInput M m ell a C B h) (L : ℝ)
    (η : ParameterSpace ell) (hη : η∈doubledParameterBox a ell)
    (huniq : UniqueDiffWithinAt ℝ (doubledParameterBox a ell) η) :
    ∀ i z, fisherScore (w1PerturbDatum L B h) a η z i =
      h i z - ∫ w,h i w*w1PerturbDatum L B h η w := by
  let F := w1PerturbWeight L B h
  let Q := w1ParamLinear h
  let b (z : Phase) := -japaneseBracket z+Real.sin (L*(velocity z) 0)+B z
  let Z := w1Partition L B h
  let W (ξ : ParameterSpace ell) (z : Phase) := F ξ z • Q z
  let R := C 0*(m:ℝ)^3
  have hR : 0 ≤ R := by dsimp [R]; exact mul_nonneg (H.const_nonneg 0) (by positivity)
  have hF (ξ : ParameterSpace ell) (z : Phase) : F ξ z=Real.exp (b z+Q z ξ) := by
    unfold F w1PerturbWeight b Q
    rw [w1ParamLinear_apply]
  have hqc : Continuous Q := w1ParamLinear_continuous (fun i=>(H.bump_reg i).continuous)
  have hbc : Continuous b := by
    have hv : Continuous (fun z : Phase=>(velocity z) 0) := by unfold velocity; fun_prop
    exact ((continuous_neg.comp japaneseBracket_continuous).add
      (Real.continuous_sin.comp (continuous_const.mul hv))).add H.background_reg.continuous
  have hc (ξ : ParameterSpace ell) : Continuous (F ξ) := by
    rw [show F ξ = fun z=>Real.exp (b z+Q z ξ) from funext (hF ξ)]
    exact Real.continuous_exp.comp (hbc.add (hqc.clm_apply continuous_const))
  have hη' := w1Doubled_subset_open H.a_pos ell hη
  have hfI : Integrable (F η) := by
    apply (w1_perturb_exp_integrable.const_mul (Real.exp (1+4*C 0))).mono'
      (hc η).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun z=>by
      rw [Real.norm_eq_abs,abs_of_pos (by rw [hF]; positivity)]
      exact w1_perturb_open_weight_upper H η hη' L z
  have hw (ξ : ParameterSpace ell) (hξ : ξ∈w1OpenParamBox a ell) (z : Phase) :
      ‖W ξ z‖ ≤ (Real.exp (1+4*C 0)*Real.exp (-japaneseBracket z))*R := by
    rw [show W ξ z=F ξ z•Q z from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (by rw [hF]; positivity)]
    exact mul_le_mul (w1_perturb_open_weight_upper H ξ hξ L z)
      (w1ParamLinear_norm H z) (norm_nonneg _) (by positivity)
  have hWm : AEStronglyMeasurable (W η) volume := ((hc η).smul hqc).aestronglyMeasurable
  have hEnv : Integrable (fun z : Phase=>(Real.exp (1+4*C 0)*Real.exp (-japaneseBracket z))*R) :=
    (w1_perturb_exp_integrable.const_mul _).mul_const _
  have hWi : Integrable (W η) := hEnv.mono' hWm (Filter.Eventually.of_forall (hw η hη'))
  have hZ : HasFDerivAt Z (∫ z,W η z) η := by
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le
      ((w1OpenParamBox_isOpen a ell).mem_nhds hη')
      (Filter.Eventually.of_forall fun ξ=>(hc ξ).aestronglyMeasurable) hfI hWm
      (Filter.Eventually.of_forall fun z ξ hξ=>hw ξ hξ z) hEnv
    filter_upwards with z ξ _
    have he := ((Q z).hasFDerivAt (x:=ξ).const_add (b z)).exp
    have hEq : (fun x=>F x z) = fun x=>Real.exp (b z+Q z x) := funext fun x=>hF x z
    rw [hEq]
    change HasFDerivAt _ (F ξ z • Q z) ξ
    rw [hF]
    exact he
  have hZp : 0 < Z η := MeasureTheory.integral_exp_pos hfI
  have hZd : HasFDerivWithinAt (fun ξ=>Real.log (Z ξ))
      ((Z η)⁻¹ • (∫ z,W η z)) (doubledParameterBox a ell) η :=
    (hZ.log hZp.ne').hasFDerivWithinAt
  refine infoGram_initial_score _ a η h b (fun ξ=>Real.log (Z ξ)) _ hη huniq ?_ hZd ?_
  · intro ξ hξ z
    have hZξ : 0 < Z ξ := by
      obtain ⟨p,_,hp⟩ := w1_partition_taylor H L
      exact (hp ξ (w1Doubled_subset_open H.a_pos ell hξ)).1
    change Real.log (F ξ z / Z ξ)=_
    rw [Real.log_div (by rw [hF]; exact (Real.exp_pos _).ne') hZξ.ne',hF,Real.log_exp]
    rfl
  · intro i
    change (Z η)⁻¹*((∫ z,W η z) (EuclideanSpace.single i (1:ℝ))) = _
    rw [ContinuousLinearMap.integral_apply hWi,← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z=>by
      have hQ : Q z (EuclideanSpace.single i (1:ℝ)) = h i z := by
        rw [w1ParamLinear_apply]
        simp [PiLp.single_apply,Finset.sum_ite_eq']
      change (Z η)⁻¹*(F η z*Q z (EuclideanSpace.single i (1:ℝ))) =
        h i z*(F η z / Z η)
      rw [hQ]
      rw [div_eq_mul_inv]
      ring

end RieszChaos.ProofsB
