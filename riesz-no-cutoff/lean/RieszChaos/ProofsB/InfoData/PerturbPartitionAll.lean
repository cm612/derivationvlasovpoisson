module
public import RieszChaos.ProofsB.InfoData.PerturbPartition

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Finset ContinuousMultilinearMap
open scoped ContDiff

/-- The exact integral of each exponential affine jet is a Taylor
series for the partition, with relative derivative bounds independent
of the parameter dimension. -/
theorem w1_partition_taylor_all {M m ell : ℕ} {a : ℝ} {C : ℕ→ℝ}
    {B : Phase→ℝ} {h : Fin ell→Phase→ℝ}
    (H : W1PerturbInput M m ell a C B h) (L : ℝ) :
    ∃ p : ParameterSpace ell→FormalMultilinearSeries ℝ (ParameterSpace ell) ℝ,
      HasFTaylorSeriesUpToOn (⊤:ℕ∞) (w1Partition L B h) p (w1OpenParamBox a ell) ∧
      ∀ η∈w1OpenParamBox a ell, 0<w1Partition L B h η ∧
        ∀ j : ℕ,‖p η j‖≤(C 0*(m:ℝ)^3)^j*w1Partition L B h η := by
  let b (z : Phase) := -japaneseBracket z+Real.sin (L*(velocity z) 0)+B z
  let Q := w1ParamLinear h
  let F (η : ParameterSpace ell) (z : Phase) := w1PerturbWeight L B h η z
  let p (η : ParameterSpace ell) (z : Phase) := w1ExpAffineJet (b z) (Q z) η
  let R := C 0*(m:ℝ)^3
  let bound (j : ℕ) (z : Phase) := (Real.exp (1+4*C 0)*R^j)*Real.exp (-japaneseBracket z)
  have hR : 0≤R := by unfold R; exact mul_nonneg (H.const_nonneg 0) (by positivity)
  have hF (η : ParameterSpace ell) (z : Phase) : F η z=Real.exp (b z+Q z η) := by
    unfold F w1PerturbWeight b Q
    rw [w1ParamLinear_apply]
  have hQc : Continuous Q := w1ParamLinear_continuous (fun i=>(H.bump_reg i).continuous)
  have hbc : Continuous b := by
    have hv : Continuous (fun z : Phase=>(velocity z) 0) := by unfold velocity; fun_prop
    exact ((continuous_neg.comp japaneseBracket_continuous).add
      (Real.continuous_sin.comp (continuous_const.mul hv))).add H.background_reg.continuous
  have hpc (η : ParameterSpace ell) (j : ℕ) : Continuous (fun z=>p η z j) := by
    have hM : Continuous (fun z=>w1LinPower (Q z) j) := by
      unfold w1LinPower
      exact (ContinuousMultilinearMap.compContinuousLinearMapLRight
        (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin j) ℝ)).cont.comp
          (continuous_pi fun _=>hQc)
    exact (Real.continuous_exp.comp (hbc.add (hQc.clm_apply continuous_const))).smul hM
  have hrel (η : ParameterSpace ell) (z : Phase) (j : ℕ) :
      ‖p η z j‖≤F η z*R^j := by
    unfold p
    refine (w1_expAffine_jet_norm _ _ _ _).trans ?_
    rw [←hF η z]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (w1ParamLinear_norm H z) _) (Real.exp_pos _).le
  have hbound (z : Phase) (η : ParameterSpace ell) (hη : η∈w1OpenParamBox a ell) (j : ℕ) :
      ‖p η z j‖≤bound j z := by
    refine (hrel η z j).trans ?_
    calc
      _ ≤ (Real.exp (1+4*C 0)*Real.exp (-japaneseBracket z))*R^j :=
        mul_le_mul_of_nonneg_right (w1_perturb_open_weight_upper H η hη L z) (by positivity)
      _ = _ := by unfold bound; ring
  have hbind (j : ℕ) : Integrable (bound j) := w1_perturb_exp_integrable.const_mul _
  have hT : HasFTaylorSeriesUpToOn (⊤:ℕ∞) (w1Partition L B h)
      (fun η j=>∫ z,p η z j) (w1OpenParamBox a ell) := by
    apply hasFTaylorSeriesUpToOn_integral_of_le_bound (bound:=bound) (p:=p)
      (w1OpenParamBox_isOpen a ell)
    · exact fun η _ j _=>(hpc η j).aestronglyMeasurable
    · exact ae_of_all _ fun z η hη j _=>hbound z η hη j
    · exact fun j _=>hbind j
    · filter_upwards with z
      have ht := w1_expAffine_taylor (b z) (Q z)
      refine (ht.mono (subset_univ _)).congr ?_
      exact fun η _=>hF η z
  refine ⟨_,hT,?_⟩
  intro η hη
  have hFint : Integrable (F η) := by
    have hc : Continuous (F η) := by
      rw [show F η=fun z=>Real.exp (b z+Q z η) from funext (hF η)]
      exact Real.continuous_exp.comp (hbc.add (hQc.clm_apply continuous_const))
    refine (w1_perturb_exp_integrable.const_mul (Real.exp (1+4*C 0))).mono'
      hc.aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_pos (show 0<F η z by rw [hF]; exact Real.exp_pos _)]
    exact w1_perturb_open_weight_upper H η hη L z
  have hZ : 0<w1Partition L B h η := by
    unfold w1Partition
    exact MeasureTheory.integral_exp_pos hFint
  refine ⟨hZ,?_⟩
  intro j
  have hpint : Integrable (fun z=>p η z j) :=
    (hbind j).mono' (hpc η j).aestronglyMeasurable (ae_of_all _ fun z=>hbound z η hη j)
  calc
    _ ≤ ∫ z,‖p η z j‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z,F η z*R^j := integral_mono hpint.norm (hFint.mul_const _) (hrel η · j)
    _ = R^j*w1Partition L B h η := by rw [integral_mul_const,mul_comm]; rfl


end RieszChaos.ProofsB
