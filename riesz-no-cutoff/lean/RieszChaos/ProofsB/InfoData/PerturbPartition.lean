module
public import RieszChaos.ProofsB.InfoData.PerturbAffineJets
public import RieszChaos.ProofsB.InfoData.PerturbInitial
public import Mathlib.Analysis.Calculus.TangentCone.Real

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Finset ContinuousMultilinearMap
open scoped ContDiff

/-- The affine parameter covector, with a dimension-free bound
because the active bumps have the pointwise summed bound. -/
noncomputable def w1ParamLinear {ell : ℕ} (h : Fin ell→Phase→ℝ) (z : Phase) :
    ParameterSpace ell→L[ℝ] ℝ := ∑ i,h i z • EuclideanSpace.proj (𝕜:=ℝ) i

theorem w1ParamLinear_apply {ell : ℕ} (h : Fin ell→Phase→ℝ)
    (z : Phase) (η : ParameterSpace ell) :
    w1ParamLinear h z η=∑ i,η i*h i z := by
  unfold w1ParamLinear
  change (ContinuousLinearMap.apply ℝ ℝ η) (∑ i,h i z • EuclideanSpace.proj (𝕜:=ℝ) i)=_
  rw [_root_.map_sum]
  apply sum_congr rfl
  intro i hi
  change h i z * η i = η i * h i z
  ring

theorem w1ParamLinear_norm {M m ell : ℕ} {a : ℝ} {C : ℕ→ℝ}
    {B : Phase→ℝ} {h : Fin ell→Phase→ℝ}
    (H : W1PerturbInput M m ell a C B h) (z : Phase) :
    ‖w1ParamLinear h z‖≤C 0*(m:ℝ)^3 := by
  have hp (i : Fin ell) : ‖EuclideanSpace.proj (𝕜:=ℝ) i‖≤1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v=>?_
    change |v i|≤1*‖v‖
    simpa only [one_mul,Real.norm_eq_abs] using (PiLp.norm_apply_le (p:=2) v i)
  have hs := H.bumps_bound 0 (by omega) z
  simp only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,add_zero] at hs
  unfold w1ParamLinear
  calc
    _ ≤ ∑ i,‖h i z • EuclideanSpace.proj (𝕜:=ℝ) i‖ := norm_sum_le _ _
    _ ≤ ∑ i,|h i z| := sum_le_sum fun i _=>by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (hp i)
    _ ≤ _ := hs

theorem w1ParamLinear_continuous {ell : ℕ} {h : Fin ell→Phase→ℝ}
    (hh : ∀ i,Continuous (h i)) : Continuous (w1ParamLinear h) := by
  unfold w1ParamLinear
  exact continuous_finsetSum _ (fun i _=>(hh i).smul continuous_const)

/-- Open neighbourhood of the doubled parameter box, retaining a
uniform envelope independent of every dyadic and parameter dimension. -/
def w1OpenParamBox (a : ℝ) (ell : ℕ) : Set (ParameterSpace ell) :=
  {η | ∀ i,|η i|<3*a}

theorem w1OpenParamBox_isOpen (a : ℝ) (ell : ℕ) : IsOpen (w1OpenParamBox a ell) := by
  have he : w1OpenParamBox a ell=⋂ i : Fin ell,{η : ParameterSpace ell | |η i|<3*a} := by
    ext η; simp [w1OpenParamBox]
  rw [he]
  exact isOpen_iInter_of_finite fun i=>isOpen_lt
    (continuous_abs.comp (EuclideanSpace.proj (𝕜:=ℝ) i).continuous) continuous_const

theorem w1Doubled_subset_open {a : ℝ} (ha : 0<a) (ell : ℕ) :
    doubledParameterBox a ell⊆w1OpenParamBox a ell := by
  intro η hη i
  exact (hη i).trans_lt (by linarith)

theorem w1_perturb_open_weight_upper {M m ell : ℕ} {a : ℝ} {C : ℕ→ℝ}
    {B : Phase→ℝ} {h : Fin ell→Phase→ℝ}
    (H : W1PerturbInput M m ell a C B h) (η : ParameterSpace ell)
    (hη : η∈w1OpenParamBox a ell) (L : ℝ) (z : Phase) :
    w1PerturbWeight L B h η z≤Real.exp (1+4*C 0)*Real.exp (-japaneseBracket z) := by
  have hB := H.background_bound 0 (by omega) z
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at hB
  have hs := H.bumps_bound 0 (by omega) z
  simp only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,add_zero] at hs
  have hsum : |∑ i,η i*h i z|≤3*C 0 := by
    calc
      _ ≤ ∑ i,|η i*h i z| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i,3*a*|h i z| := sum_le_sum fun i _=>by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hη i).le (abs_nonneg _)
      _ = 3*a*∑ i,|h i z| := (mul_sum _ _ _).symm
      _ ≤ 3*a*(C 0*(m:ℝ)^3) :=
        mul_le_mul_of_nonneg_left hs (by linarith [H.a_pos])
      _ = 3*C 0*(a*(m:ℝ)^3) := by ring
      _ ≤ 3*C 0 := mul_le_of_le_one_right (mul_nonneg (by norm_num) (H.const_nonneg 0))
        (by simpa using w1_perturb_amplitude H 0 (by omega))
  unfold w1PerturbWeight
  rw [←Real.exp_add]
  have hsin := Real.sin_le_one (L*(velocity z) 0)
  have hB' := le_abs_self (B z)
  have hsum' := le_abs_self (∑ i,η i*h i z)
  exact Real.exp_le_exp.mpr (by linarith only [hsin,hB,hB',hsum,hsum'])

noncomputable def w1Partition {ell : ℕ} (L : ℝ) (B : Phase→ℝ)
    (h : Fin ell→Phase→ℝ) (η : ParameterSpace ell) : ℝ :=
  ∫ z,w1PerturbWeight L B h η z

/-- The exact integral of each exponential affine jet is a Taylor
series for the partition, with relative derivative bounds independent
of the parameter dimension. -/
theorem w1_partition_taylor {M m ell : ℕ} {a : ℝ} {C : ℕ→ℝ}
    {B : Phase→ℝ} {h : Fin ell→Phase→ℝ}
    (H : W1PerturbInput M m ell a C B h) (L : ℝ) :
    ∃ p : ParameterSpace ell→FormalMultilinearSeries ℝ (ParameterSpace ell) ℝ,
      HasFTaylorSeriesUpToOn 3 (w1Partition L B h) p (w1OpenParamBox a ell) ∧
      ∀ η∈w1OpenParamBox a ell, 0<w1Partition L B h η ∧
        ∀ j : ℕ,j≤3→‖p η j‖≤(C 0*(m:ℝ)^3)^j*w1Partition L B h η := by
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
  have hT : HasFTaylorSeriesUpToOn 3 (w1Partition L B h)
      (fun η j=>∫ z,p η z j) (w1OpenParamBox a ell) := by
    apply hasFTaylorSeriesUpToOn_integral_of_le_bound (bound:=bound) (p:=p)
      (w1OpenParamBox_isOpen a ell)
    · exact fun η _ j _=>(hpc η j).aestronglyMeasurable
    · exact ae_of_all _ fun z η hη j _=>hbound z η hη j
    · exact fun j _=>hbind j
    · filter_upwards with z
      have ht := (w1_expAffine_taylor (b z) (Q z)).of_le (show (3:ℕ∞ω)≤↑(⊤:ℕ∞) by simp)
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
  intro j hj
  have hpint : Integrable (fun z=>p η z j) :=
    (hbind j).mono' (hpc η j).aestronglyMeasurable (ae_of_all _ fun z=>hbound z η hη j)
  calc
    _ ≤ ∫ z,‖p η z j‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z,F η z*R^j := integral_mono hpint.norm (hFint.mul_const _) (hrel η · j)
    _ = R^j*w1Partition L B h η := by rw [integral_mul_const,mul_comm]; rfl

end RieszChaos.ProofsB
