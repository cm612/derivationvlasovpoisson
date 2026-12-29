module

public import RieszChaos.ProofsB.VarSup.PicardInitial
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Affine dependence of the initial normaliser

Adapted from the InfoData estimates for PerturbAffineJets, PerturbPartition, PerturbPartitionAll, PerturbRelativeLogAll, PerturbInitialParam.
-/

@[expose] public section
namespace RieszChaos.ProofsB.VarSupPicard

section
open MeasureTheory Set Finset ContinuousMultilinearMap
open scoped ContDiff

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

noncomputable def LinPower (Q : V→L[ℝ] ℝ) (j : ℕ) :
    V [×j]→L[ℝ] ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin j) ℝ).compContinuousLinearMap (fun _=>Q)

theorem LinPower_apply (Q : V→L[ℝ] ℝ) (j : ℕ) (v : Fin j→V) :
    LinPower Q j v=∏ i,Q (v i) := by
  simp [LinPower,ContinuousMultilinearMap.mkPiAlgebra_apply]

theorem LinPower_norm (Q : V→L[ℝ] ℝ) (j : ℕ) :
    ‖LinPower Q j‖≤‖Q‖^j := by
  apply le_trans (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _)
  simp [ContinuousMultilinearMap.norm_mkPiAlgebra]

noncomputable def ExpAffineJet (b : ℝ) (Q : V→L[ℝ] ℝ) (x : V) :
    FormalMultilinearSeries ℝ V ℝ :=
  fun j=>Real.exp (b+Q x) • LinPower Q j

theorem expAffine_taylor (b : ℝ) (Q : V→L[ℝ] ℝ) :
    HasFTaylorSeriesUpToOn  (⊤ : ℕ∞) (fun x=>Real.exp (b+Q x))
      (ExpAffineJet b Q) Set.univ := by
  constructor
  · intro x hx
    simp [ExpAffineJet,ContinuousMultilinearMap.curry0_apply,LinPower_apply]
  · intro j hj x hx
    have he := ((Q.hasFDerivAt (x:=x)).const_add b).exp
    have hd := he.smul_const (LinPower Q j)
    have heq : (ExpAffineJet b Q x j.succ).curryLeft =
        (Real.exp (b+Q x) • Q).smulRight (LinPower Q j) := by
      apply ContinuousLinearMap.ext
      intro v
      apply ContinuousMultilinearMap.ext
      intro w
      simp [ExpAffineJet,LinPower_apply,ContinuousMultilinearMap.curryLeft_apply,Fin.prod_univ_succ,
        ContinuousLinearMap.smulRight_apply,smul_eq_mul]
      ring
    rw [heq]
    exact hd.hasFDerivWithinAt
  · intro j hj
    exact ((Real.continuous_exp.comp (continuous_const.add Q.continuous)).smul continuous_const).continuousOn

theorem expAffine_jet_norm (b : ℝ) (Q : V→L[ℝ] ℝ) (x : V) (j : ℕ) :
    ‖ExpAffineJet b Q x j‖≤Real.exp (b+Q x)*‖Q‖^j := by
  unfold ExpAffineJet
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (LinPower_norm Q j) (Real.exp_pos _).le

end

section
open MeasureTheory Set Finset ContinuousMultilinearMap
open scoped ContDiff

noncomputable def ParamLinear {ell : ℕ} (h : Fin ell→Phase→ℝ) (z : Phase) :
    ParameterSpace ell→L[ℝ] ℝ := ∑ i,h i z • EuclideanSpace.proj (𝕜:=ℝ) i

theorem ParamLinear_apply {ell : ℕ} (h : Fin ell→Phase→ℝ)
    (z : Phase) (η : ParameterSpace ell) :
    ParamLinear h z η=∑ i,η i*h i z := by
  unfold ParamLinear
  change (ContinuousLinearMap.apply ℝ ℝ η) (∑ i,h i z • EuclideanSpace.proj (𝕜:=ℝ) i)=_
  rw [_root_.map_sum]
  apply sum_congr rfl
  intro i hi
  change h i z * η i = η i * h i z
  ring

theorem ParamLinear_norm {M m ell : ℕ} {a : ℝ} {C : ℕ→ℝ}
    {B : Phase→ℝ} {h : Fin ell→Phase→ℝ}
    (H : PerturbInput M m ell a C B h) (z : Phase) :
    ‖ParamLinear h z‖≤C 0*(m:ℝ)^3 := by
  have hp (i : Fin ell) : ‖EuclideanSpace.proj (𝕜:=ℝ) i‖≤1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v=>?_
    change |v i|≤1*‖v‖
    simpa only [one_mul,Real.norm_eq_abs] using (PiLp.norm_apply_le (p:=2) v i)
  have hs := H.bumps_bound 0 (by omega) z
  simp only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,add_zero] at hs
  unfold ParamLinear
  calc
    _ ≤ ∑ i,‖h i z • EuclideanSpace.proj (𝕜:=ℝ) i‖ := norm_sum_le _ _
    _ ≤ ∑ i,|h i z| := sum_le_sum fun i _=>by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (hp i)
    _ ≤ _ := hs

theorem ParamLinear_continuous {ell : ℕ} {h : Fin ell→Phase→ℝ}
    (hh : ∀ i,Continuous (h i)) : Continuous (ParamLinear h) := by
  unfold ParamLinear
  exact continuous_finsetSum _ (fun i _=>(hh i).smul continuous_const)

def OpenParamBox (a : ℝ) (ell : ℕ) : Set (ParameterSpace ell) :=
  {η | ∀ i,|η i|<3*a}

theorem OpenParamBox_isOpen (a : ℝ) (ell : ℕ) : IsOpen (OpenParamBox a ell) := by
  have he : OpenParamBox a ell=⋂ i : Fin ell,{η : ParameterSpace ell | |η i|<3*a} := by
    ext η; simp [OpenParamBox]
  rw [he]
  exact isOpen_iInter_of_finite fun i=>isOpen_lt
    (continuous_abs.comp (EuclideanSpace.proj (𝕜:=ℝ) i).continuous) continuous_const

theorem Doubled_subset_open {a : ℝ} (ha : 0<a) (ell : ℕ) :
    doubledParameterBox a ell⊆OpenParamBox a ell := by
  intro η hη i
  exact (hη i).trans_lt (by linarith)

theorem perturb_open_weight_upper {M m ell : ℕ} {a : ℝ} {C : ℕ→ℝ}
    {B : Phase→ℝ} {h : Fin ell→Phase→ℝ}
    (H : PerturbInput M m ell a C B h) (η : ParameterSpace ell)
    (hη : η∈OpenParamBox a ell) (L : ℝ) (z : Phase) :
    PerturbWeight L B h η z≤Real.exp (1+4*C 0)*Real.exp (-japaneseBracket z) := by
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
        (by simpa using perturb_amplitude H 0 (by omega))
  unfold PerturbWeight
  rw [←Real.exp_add]
  have hsin := Real.sin_le_one (L*(velocity z) 0)
  have hB' := le_abs_self (B z)
  have hsum' := le_abs_self (∑ i,η i*h i z)
  exact Real.exp_le_exp.mpr (by linarith only [hsin,hB,hB',hsum,hsum'])

noncomputable def Partition {ell : ℕ} (L : ℝ) (B : Phase→ℝ)
    (h : Fin ell→Phase→ℝ) (η : ParameterSpace ell) : ℝ :=
  ∫ z,PerturbWeight L B h η z

end

section
open MeasureTheory Set Finset ContinuousMultilinearMap
open scoped ContDiff

theorem partition_taylor_all {M m ell : ℕ} {a : ℝ} {C : ℕ→ℝ}
    {B : Phase→ℝ} {h : Fin ell→Phase→ℝ}
    (H : PerturbInput M m ell a C B h) (L : ℝ) :
    ∃ p : ParameterSpace ell→FormalMultilinearSeries ℝ (ParameterSpace ell) ℝ,
      HasFTaylorSeriesUpToOn (⊤:ℕ∞) (Partition L B h) p (OpenParamBox a ell) ∧
      ∀ η∈OpenParamBox a ell, 0<Partition L B h η ∧
        ∀ j : ℕ,‖p η j‖≤(C 0*(m:ℝ)^3)^j*Partition L B h η := by
  let b (z : Phase) := -japaneseBracket z+Real.sin (L*(velocity z) 0)+B z
  let Q := ParamLinear h
  let F (η : ParameterSpace ell) (z : Phase) := PerturbWeight L B h η z
  let p (η : ParameterSpace ell) (z : Phase) := ExpAffineJet (b z) (Q z) η
  let R := C 0*(m:ℝ)^3
  let bound (j : ℕ) (z : Phase) := (Real.exp (1+4*C 0)*R^j)*Real.exp (-japaneseBracket z)
  have hR : 0≤R := by unfold R; exact mul_nonneg (H.const_nonneg 0) (by positivity)
  have hF (η : ParameterSpace ell) (z : Phase) : F η z=Real.exp (b z+Q z η) := by
    unfold F PerturbWeight b Q
    rw [ParamLinear_apply]
  have hQc : Continuous Q := ParamLinear_continuous (fun i=>(H.bump_reg i).continuous)
  have hbc : Continuous b := by
    have hv : Continuous (fun z : Phase=>(velocity z) 0) := by unfold velocity; fun_prop
    exact ((continuous_neg.comp jb_smooth.continuous).add
      (Real.continuous_sin.comp (continuous_const.mul hv))).add H.background_reg.continuous
  have hpc (η : ParameterSpace ell) (j : ℕ) : Continuous (fun z=>p η z j) := by
    have hM : Continuous (fun z=>LinPower (Q z) j) := by
      unfold LinPower
      exact (ContinuousMultilinearMap.compContinuousLinearMapLRight
        (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin j) ℝ)).cont.comp
          (continuous_pi fun _=>hQc)
    exact (Real.continuous_exp.comp (hbc.add (hQc.clm_apply continuous_const))).smul hM
  have hrel (η : ParameterSpace ell) (z : Phase) (j : ℕ) :
      ‖p η z j‖≤F η z*R^j := by
    unfold p
    refine (expAffine_jet_norm _ _ _ _).trans ?_
    rw [←hF η z]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (ParamLinear_norm H z) _) (Real.exp_pos _).le
  have hbound (z : Phase) (η : ParameterSpace ell) (hη : η∈OpenParamBox a ell) (j : ℕ) :
      ‖p η z j‖≤bound j z := by
    refine (hrel η z j).trans ?_
    calc
      _ ≤ (Real.exp (1+4*C 0)*Real.exp (-japaneseBracket z))*R^j :=
        mul_le_mul_of_nonneg_right (perturb_open_weight_upper H η hη L z) (by positivity)
      _ = _ := by unfold bound; ring
  have hbind (j : ℕ) : Integrable (bound j) := varSup_exp_integrable.const_mul _
  have hT : HasFTaylorSeriesUpToOn (⊤:ℕ∞) (Partition L B h)
      (fun η j=>∫ z,p η z j) (OpenParamBox a ell) := by
    apply hasFTaylorSeriesUpToOn_integral_of_le_bound (bound:=bound) (p:=p)
      (OpenParamBox_isOpen a ell)
    · exact fun η _ j _=>(hpc η j).aestronglyMeasurable
    · exact ae_of_all _ fun z η hη j _=>hbound z η hη j
    · exact fun j _=>hbind j
    · filter_upwards with z
      have ht := expAffine_taylor (b z) (Q z)
      refine (ht.mono (subset_univ _)).congr ?_
      exact fun η _=>hF η z
  refine ⟨_,hT,?_⟩
  intro η hη
  have hFint : Integrable (F η) := by
    have hc : Continuous (F η) := by
      rw [show F η=fun z=>Real.exp (b z+Q z η) from funext (hF η)]
      exact Real.continuous_exp.comp (hbc.add (hQc.clm_apply continuous_const))
    refine (varSup_exp_integrable.const_mul (Real.exp (1+4*C 0))).mono'
      hc.aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_pos (show 0<F η z by rw [hF]; exact Real.exp_pos _)]
    exact perturb_open_weight_upper H η hη L z
  have hZ : 0<Partition L B h η := by
    unfold Partition
    exact MeasureTheory.integral_exp_pos hFint
  refine ⟨hZ,?_⟩
  intro j
  have hpint : Integrable (fun z=>p η z j) :=
    (hbind j).mono' (hpc η j).aestronglyMeasurable (ae_of_all _ fun z=>hbound z η hη j)
  calc
    _ ≤ ∫ z,‖p η z j‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z,F η z*R^j := integral_mono hpint.norm (hFint.mul_const _) (hrel η · j)
    _ = R^j*Partition L B h η := by rw [integral_mul_const,mul_comm]; rfl

end

section
open Set Finset
open scoped ContDiff

noncomputable def RelativeLogConstantN (n : ℕ) : ℝ :=
  (n.factorial:ℝ)*(1+∑ j∈range (n+1),‖iteratedFDerivWithin ℝ j Real.log (Ioi 0) 1‖)

theorem RelativeLogConstantN_pos (n : ℕ) : 0 < RelativeLogConstantN n := by
  unfold RelativeLogConstantN
  have hf : (0:ℝ)<n.factorial := by exact_mod_cast Nat.factorial_pos n
  positivity

theorem relative_partition_log_N (n : ℕ) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ∀ (s : Set V) (Z : V→ℝ) (R : ℝ),
      UniqueDiffOn ℝ s → ContDiffOn ℝ n Z s → (∀ x ∈ s, 0 < Z x) → 0 ≤ R →
      (∀ (i : ℕ), 1 ≤ i → i ≤ n → ∀ x ∈ s,
        ‖iteratedFDerivWithin ℝ i Z s x‖≤R^i*Z x)→
      ContDiffOn ℝ n (fun x=>Real.log (Z x)) s ∧
      ∀ (i : ℕ), 1 ≤ i → i ≤ n → ∀ x ∈ s,
        ‖iteratedFDerivWithin ℝ i (fun x=>Real.log (Z x)) s x‖≤RelativeLogConstantN n*R^i := by
  let B := 1+∑ j∈range (n+1),‖iteratedFDerivWithin ℝ j Real.log (Ioi 0) 1‖
  have hB : 0<B := by unfold B; positivity
  intro s Z R hu hZ hz hR hrel
  have hl : ContDiffOn ℝ n Real.log (Ioi 0) := contDiffOn_id.log (fun x hx=>ne_of_gt hx)
  have hU : UniqueDiffOn ℝ (Ioi (0:ℝ)) := isOpen_Ioi.uniqueDiffOn
  refine ⟨hZ.log (fun x hx=>(hz x hx).ne'),?_⟩
  intro i hi₁ hi₃ x hx
  let F : V→ℝ := (Z x)⁻¹ • Z
  have hxpos := hz x hx
  have hfpos (y : V) (hy : y∈s) : 0<F y := by
    change 0<(Z x)⁻¹*Z y
    exact mul_pos (inv_pos.mpr hxpos) (hz y hy)
  have hFx : F x=1 := by
    change (Z x)⁻¹*Z x=1
    exact inv_mul_cancel₀ hxpos.ne'
  have hF : ContDiffOn ℝ n F s := hZ.const_smul ((Z x)⁻¹)
  have hD (j : ℕ) (hj₁ : 1 ≤ j) (hj : j ≤ i) :
      ‖iteratedFDerivWithin ℝ j F s x‖≤R^j := by
    have hj₃ := hj.trans hi₃
    have hF' := iteratedFDerivWithin_const_smul_apply (a:=(Z x)⁻¹)
      ((hZ.of_le (by exact_mod_cast hj₃)) x hx) hu hx
    unfold F
    rw [hF',norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hxpos)]
    calc
      _ ≤ (Z x)⁻¹*(R^j*Z x) := mul_le_mul_of_nonneg_left (hrel j hj₁ hj₃ x hx) (by positivity)
      _ = _ := by field_simp
  have hC (j : ℕ) (hj : j ≤ i) : ‖iteratedFDerivWithin ℝ j Real.log (Ioi 0) (F x)‖≤B := by
    rw [hFx]
    have h := single_le_sum (f:=fun j=>‖iteratedFDerivWithin ℝ j Real.log (Ioi 0) 1‖)
      (fun j _=>norm_nonneg _) (mem_range.mpr (by omega : j < n+1))
    unfold B
    linarith
  have hc := norm_iteratedFDerivWithin_comp_le hl hF (by exact_mod_cast hi₃)
    hU hu (fun y hy=>hfpos y hy) hx hC hD
  have he : EqOn (fun y=>Real.log (Z y)) (fun y=>Real.log (F y)+Real.log (Z x)) s := by
    intro y hy
    change Real.log (Z y)=Real.log ((Z x)⁻¹*Z y)+Real.log (Z x)
    rw [Real.log_mul (inv_ne_zero hxpos.ne') (hz y hy).ne',Real.log_inv]
    ring
  rw [iteratedFDerivWithin_congr he hx i,iteratedFDerivWithin_add_const_apply hi₁ hu hx]
  refine hc.trans ?_
  change _ ≤ (n.factorial:ℝ)*B*R^i
  have hfact : (Nat.factorial i:ℝ)≤n.factorial := by exact_mod_cast Nat.factorial_le hi₃
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfact hB.le) (by positivity)

end

section
open Set Finset
open scoped ContDiff

theorem doubled_uniqueDiff {a : ℝ} (ha : 0 < a) (ell : ℕ) :
    UniqueDiffOn ℝ (doubledParameterBox a ell) := by
  apply uniqueDiffOn_convex
  · have he : doubledParameterBox a ell =
        ⋂ i : Fin ell, (EuclideanSpace.proj (𝕜:=ℝ) i) ⁻¹' Set.Icc (-(2*a)) (2*a) := by
      ext η
      simp only [doubledParameterBox,mem_ofPred_eq,mem_iInter,Set.mem_preimage,Set.mem_Icc,abs_le]
      rfl
    rw [he]
    exact convex_iInter fun i => (convex_Icc _ _).linear_preimage
      (EuclideanSpace.proj (𝕜:=ℝ) i).toLinearMap
  · have hb : Metric.ball (0 : ParameterSpace ell) (2*a) ⊆ doubledParameterBox a ell := by
      intro η hη i
      have hh : ‖η‖ < 2*a := by simpa [Metric.mem_ball,dist_zero_right] using hη
      exact ((show |η i| ≤ ‖η‖ from by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (p:=2) η i).trans hh.le)
    exact ⟨0,interior_maximal hb Metric.isOpen_ball (Metric.mem_ball_self (by linarith))⟩

end

end RieszChaos.ProofsB.VarSupPicard
