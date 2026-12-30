module

public import RieszChaos.ProofsB.Mid.MidN8ForceActual

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs MeasureTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- Centered physical force split (at arbitrary e), keeping the same
launch measure. These are the N6/N7 exact raw force kernels. -/
noncomputable def midInnerForce (α e : ℝ) (μ : Measure Phase) (i m : Phase) : Pos :=
  ind_Kin α e (position i-position m)-∫ y,ind_Kin α e (position i-position y) ∂μ
noncomputable def midOuterForce (α e : ℝ) (μ : Measure Phase) (i m : Phase) : Pos :=
  ind_Kout α e (position i-position m)-∫ y,ind_Kout α e (position i-position y) ∂μ

/-- Actual centered inner force first row and outer force second row,
for every source, both at sharp e powers and no fixed-power loss. -/
theorem mid_force_split_rows {α T d : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : 1<α) (hd : 0≤d) (hdhalf : d<1/2) (hdα : α≤2-d)
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ C : ℝ,0≤C ∧ ∀ s∈profileTimeInterval T,∀ e : ℝ,0<e→e≤1→∀ i : Phase,
      let μ := vlasovMeasure f s
      let I := midInnerForce α e μ i
      let O := midOuterForce α e μ i
      Integrable I μ ∧ (∫ z,I z ∂μ)=0 ∧ (∫ z,‖I z‖ ∂μ)≤C*e^(1+d) ∧
      Integrable O μ ∧ (∫ z,O z ∂μ)=0 ∧ Integrable (fun z=>‖O z‖^2) μ ∧
      (∫ z,‖O z‖^2 ∂μ)≤(C*e^(-(1:ℝ)/2+d))^2 := by
  have hαR : IsRieszExponent α := ⟨hα,by linarith⟩
  obtain ⟨Ci,hCi,hi⟩ := inddb_kin_bound hαR hbase
  obtain ⟨M,hMfinite,hM⟩ := inddb_spatial_unif hbase
  obtain ⟨Cr,hCr,hr⟩ := mid_annulus_real_nonneg d α hα hd hdhalf hdα
  let Co := max M.toReal 0*Cr+1
  have hCo : 0≤Co := by unfold Co; positivity
  let C := max (2*Ci) (Real.sqrt Co)
  have hC : 0≤C := (mul_nonneg zero_le_two hCi).trans (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro s hs e he he1 i μ I O
  haveI : IsProbabilityMeasure μ := hbase.isProbabilityMeasure_vlasovMeasure hframe hs
  let x := position i
  let I₀ (z : Phase) := ind_Kin α e (x-position z)
  let O₀ (z : Phase) := ind_Kout α e (x-position z)
  have hKm : Measurable (fun z : Phase=>rieszKernel α (x-position z)) :=
    (pr_rieszKernel_measurable α).comp (measurable_const.sub measurable_fst)
  have hIm : Measurable I₀ := by
    unfold I₀ ind_Kin
    exact hKm.ite (measurableSet_le (measurable_const.sub measurable_fst).norm measurable_const) measurable_const
  have hOm : Measurable O₀ := hKm.sub hIm
  have hIen : ∫⁻ z,ENNReal.ofReal ‖I₀ z‖ ∂μ≤ENNReal.ofReal (Ci*e^(3-α)) := hi s hs e he x
  have hkey (z : Phase) : ‖I₀ z‖ₑ=ENNReal.ofReal ‖I₀ z‖ := (ofReal_norm _).symm
  have hII : Integrable I₀ μ := by
    refine ⟨hIm.aestronglyMeasurable,?_⟩
    unfold HasFiniteIntegral
    simp only [hkey]
    exact hIen.trans_lt ENNReal.ofReal_lt_top
  have hIrow : ∫ z,‖I₀ z‖ ∂μ≤Ci*e^(1+d) := by
    rw [integral_norm_eq_lintegral_enorm hIm.aestronglyMeasurable]
    simp only [hkey]
    exact (ENNReal.toReal_le_of_le_ofReal (by positivity) hIen).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge he he1 (by linarith)) hCi)
  have hfm := (hbase.schwartz.contDiff s hs).continuous.measurable
  have hOen : ∫⁻ z,ENNReal.ofReal (‖O₀ z‖^2) ∂μ≤ENNReal.ofReal (Co*e^(-1+2*d)) :=
    mid_kout_spatial_explicit α d hα hd hdhalf hdα f s M.toReal Cr hfm
      (fun u=>by rw [ENNReal.ofReal_toReal hMfinite]; exact hM s hs u) inferInstance hCr hr e he he1 x
  let BO := Real.sqrt (e^(-(2*α)))
  have hBO : 0≤BO := Real.sqrt_nonneg _
  have hOb (z : Phase) : ‖O₀ z‖≤BO := by
    have he' : ‖O₀ z‖^2≤e^(-(2*α)) := by
      unfold O₀
      rw [indeb_kout_sq α e he]
      split_ifs with H
      · exact Real.rpow_le_rpow_of_nonpos he H.le (by linarith)
      · positivity
    exact (Real.sqrt_le_sqrt he').trans' (by rw [Real.sqrt_sq (norm_nonneg _)])
  have hOI : Integrable O₀ μ := (integrable_const BO).mono' hOm.aestronglyMeasurable (ae_of_all _ hOb)
  have hO2 : Integrable (fun z=>‖O₀ z‖^2) μ :=
    (integrable_const (BO^2)).mono' (hOm.norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun z=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hOb z) 2)
  have hOrow : ∫ z,‖O₀ z-(∫ y,O₀ y ∂μ)‖^2 ∂μ≤(C*e^(-(1:ℝ)/2+d))^2 := by
    rw [mid_centered_vector_row O₀ hOI hO2]
    have hraw : ∫ z,‖O₀ z‖^2 ∂μ≤Co*e^(-1+2*d) := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z=>sq_nonneg _) hO2.aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hOen
    refine (sub_le_self _ (sq_nonneg _)).trans (hraw.trans ?_)
    have hC2 : Co≤C^2 := by rw [←Real.sq_sqrt hCo]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
    have hp : (e^(-(1:ℝ)/2+d))^2=e^(-1+2*d) := by rw [←Real.rpow_natCast,←Real.rpow_mul he.le]; congr 1; norm_num; ring
    rw [mul_pow,hp]
    exact mul_le_mul_of_nonneg_right hC2 (by positivity)
  have hIc : Integrable I μ := hII.sub (integrable_const _)
  have hOc : Integrable O μ := hOI.sub (integrable_const _)
  have hIc0 : (∫ z,I z ∂μ)=0 := by unfold I midInnerForce; change (∫ z,I₀ z-(∫ y,I₀ y ∂μ) ∂μ)=0; rw [integral_sub hII (integrable_const _),integral_const]; simp
  have hOc0 : (∫ z,O z ∂μ)=0 := by unfold O midOuterForce; change (∫ z,O₀ z-(∫ y,O₀ y ∂μ) ∂μ)=0; rw [integral_sub hOI (integrable_const _),integral_const]; simp
  have hIcb : (∫ z,‖I z‖ ∂μ)≤C*e^(1+d) := by
    have H := integral_mono hIc.norm (hII.norm.add (integrable_const ‖∫ y,I₀ y ∂μ‖)) (fun z=>norm_sub_le (I₀ z) _)
    change _≤∫ z,‖I₀ z‖+‖∫ y,I₀ y ∂μ‖ ∂μ at H
    rw [integral_add hII.norm (integrable_const _),integral_const] at H
    simp only [probReal_univ,one_smul] at H
    refine H.trans ((add_le_add hIrow ((norm_integral_le_integral_norm _).trans hIrow)).trans ?_)
    exact (show Ci*e^(1+d)+Ci*e^(1+d)=2*Ci*e^(1+d) by ring).trans_le (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hOcb (z : Phase) : ‖O z‖≤2*BO := by
    have hmean : ‖∫ y,O₀ y ∂μ‖≤BO := (norm_integral_le_integral_norm _).trans ((integral_mono hOI.norm (integrable_const _) hOb).trans_eq (by simp [BO]))
    exact (norm_sub_le (O₀ z) _).trans (by linarith [hOb z,hmean])
  have hOc2 : Integrable (fun z=>‖O z‖^2) μ :=
    (integrable_const ((2*BO)^2)).mono' ((hOm.sub measurable_const).norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun z=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hOcb z) 2)
  exact ⟨hIc,hIc0,hIcb,hOc,hOc0,hOc2,hOrow⟩

end RieszChaos.ProofsB
