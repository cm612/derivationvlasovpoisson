module

public import RieszChaos.ProofsB.Mid.MidN8CenteredRow
public import RieszChaos.ProofsB.IndDbBall

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs MeasureTheory Set Finset
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- The force discrepancy in N8 for the actual Riesz kernel on
the profile law, uniformly over the fixed source, time, and subset
of remaining independent labels. Includes the Coulomb endpoint. -/
theorem mid_N8_force_actual {α T d : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : 1<α) (hd : 0≤d) (hd2 : d<1/2) (hαd : α≤2-d)
    (h : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ C : ℝ,0≤C ∧ ∀ s∈profileTimeInterval T,∀ x : Pos,∀ N : ℕ,0<N→
      ∀ S : Finset (Fin N),
      ∫ Z : Fin N→Phase,‖(N:ℝ)⁻¹•∑ k∈S,
        (rieszKernel α (x-position (Z k))-
          ∫ z,rieszKernel α (x-position z) ∂(vlasovMeasure f s))‖
        ∂(Measure.pi fun _ : Fin N=>vlasovMeasure f s)≤C*(N:ℝ)^(-(1+d)/3) := by
  have hαR : IsRieszExponent α := ⟨hα,by linarith⟩
  obtain ⟨Ci,hCi,hi⟩ := inddb_kin_bound hαR h
  obtain ⟨M,hMfinite,hM⟩ := inddb_spatial_unif h
  obtain ⟨Cr,hCr,hr⟩ := mid_annulus_real_nonneg d α hα hd hd2 hαd
  let Co := max M.toReal 0*Cr+1
  have hCo : 0≤Co := by unfold Co; positivity
  let C := max Ci (Real.sqrt Co)
  have hC : 0≤C := hCi.trans (le_max_left _ _)
  refine ⟨3*C,by positivity,?_⟩
  intro s hs x N hN S
  let μ := vlasovMeasure f s
  haveI : IsProbabilityMeasure μ := h.isProbabilityMeasure_vlasovMeasure hframe hs
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  let b := (N:ℝ)^(-(1:ℝ)/3)
  have hb : 0<b := Real.rpow_pos_of_pos hn _
  have hb1 : b≤1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (by norm_num)
  let I (z : Phase) := ind_Kin α b (x-position z)
  let O (z : Phase) := ind_Kout α b (x-position z)
  have hKm : Measurable (fun z : Phase=>rieszKernel α (x-position z)) :=
    (pr_rieszKernel_measurable α).comp (measurable_const.sub measurable_fst)
  have hIm : Measurable I := by
    unfold I ind_Kin
    exact hKm.ite (measurableSet_le (measurable_const.sub measurable_fst).norm measurable_const) measurable_const
  have hOm : Measurable O := hKm.sub hIm
  have hIen : ∫⁻ z,ENNReal.ofReal ‖I z‖ ∂μ≤ENNReal.ofReal (Ci*b^(3-α)) := hi s hs b hb x
  have hkey (z : Phase) : ‖I z‖ₑ=ENNReal.ofReal ‖I z‖ := (ofReal_norm _).symm
  have hII : Integrable I μ := by
    refine ⟨hIm.aestronglyMeasurable,?_⟩
    unfold HasFiniteIntegral
    simp only [hkey]
    exact hIen.trans_lt ENNReal.ofReal_lt_top
  have hIrow : ∫ z,‖I z‖ ∂μ≤C*b^(1+d) := by
    rw [integral_norm_eq_lintegral_enorm hIm.aestronglyMeasurable]
    simp only [hkey]
    exact (ENNReal.toReal_le_of_le_ofReal (by positivity) hIen).trans
      (mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_ge hb hb1 (by linarith)) (by positivity) hC)
  have hfm := (h.schwartz.contDiff s hs).continuous.measurable
  have hOen : ∫⁻ z,ENNReal.ofReal (‖O z‖^2) ∂μ≤ENNReal.ofReal (Co*b^(-1+2*d)) :=
    mid_kout_spatial_explicit α d hα hd hd2 hαd f s M.toReal Cr hfm
      (fun u=>by rw [ENNReal.ofReal_toReal hMfinite]; exact hM s hs u) inferInstance hCr hr b hb hb1 x
  let BO := Real.sqrt (b^(-(2*α)))
  have hBO : 0≤BO := Real.sqrt_nonneg _
  have hOb (z : Phase) : ‖O z‖≤BO := by
    have he : ‖O z‖^2≤b^(-(2*α)) := by
      unfold O
      rw [indeb_kout_sq α b hb]
      split_ifs with H
      · exact Real.rpow_le_rpow_of_nonpos hb H.le (by linarith)
      · positivity
    exact (Real.sqrt_le_sqrt he).trans' (by rw [Real.sqrt_sq (norm_nonneg _)])
  have hOI : Integrable O μ := (integrable_const BO).mono' hOm.aestronglyMeasurable (ae_of_all _ hOb)
  have hO2 : Integrable (fun z=>‖O z‖^2) μ :=
    (integrable_const (BO^2)).mono' (hOm.norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun z=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hOb z) 2)
  have hOrow : ∫ z,‖O z-(∫ y,O y ∂μ)‖^2 ∂μ≤(C*b^(-(1:ℝ)/2+d))^2 := by
    rw [mid_centered_vector_row O hOI hO2]
    have hraw : ∫ z,‖O z‖^2 ∂μ≤Co*b^(-1+2*d) := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z=>sq_nonneg _) hO2.aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hOen
    refine (sub_le_self _ (sq_nonneg _)).trans (hraw.trans ?_)
    have hC2 : Co≤C^2 := by
      rw [←Real.sq_sqrt hCo]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
    have hp : (b^(-(1:ℝ)/2+d))^2=b^(-1+2*d) := by
      rw [←Real.rpow_natCast,←Real.rpow_mul hb.le]
      congr 1; norm_num; ring
    rw [mul_pow,hp]
    exact mul_le_mul_of_nonneg_right hC2 (by positivity)
  have H := mid_N8_force_power (μ:=μ) hN S I O hII hOm d hBO hC hIrow hOb hOrow
  have hK (z : Phase) : rieszKernel α (x-position z)=I z+O z := by unfold I O ind_Kout; abel
  have hKI : Integrable (fun z=>rieszKernel α (x-position z)) μ := by
    simp_rw [hK]; exact hII.add hOI
  have hmean : ∫ z,rieszKernel α (x-position z) ∂μ=(∫ z,I z ∂μ)+(∫ z,O z ∂μ) := by
    simp_rw [hK]; exact integral_add hII hOI
  change _≤3*C*(N:ℝ)^(-(1+d)/3)
  convert H using 2
  funext Z
  congr 2
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [hmean,hK]
  abel

end RieszChaos.ProofsB
