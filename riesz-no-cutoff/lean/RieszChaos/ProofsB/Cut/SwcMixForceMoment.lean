module

public import RieszChaos.ProofsB.Mid.MidN8ForceActual
public import RieszChaos.ProofsB.Cut.CoulMixtureRows
public import RieszChaos.ProofsB.S11.Weighted.KernelDefs

@[expose] public section
namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs MeasureTheory Set Finset S11
open scoped ENNReal

theorem cut_swc_mix_spatial_mass (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ N s, s ∈ Icc 0 D.T → ∀ x : Pos,
      (∫⁻ v : Pos, ENNReal.ofReal (D.F N s (x,v))) ≤ M := by
  obtain ⟨C,_,H⟩ := cut_mix_chart_weight D hm
  let W := cut_chart_weight C
  let _ : IsFiniteMeasure (volume.withDensity W) := cut_chart_weight_finite C
  have hF : (∫⁻ v : Pos, W v) ≠ ⊤ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ]
    exact measure_ne_top _ _
  exact ⟨∫⁻ v : Pos, W v,hF,fun N s hs x => lintegral_mono fun v => H N s hs (x,v)⟩

theorem cut_swc_mix_kin_bound (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N, 1 ≤ N → ∀ s ∈ Icc 0 D.T, ∀ b : ℝ, 0 < b → ∀ x : Pos,
      (∫⁻ z : Phase, ENNReal.ofReal ‖ind_Kin D.α b (x-position z)‖ ∂vlasovMeasure (D.F N) s) ≤
        ENNReal.ofReal (C*b^(3-D.α)) := by
  obtain ⟨_,ν,_,hν,_,H⟩ := cut_mix_forest_envelope D hm
  obtain ⟨B,hB,HB⟩ := inddb_ball_bound D.hα.2
  let _ := hν
  have hνf : ν univ ≠ ⊤ := measure_ne_top _ _
  refine ⟨B*(ν univ).toReal,by positivity,?_⟩
  intro N hN s hs b hb x
  have hα : 0 < D.α := by linarith [D.hα.1]
  let q := fun y : Pos => ENNReal.ofReal
    ((Metric.closedBall (0:Pos) b).indicator (fun u : Pos => ‖u‖^(-D.α)) (x-y))
  have hq : Measurable q := (ENNReal.measurable_ofReal.comp
    ((indb_kernel_norm_measurable D.α).indicator measurableSet_closedBall)).comp
      (measurable_const.sub measurable_id)
  have heq (z : Phase) : ENNReal.ofReal ‖ind_Kin D.α b (x-position z)‖ = q (position z) := by
    rw [inddb_ind_Kin_norm hα]
  simp_rw [heq]
  refine (cut_coul_spatial_lintegral_le (H N hN s hs) hq).trans ?_
  have hqB : (∫⁻ y, q y) ≤ ENNReal.ofReal (B*b^(3-D.α)) := by
    unfold q
    rw [lintegral_sub_left_eq_self (μ := volume) (fun u : Pos => ENNReal.ofReal
      ((Metric.closedBall (0:Pos) b).indicator (fun y : Pos => ‖y‖^(-D.α)) u)) x]
    exact HB b hb
  refine (mul_le_mul' hqB le_rfl).trans_eq ?_
  rw [← ENNReal.ofReal_toReal hνf,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  ring

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 720000 in
theorem cut_swc_mix_force_centered (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) :
    ∃ C : ℝ,0≤C ∧ ∀ N : ℕ,0<N→∀ s∈Icc 0 D.T,∀ x : Pos,
      ∀ S : Finset (Fin N),
      ∫ Z : Fin N→Phase,‖(N:ℝ)⁻¹•∑ k∈S,
        (rieszKernel D.α (x-position (Z k))-
          ∫ z,rieszKernel D.α (x-position z) ∂(vlasovMeasure (D.F N) s))‖
        ∂(Measure.pi fun _ : Fin N=>vlasovMeasure (D.F N) s)≤C*(N:ℝ)^(-(1+(D.row.d:ℝ))/3) := by
  let α := D.α
  let d := (D.row.d : ℝ)
  have hα := D.hα.1
  have hd : 0 ≤ d := predictionRow_d_nonneg D.hrow
  have hd2 : d < 1/2 := predictionRow_d_lt_half D.hrow
  have hαd : α ≤ 2-d := by dsimp [α,d]; linarith [D.hd]
  obtain ⟨Ci,hCi,hi⟩ := cut_swc_mix_kin_bound D hm
  obtain ⟨M,hMfinite,hM⟩ := cut_swc_mix_spatial_mass D hm
  obtain ⟨Cr,hCr,hr⟩ := mid_annulus_real_nonneg d α hα hd hd2 hαd
  let Co := max M.toReal 0*Cr+1
  have hCo : 0≤Co := by unfold Co; positivity
  let C := max Ci (Real.sqrt Co)
  have hC : 0≤C := hCi.trans (le_max_left _ _)
  refine ⟨3*C,by positivity,?_⟩
  intro N hN s hs x S
  let α := D.α
  let f := D.F N
  let μ := vlasovMeasure f s
  have hs' := profileTimeInterval_subset hs
  have : IsProbabilityMeasure μ := D.prob N hN s hs'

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
  have hIen : ∫⁻ z,ENNReal.ofReal ‖I z‖ ∂μ≤ENNReal.ofReal (Ci*b^(3-α)) :=
    hi N hN s hs b hb x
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
  have hfm := D.meas N hN s hs'
  have hOen : ∫⁻ z,ENNReal.ofReal (‖O z‖^2) ∂μ≤ENNReal.ofReal (Co*b^(-1+2*d)) :=
    mid_kout_spatial_explicit α d hα hd hd2 hαd f s M.toReal Cr hfm
      (fun u=>by rw [ENNReal.ofReal_toReal hMfinite]; exact hM N s hs u) inferInstance hCr hr b hb hb1 x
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
