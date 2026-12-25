module
public import RieszChaos.ProofsB.Mid.MidRetainedTransfer
public import RieszChaos.ProofsB.Mid.MidRetainedT
public import RieszChaos.ProofsB.Mid.MidShellIProjection
public import RieszChaos.ProofsB.Mid.MidPrimitiveDerivativeCenter
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
/-- Actual N9 retained term: the i projection is controlled by the
velocity transfer row and actual primitive P second row. Only the
quantitative M3 g second row remains explicit. -/
theorem mid_retained_T_actual {α T d : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hα2 : α≤2) (hd : 0≤d) (hdhalf : d<1/2) (hdα : d≤2-α)
    (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ h₀ C C₂ : ℝ,0<h₀ ∧ 0≤C ∧ 0≤C₂ ∧
    ∀ r h : ℝ, 0 < r → r ≤ h → h ≤ h₀ → ∀ s∈Icc 0 T, ∀ c B ν : ℝ, 0 < c → c ≤ B → B ≤ 1 → 0 < ν → ν ≤ 1 → ∀ N : ℕ, 1 ≤ N →
    let p := shlP T h α χ r f Φ s
    let g (i j : Phase) := fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2
    let R := centredKernel α f χ B c ν Φ s s
    let μ := vlasovMeasure f s
    ∀ G : ℝ,0≤G→(∀ i,∫ j,‖g i j‖^2 ∂μ≤G^2)→
    ∫ Z : Config N,(((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>g (Z i) (Z j) (R (Z i) (Z k))))^2
      ∂(Measure.pi fun _ : Fin N=>μ)≤240*(C*(shellJ B c+1 : ℕ)*Real.sqrt h*r^d+G*C₂*c^(-(1:ℝ)/2+d)/Real.sqrt (N:ℝ))^2 := by
  obtain ⟨C,hC,HC⟩ := mid_retained_transfer hα hα2 hd hdα hb hframe hχ
  obtain ⟨C₂,hC₂,H₂⟩ := mid_retained_second_row hα.1 hd hdhalf (by linarith) hb hframe hχ
  obtain ⟨M,hM,HM⟩ := mid_retained_first_row hα hb hframe hχ
  obtain ⟨K,hK,HK⟩ := mid_centered_derivative_uniform hα.1 hb hframe hχ
  obtain ⟨h₁,hh₁,Cp,hCp,HP⟩ := mid_primitive_second_row hα.1 hα2 hd hdα hdhalf hb hframe hχ
  obtain ⟨h₂,hh₂,Cs,hCs,HS⟩ := shl_M1_sup_thm hα.1 hα2 hd hdα hdhalf hχ hb hframe
  obtain ⟨h₃,hh₃,HGc⟩ := mid_primitive_derivative_center hα hα2 hd hdhalf hdα hb hframe hχ
  refine ⟨min 1 (min h₁ (min h₂ h₃)),C*Cp,Real.sqrt C₂,by positivity,mul_nonneg hC hCp,Real.sqrt_nonneg _,?_⟩
  intro r h hr hrh hh0 s hs c B ν hc hcB hB1 hν hν1 N hN p g R μ G hG hg
  have hh : 0<h := hr.trans_le hrh
  have hh1 : h≤1 := hh0.trans (min_le_left _ _)
  have hh2 : h≤h₁ := hh0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hh3 : h≤h₂ := hh0.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hh4 : h≤h₃ := hh0.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  haveI : IsProbabilityMeasure μ := hb.isProbabilityMeasure_vlasovMeasure hframe hs'
  obtain ⟨Cp₀,hCp₀,HP₀⟩ := mid_primitive_reg_bound hα hb hframe hχ hr
  obtain ⟨hpd,hpm,hgmeas,hgb⟩ := HP₀ s hs h hh hh1
  have hpb := HS r h s hr hrh hh3 hs
  have hp2 (i : Phase) : ∫ j,p i j^2 ∂μ≤(Cp*Real.sqrt h*r^d)^2 := (HP r h hr hrh hh2 s hs i).2
  obtain ⟨hRm,hRb,hRc,_⟩ := HM s hs c B ν hc hcB hν
  have hRdm : Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>R (q.1.1,v) q.2) q.1.2) := by
    have H := mid_actual_centered_time_derivative_measurable hα.1 hb hframe hχ hs (L:=1) zero_le_one le_rfl hc hcB hν
    have HH := H.comp (measurable_const.prodMk measurable_id : Measurable (fun q : Phase×Phase=>((0:ℝ),q)))
    change Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>centredKernel α f χ B c ν Φ (s+clamp01 1 0) s (q.1.1,v) q.2) q.1.2) at HH
    simpa [clamp01] using HH
  have hRd (x : Pos) (k : Phase) : Differentiable ℝ (fun v : Pos=>R (x,v) k) := by
    intro v
    have H := (mid_actual_centered_derivative hα.1 hb hframe hχ hs (u:=0) le_rfl zero_le_one hc hcB hν x v k).differentiableAt
    simpa only [add_zero] using H
  let Q := 2*c^(-α)+K*(c^(-(1+α))+ν⁻¹*c^(-α))
  let P0 := Cs*r^(-1+d)+Cp₀*h
  have hQ : 0≤Q := by unfold Q; positivity
  have hP0 : 0≤P0 := by unfold P0; positivity
  have hRdb (i k : Phase) : ‖fderiv ℝ (fun v : Pos=>R (i.1,v) k) i.2‖≤Q := by
    have H := HK s hs 0 le_rfl zero_le_one c B ν hc hcB hν i.1 i.2 k
    simp only [add_zero] at H
    exact H.trans (le_add_of_nonneg_left (by positivity))
  have hProj := mid_vector_i_projection_of_rows hb hframe hs' p R hpd hRd hpm hRm hgmeas hRdm hP0 hQ
    (by positivity : 0≤Cp*Real.sqrt h*r^d) (by positivity : 0≤C*(shellJ B c+1:ℕ))
    (fun i j=>(hpb i j).trans (le_add_of_nonneg_right (by positivity)))
    (fun i k=>(hRb i k).trans (le_add_of_nonneg_right (by positivity)))
    (fun i j=>(hgb i j).trans (le_add_of_nonneg_left (by positivity))) hRdb hp2 (HC s hs c B ν hc hcB hB1 hν hν1)
  have hR2 (i : Phase) : ∫ k,‖R i k‖^2 ∂μ≤(Real.sqrt C₂*c^(-(1:ℝ)/2+d))^2 := by
    have hR (k : Phase) : R i k=midAnnulusRaw α χ c B ν i k-midAnnulusMean α χ c B ν f s i := by
      unfold R centredKernel
      rw [mid_N2_raw_eq,mid_N2_mean_eq hα.1 hb hframe hs' hs' hχ hc hcB hν,hframe.characteristics.identity s hs',hframe.characteristics.identity s hs']
    simp_rw [hR]
    refine (H₂ s hs' c B ν hc (hcB.trans hB1) hcB hν i).trans_eq ?_
    rw [mul_pow,Real.sq_sqrt hC₂,←Real.rpow_natCast,←Real.rpow_mul hc.le]
    congr 1
    ring
  have hgc (i : Phase) (a : Pos) : ∫ j,g i j a ∂μ=0 := by
    have H := HGc r h hr hrh hh4 s hs i
    -- exact commutation with evaluation, using bounded measurable g
    have hgi : Integrable (g i) μ := (integrable_const _).mono' (hgmeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (ae_of_all _ (hgb i))
    have hh := (ContinuousLinearMap.apply ℝ ℝ a).integral_comp_comm hgi
    change (∫ j,g i j a ∂μ)=(∫ j,g i j ∂μ) a at hh
    change (∫ j,g i j ∂μ)=0 at H
    rw [hh,H]
    rfl
  have H := mid_T_norm_of_rows hN g R hgmeas hRm (by positivity : 0≤Cp₀*h) (by positivity : 0≤2*c^(-α)) hG
    (by positivity : 0≤Real.sqrt C₂*c^(-(1:ℝ)/2+d)) (by positivity : 0≤C*(shellJ B c+1:ℕ)*(Cp*Real.sqrt h*r^d))
    hgb hRb hgc hRc hg hR2 hProj
  exact H.trans_eq (by ring)
end RieszChaos.ProofsB
