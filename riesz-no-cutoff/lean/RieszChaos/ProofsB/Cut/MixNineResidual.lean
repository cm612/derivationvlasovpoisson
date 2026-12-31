module

public import RieszChaos.ProofsB.Cut.MixNineDefect
public import RieszChaos.ProofsB.Cut.MixShiftPart
public import RieszChaos.ProofsB.Cut.SubMixtureFixed
public import RieszChaos.ProofsB.Cut.SubMixtureE1Scales
public import RieszChaos.ProofsB.Mid.MidL1Assembly

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Set Filter MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 640000 in
theorem cut_mix_nine_e2_add (D : CutTrial)
    {N : ℕ} {a : MidScales} {s C₁ C₂ : ℝ}
    (hC₁ : 0≤C₁) (hC₂ : 0≤C₂)
    (hM : Measurable (midPhysicalE2Density D.α D.T (D.F N) D.flow.Φ D.χ a s : Config N→ℝ))
    (hBound : (∫⁻ X,ENNReal.ofReal |midPhysicalE2Density D.α D.T (D.F N) D.flow.Φ D.χ a s X|
      ∂productLaw (D.F N) s N)≤ENNReal.ofReal C₁)
    (hI : Integrable (cut_mix_nine_defect D a (N:=N) s) (productLaw (D.F N) s N))
    (hD : configL1Norm (D.F N) s (cut_mix_nine_defect D a (N:=N) s)≤C₂) :
    Integrable (cut_sub_mix_raw_residual D a (N:=N) s) (productLaw (D.F N) s N) ∧
      configL1Norm (D.F N) s (cut_sub_mix_raw_residual D a (N:=N) s)≤C₁+C₂ := by
  let U := midPhysicalE2Density D.α D.T (D.F N) D.flow.Φ D.χ a s (N:=N)
  let W := cut_mix_nine_defect D a (N:=N) s
  let V := cut_sub_mix_raw_residual D a (N:=N) s
  let μ := productLaw (D.F N) s N
  obtain ⟨hIU,hU⟩ := mid_integrable_L1_of_bound U hM.aestronglyMeasurable hC₁ hBound
  have he : V=U+W := by
    funext X
    unfold U W V cut_mix_nine_defect
    simp
  change Integrable V μ ∧ configL1Norm (D.F N) s V≤_
  rw [he]
  refine ⟨hIU.add hI,?_⟩
  have H : (∫ X,|(U+W) X| ∂μ) ≤ ∫ X,|U X|+|W X| ∂μ :=
    integral_mono (hIU.add hI).abs (hIU.abs.add hI.abs) (fun X=>abs_add_le (U X) (W X))
  have he' : (∫ X,|U X|+|W X| ∂μ)=(∫ X,|U X| ∂μ)+∫ X,|W X| ∂μ := integral_add hIU.abs hI.abs
  rw [he'] at H
  exact H.trans (add_le_add hU hD)

set_option maxHeartbeats 750000 in
theorem cut_mix_nine_residual (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N,D.a N=velocityScore (D.F N)) (hα2 : D.α≤2)
    (hAm : cut_mix_nine_A_derivative_meas D)
    {K : Set ℝ} {sc : ℝ→MidScales} (hsc : ShellMidScaleData K sc)
    (hdα : ∀ z∈K,(sc z).d≤2-D.α)
    (hE₁ : cut_sub_mix_e1_rows D K sc) (hparts : ∀ m,cut_mix_shift_part D K sc m) :
    (∀ᶠ N : ℕ in atTop,∀ z∈K,cut_sub_mix_fixed_residuals D (sc z) N) ∧
    UniformShellTimeStarBound K D.T
      (fun z N s=>
        configL1Norm (D.F N) s (cut_sub_mix_e1_raw D (sc z) (N:=N) s)+
        configL1Norm (D.F N) s (fun X : Config N=>particleTransportDerivative D.T (D.S N)
          (midPhysicalZ D.α D.T (D.F N) D.flow.Φ D.χ (sc z)) s X -
          midPhysicalW D.α D.T (D.F N) D.flow.Φ D.χ (sc z) s X))
      (fun z N=>midRawResidualScale (sc z) N+midD (sc z) N/(sc z).h N) := by
  have Hs := mid_physical_scales_eventually hsc
  have HP := cut_mix_shift_sum D hsc hm hparts
  have HD := fun η (hη : 0<η) => cut_mix_nine_defect_row D hm ha hα2 hAm hsc hdα hη
  have H (η : ℝ) (hη : 0<η) :
      ∃ C ≥ 0,∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc 0 D.T,
        let a := sc z
        let E₂ := fun X : Config N=>particleTransportDerivative D.T (D.S N)
          (midPhysicalZ D.α D.T (D.F N) D.flow.Φ D.χ a) s X -
          midPhysicalW D.α D.T (D.F N) D.flow.Φ D.χ a s X
        Integrable E₂ (productLaw (D.F N) s N) ∧
        configL1Norm (D.F N) s E₂≤C*(N:ℝ)^η*(midRawResidualScale a N+midD a N/a.h N) := by
    obtain ⟨A,hA,HA⟩ := HP η hη
    obtain ⟨B,hB,HB⟩ := HD η hη
    refine ⟨A+B,by positivity,?_⟩
    filter_upwards [HA,HB,Hs,hsc.positive_lengths,eventually_ge_atTop (1:ℕ)] with N hA' hB' hS hpos hn z hz s hs a E₂
    let C₁ := A*(N:ℝ)^η*|midRawResidualScale a N|
    let C₂ := B*(N:ℝ)^η*(midD a N/a.h N)
    obtain ⟨hM,hBound⟩ := hA' z hz s hs
    obtain ⟨hDI,hD⟩ := hB' z hz s hs
    have hsc' := hS z hz
    have hEq := cut_sub_mix_actual_residual_ae D hm ha hn a hsc' hs
    obtain ⟨hr,hh,hc,hb,hl,he,hν⟩ := hpos z hz
    have hmb : 0 ≤ midD a N/a.h N := by unfold midD; positivity
    have hC₁ : 0≤C₁ := by unfold C₁; positivity
    have hC₂ : 0≤C₂ := by unfold C₂; positivity
    obtain ⟨hI,hU⟩ := cut_mix_nine_e2_add D hC₁ hC₂ hM hBound hDI hD
    refine ⟨hI.congr hEq.symm,?_⟩
    have hnorm : configL1Norm (D.F N) s E₂=
        configL1Norm (D.F N) s (cut_sub_mix_raw_residual D a (N:=N) s) :=
      integral_congr_ae (hEq.mono fun X hX=>congrArg abs hX)
    rw [hnorm]
    have hres := (mid_residual_scale_positive a N hr hh hc hb hl he hν).1
    refine hU.trans ?_
    unfold C₁ C₂
    rw [abs_of_nonneg hres]
    have h1 : A*(N:ℝ)^η*midRawResidualScale a N ≤ (A+B)*(N:ℝ)^η*midRawResidualScale a N := by gcongr; linarith
    have h2 : B*(N:ℝ)^η*(midD a N/a.h N) ≤ (A+B)*(N:ℝ)^η*(midD a N/a.h N) := by gcongr; linarith
    exact (add_le_add h1 h2).trans_eq (by ring)
  constructor
  · obtain ⟨_,_,HI⟩ := H 1 one_pos
    filter_upwards [hE₁.1,HI] with N h₁ h₂ z hz s hs
    exact ⟨h₁ z hz s hs,(h₂ z hz s hs).1⟩
  · intro η hη
    obtain ⟨A,hA,HA⟩ := hE₁.2 η hη
    obtain ⟨B,hB,HB⟩ := H η hη
    refine ⟨A+B,by positivity,?_⟩
    filter_upwards [HA,HB,hsc.positive_lengths] with N hA' hB' hpos z hz s hs
    let a := sc z
    obtain ⟨hr,hh,hc,hb,hl,he,hν⟩ := hpos z hz
    let E₁ := cut_sub_mix_e1_raw D a (N:=N) s
    let E₂ := fun X : Config N=>particleTransportDerivative D.T (D.S N)
      (midPhysicalZ D.α D.T (D.F N) D.flow.Φ D.χ a) s X -
      midPhysicalW D.α D.T (D.F N) D.flow.Φ D.χ a s X
    have hres := (mid_residual_scale_positive a N hr hh hc hb hl he hν).1
    have hd : 0 ≤ midD a N/a.h N := by unfold midD; positivity
    have he₁ : 0≤configL1Norm (D.F N) s E₁ := integral_nonneg (fun _=>abs_nonneg _)
    have he₂ : 0≤configL1Norm (D.F N) s E₂ := integral_nonneg (fun _=>abs_nonneg _)
    have hA'' := hA' z hz s hs
    change |configL1Norm (D.F N) s E₁| ≤ A*(N:ℝ)^η*|midRawResidualScale a N| at hA''
    rw [abs_of_nonneg he₁,abs_of_nonneg hres] at hA''
    change |configL1Norm (D.F N) s E₁+configL1Norm (D.F N) s E₂| ≤
      (A+B)*(N:ℝ)^η*|midRawResidualScale a N+midD a N/a.h N|
    rw [abs_of_nonneg (add_nonneg he₁ he₂),abs_of_nonneg (add_nonneg hres hd)]
    have hE₁' := hA''.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hd)
      (show 0≤A*(N:ℝ)^η by positivity))
    have hE₂' := (hB' z hz s hs).2
    change configL1Norm (D.F N) s E₂ ≤ B*(N:ℝ)^η*(midRawResidualScale a N+midD a N/a.h N) at hE₂'
    exact (add_le_add hE₁' hE₂').trans_eq (by ring)

end RieszChaos.ProofsB
