module
public import RieszChaos.ProofsB.Mid.MidE2SmallEval
public import RieszChaos.ProofsB.Mid.MidShiftedTripleFacts
public import RieszChaos.ProofsB.Mid.MidUniformN4Actual
public import RieszChaos.ProofsB.Mid.MidPartL2Conversion
public import RieszChaos.ProofsB.Mid.MidE2UFacts
public import RieszChaos.ProofsB.Mid.MidPhysicalZero
public import RieszChaos.ProofsB.Mid.MidL1Assembly
public import RieszChaos.ProofsB.Mid.MidResidualScalePositive
public import RieszChaos.ProofsB.Mid.MidPhysicalData
public import RieszChaos.ProofsB.N2.N2Scales
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Filter MeasureTheory Set
open scoped ENNReal Topology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 512
/-- Actual N4 contribution (part 2) from its checked uniform second
norm. The fixed-scale square integrability is proved separately
with crude bounds; they never enter the quantitative estimate. -/
theorem mid_uniform_E2_U {K : Set ℝ} {sc : ℝ → MidScales} (hsc : ShellMidScaleData K sc)
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) (hχ : SmoothCutoff χ)
    (hN4 : UniformShellTimeStarBound K T
      (fun z N s=>midRawL2 f s (fun X : Config N=>
        ((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>
          fderiv ℝ (fun v : Pos=>shlP T ((sc z).h N) α χ ((sc z).r N) f Φ s ((X i).1,v) (X j))
            ((X i).2+(N:ℝ)⁻¹•n2A α f χ ((sc z).B N) ((sc z).c N) ((sc z).nu N) ((sc z).L N) s Φ (X i) (X k))
            (((sc z).L N)⁻¹•n2LU α f χ ((sc z).B N) ((sc z).c N) ((sc z).nu N) ((sc z).L N) s Φ (X i) (X k)))))
      (fun z N=>midU (sc z) N)) :
    ∀ η : ℝ,0<η → ∃ C : ℝ,0  ≤  C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) T,
      let V := midPhysicalE2Part (N:=N) α T f Φ χ (sc z) s 2
      Measurable V ∧
      (∫⁻ X,ENNReal.ofReal |V X| ∂(productLaw f s N))  ≤  ENNReal.ofReal (C*(N:ℝ)^η*|midRawResidualScale (sc z) N|) := by
  intro η hη
  obtain ⟨C,hC,HC⟩ := hN4 η hη
  obtain ⟨Ch,hCh,Hh⟩ := hsc.h_little
  have Hsmall := eventually_mul_rpow_neg_le hsc.delta_pos hCh zero_lt_one
  refine ⟨C,hC,?_⟩
  filter_upwards [HC,Hh,Hsmall,hsc.positive_lengths,shellMidScaleData_eventually_basic hsc] with N hc' hh hzsmall hp hbasic z hz s hs V
  let a := sc z
  obtain ⟨hr,hhp,_,_,_,he,_⟩ := hp z hz
  obtain ⟨hB,hc,hL,hν,hcB,hBL,hL1,hν1,hB2⟩ := hbasic z hz
  have hh1 : a.h N  ≤  1 := (hh z hz).trans (by simpa using hzsmall)
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  let μ := productLaw f s N
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_productLaw (hb.isProbabilityMeasure_vlasovMeasure hframe hs')
  obtain ⟨Cp,hCp,HP⟩ := mid_primitive_reg_bound hα hb hframe hχ hr
  obtain ⟨_,_,hgm,hgb⟩ := HP s hs _ hhp hh1
  obtain ⟨hVm,hVI,hV2'⟩ := mid_E2_U_fixed_facts hα hb hframe hχ (show MidPhysicalScales a N from ⟨hr,hhp,hh1,hc,hcB,hν,hL,hL1⟩) hs hgm (by positivity : 0 ≤ Cp*a.h N) hgb
  have H := (mid_real_L1_le_L2 V hVm.aestronglyMeasurable hV2').2
  have hUpos : 0  ≤  midU a N := by simp only [midU,midG,midC2,midM2,midM1,midD]; positivity
  have hR := mid_residual_scale_positive a N hr hhp hc hB hL he hν
  have HN4 : midRawL2 f s V ≤ C*(N:ℝ)^η*midU a N := by
    have H' := hc' z hz s hs
    have hV' := funext (mid_E2_U_eval (N:=N) α T f Φ χ a s)
    change |midRawL2 f s _|  ≤  C*(N:ℝ)^η*|midU a N| at H'
    simp only [midRawL2,abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg hUpos] at H'
    have hV'' := funext (mid_E2_U_eval (N:=N) α T f Φ χ a s)
    change midRawL2 f s (midPhysicalE2Part α T f Φ χ a s 2) ≤ _
    rw [hV'']
    exact H'
  have HH : (∫ X,|V X| ∂μ)  ≤  C*(N:ℝ)^η*|midRawResidualScale a N| :=
    H.trans (HN4.trans (mul_le_mul_of_nonneg_left (hR.2.trans (le_abs_self _)) (by positivity)))
  refine ⟨hVm,?_⟩
  rw [←ofReal_integral_eq_lintegral_ofReal hVI.abs (ae_of_all _ fun _=>abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal HH
end RieszChaos.ProofsB
