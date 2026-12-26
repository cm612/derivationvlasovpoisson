module
public import RieszChaos.ProofsB.Mid.MidComplementFacts
public import RieszChaos.ProofsB.Mid.MidOuterM3Rows
public import RieszChaos.ProofsB.Mid.MidPartL2Conversion
public import RieszChaos.ProofsB.Mid.MidPhysicalZero
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Filter MeasureTheory Set
open scoped ENNReal Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
/-- Combine the uniform inner L1 and outer L2 contributions into
the actual complementary physical part; no power loss. -/
theorem mid_uniform_E2_complement {K : Set ℝ} {sc : ℝ → MidScales} (hsc : ShellMidScaleData K sc)
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) (hχ : SmoothCutoff χ)
    (sourceJ : Bool) (hrows : MidOuterM3Rows (K:=K) sc α T f Φ χ sourceJ)
    (hI : ∀ η : ℝ,0<η → ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) T,
      (∫⁻ X : Config N,ENNReal.ofReal |midPhysicalComplementInner α T f Φ χ (sc z) s sourceJ X| ∂(productLaw f s N)) ≤
        ENNReal.ofReal (C*(N:ℝ)^η*|midRawResidualScale (sc z) N|))
    (hO : ∀ η : ℝ,0<η → ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) T,
      midRawL2 f s (midPhysicalComplementOuter (N:=N) α T f Φ χ (sc z) s sourceJ) ≤
        C*(N:ℝ)^η*|midRawResidualScale (sc z) N|) :
    ∀ η : ℝ,0<η → ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) T,
      let V := midPhysicalE2Part (N:=N) α T f Φ χ (sc z) s (if sourceJ then 5 else 4)
      Measurable V ∧
      (∫⁻ X,ENNReal.ofReal |V X| ∂(productLaw f s N)) ≤ ENNReal.ofReal (C*(N:ℝ)^η*|midRawResidualScale (sc z) N|) := by
  intro η hη
  obtain ⟨CI,hCI,HI⟩ := hI η hη
  obtain ⟨CO,hCO,HO⟩ := hO η hη
  obtain ⟨C,hC,H⟩ := hrows 1 zero_lt_one
  refine ⟨CI+CO,by positivity,?_⟩
  filter_upwards [HI,HO,H,mid_physical_scales_eventually hsc,hsc.positive_lengths] with N hi ho hg hscl hp z hz s hs V
  let a := sc z
  obtain ⟨_,_,_,_,_,he,_⟩ := hp z hz
  obtain ⟨hgm,_,_,_,⟨Q,R,hQ,hR,hgb,_,_⟩,_,_,_,_,_,_⟩ := hg z hz s hs
  let I := midPhysicalComplementInner (N:=N) α T f Φ χ a s sourceJ
  let O := midPhysicalComplementOuter (N:=N) α T f Φ χ a s sourceJ
  obtain ⟨hIm,hOm,hO2⟩ := mid_physical_complement_facts hα hb hframe hχ (hscl z hz) hs he sourceJ hgm hQ hgb
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  haveI : IsProbabilityMeasure (productLaw f s N) := isProbabilityMeasure_productLaw (hb.isProbabilityMeasure_vlasovMeasure hframe hs')
  have hV : V=fun X=>I X+O X := funext (mid_physical_complement_eq hα hb hframe χ a hs' sourceJ)
  obtain ⟨hOI,hO1⟩ := mid_real_L1_le_L2 O hOm.aestronglyMeasurable hO2
  have hO' : (∫⁻ X,ENNReal.ofReal |O X| ∂(productLaw f s N)) ≤ ENNReal.ofReal (CO*(N:ℝ)^η*|midRawResidualScale a N|) := by
    rw [←ofReal_integral_eq_lintegral_ofReal hOI.abs (ae_of_all _ fun _=>abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hO1.trans (ho z hz s hs))
  rw [hV]
  refine ⟨hIm.add hOm,?_⟩
  have hsum := lintegral_add_left (hIm.abs.ennreal_ofReal) (fun X=>ENNReal.ofReal |O X|) (μ:=productLaw f s N)
  calc
    _ ≤ ∫⁻ X,ENNReal.ofReal |I X|+ENNReal.ofReal |O X| ∂(productLaw f s N) := by
      apply lintegral_mono
      intro X
      change ENNReal.ofReal |I X+O X| ≤ ENNReal.ofReal |I X|+ENNReal.ofReal |O X|
      rw [←ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)
    _ = _ + _ := hsum
    _ ≤ ENNReal.ofReal (CI*(N:ℝ)^η*|midRawResidualScale a N|)+ENNReal.ofReal (CO*(N:ℝ)^η*|midRawResidualScale a N|) :=
      add_le_add (hi z hz s hs) hO'
    _ = _ := by rw [←ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
end RieszChaos.ProofsB
