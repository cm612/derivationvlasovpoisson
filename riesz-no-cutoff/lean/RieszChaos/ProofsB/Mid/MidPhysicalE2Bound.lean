module
public import RieszChaos.ProofsB.Mid.MidShiftedResidualActualMeas
public import RieszChaos.ProofsB.Mid.MidL1Assembly
public import RieszChaos.ProofsB.Mid.MidPhysicalZero
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Filter MeasureTheory Set
open scoped ENNReal Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
/-- Exact reduction of the shifted residual to a single quantitative
extended first-norm bound of the physical measurable density.
Integrability and the real-star estimate then follow automatically. -/
theorem mid_physical_E2_bound_of_density {K : Set ℝ} {sc : ℝ→MidScales} (hsc : ShellMidScaleData K sc)
    {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase} {χ : ℝ→ℝ}
    (hα : IsRieszExponent α) (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) (hχ : SmoothCutoff χ)
    {S : (N : ℕ) → ℝ → Config N → Config N} (hS : ∀ N,IsRieszParticleFlow α (S N))
    (hD : ∀ η : ℝ,0<η→∃ C : ℝ,0  ≤  C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) T,
      (∫⁻ X : Config N,ENNReal.ofReal |midPhysicalE2Density α T f Φ χ (sc z) s X| ∂(productLaw f s N))  ≤
        ENNReal.ofReal (C*(N:ℝ)^η*|midRawResidualScale (sc z) N|)) :
    (∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) T,Integrable (fun X=>
      particleTransportDerivative T (S N) (midPhysicalZ α T f Φ χ (sc z)) s X-midPhysicalW α T f Φ χ (sc z) s X) (productLaw f s N)) ∧
    UniformShellTimeStarBound K T
      (fun z N s=>configL1Norm f s (fun X=>particleTransportDerivative T (S N) (midPhysicalZ α T f Φ χ (sc z)) s X-midPhysicalW α T f Φ χ (sc z) s X))
      (fun z N=>midRawResidualScale (sc z) N) := by
  have Hsc := mid_physical_scales_eventually hsc
  have H (η : ℝ) (hη : 0<η) :
      ∃ C : ℝ,0  ≤  C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) T,
      let E (X : Config N) := particleTransportDerivative T (S N) (midPhysicalZ α T f Φ χ (sc z)) s X-midPhysicalW α T f Φ χ (sc z) s X
      Integrable E (productLaw f s N) ∧ configL1Norm f s E  ≤  C*(N:ℝ)^η*|midRawResidualScale (sc z) N| := by
    obtain ⟨C,hC,HC⟩ := hD η hη
    refine ⟨C,hC,?_⟩
    filter_upwards [HC,Hsc] with N hc ha z hz s hs E
    let V := midPhysicalE2Density (N:=N) α T f Φ χ (sc z) s
    have hVm := mid_physical_E2_density_measurable (N:=N) hα hb hframe hχ (ha z hz) hs
    obtain ⟨hVI,hVb⟩ := mid_integrable_L1_of_bound V hVm.aestronglyMeasurable (by positivity) (hc z hz s hs)
    have he : ∀ᵐ X ∂(productLaw f s N),E X=V X := mid_physical_E2_ae hα hb hframe hχ (ha z hz) (hS N) hs
    refine ⟨hVI.congr (he.mono fun x hx=>hx.symm),?_⟩
    unfold configL1Norm
    rw [integral_congr_ae (he.mono fun x hx=>congrArg abs hx)]
    exact hVb
  constructor
  · obtain ⟨C,hC,HC⟩ := H 1 zero_lt_one
    exact HC.mono (fun N h z hz s hs=>(h z hz s hs).1)
  · intro η hη
    obtain ⟨C,hC,HC⟩ := H η hη
    refine ⟨C,hC,HC.mono (fun N h z hz s hs=>?_ )⟩
    change |configL1Norm f s _| ≤ C*(N:ℝ)^η*|midRawResidualScale (sc z) N|
    rw [abs_of_nonneg (show 0 ≤ configL1Norm f s _ from integral_nonneg fun _=>abs_nonneg _)]
    exact (h z hz s hs).2
end RieszChaos.ProofsB
