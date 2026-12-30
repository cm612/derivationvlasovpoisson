module
public import RieszChaos.ProofsB.Mid.MidPhysicalE2Parts
public import RieszChaos.ProofsB.Mid.MidL1Assembly
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Filter MeasureTheory Set
open scoped ENNReal Topology
set_option backward.isDefEq.respectTransparency false
/-- Any true physical part's checked uniform second norm yields its
extended first norm without dimension or N loss, as soon as its
ordinary square integrability is known. -/
theorem mid_part_l1_of_l2 {K : Set ℝ} {sc : ℝ → MidScales}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) (m : Fin 11)
    (hV : ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) T,
      let V := midPhysicalE2Part (N:=N) α T f Φ χ (sc z) s m
      Measurable V ∧ Integrable (fun X=>V X^2) (productLaw f s N))
    (hL2 : UniformShellTimeStarBound K T (fun z N s=>midRawL2 f s (midPhysicalE2Part (N:=N) α T f Φ χ (sc z) s m))
      (fun z N=>midRawResidualScale (sc z) N)) :
    ∀ η : ℝ,0<η → ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) T,
      let V := midPhysicalE2Part (N:=N) α T f Φ χ (sc z) s m
      Measurable V ∧
      (∫⁻ X,ENNReal.ofReal |V X| ∂(productLaw f s N)) ≤ ENNReal.ofReal (C*(N:ℝ)^η*|midRawResidualScale (sc z) N|) := by
  intro η hη
  obtain ⟨C,hC,HC⟩ := hL2 η hη
  refine ⟨C,hC,?_⟩
  filter_upwards [HC,hV] with N hc hv z hz s hs V
  haveI : IsProbabilityMeasure (productLaw f s N) := isProbabilityMeasure_productLaw
    (hb.isProbabilityMeasure_vlasovMeasure hframe ⟨hs.1,by linarith [hs.2]⟩)
  obtain ⟨hVm,hVI⟩ := hv z hz s hs
  obtain ⟨hI,hL1⟩ := mid_real_L1_le_L2 V hVm.aestronglyMeasurable hVI
  have hL2' : midRawL2 f s V ≤ C*(N:ℝ)^η*|midRawResidualScale (sc z) N| := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),midRawL2] using hc z hz s hs
  refine ⟨hVm,?_⟩
  rw [←ofReal_integral_eq_lintegral_ofReal hI.abs (ae_of_all _ fun _=>abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (hL1.trans hL2')
end RieszChaos.ProofsB
