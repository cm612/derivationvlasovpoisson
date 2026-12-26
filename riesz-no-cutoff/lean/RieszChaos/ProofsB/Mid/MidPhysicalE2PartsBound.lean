module
public import RieszChaos.ProofsB.Mid.MidPhysicalE2Parts
public import RieszChaos.ProofsB.Mid.MidPhysicalZero
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Filter MeasureTheory Set Finset
open scoped ENNReal Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
/-- Each of eleven physical pieces may be proved separately, with one
uniform constant per piece. The finite assembly uses no N-dependent
union bound or maximum. -/
theorem mid_physical_E2_parts_bound {K : Set ℝ} {sc : ℝ  →  MidScales} (hsc : ShellMidScaleData K sc)
    {α T : ℝ} {f : ℝ  →  Phase  →  ℝ} {Φ : ℝ  →  ℝ  →  Phase  →  Phase} {χ : ℝ  →  ℝ}
    (hα : IsRieszExponent α) (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) (hχ : SmoothCutoff χ)
    (hparts : ∀ m : Fin 11,∀ η : ℝ,0<η → ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) T,
      let V := midPhysicalE2Part (N:=N) α T f Φ χ (sc z) s m
      Measurable V ∧
      (∫⁻ X,ENNReal.ofReal |V X| ∂(productLaw f s N)) ≤ ENNReal.ofReal (C*(N:ℝ)^η*|midRawResidualScale (sc z) N|)) :
    ∀ η : ℝ,0<η → ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) T,
      (∫⁻ X : Config N,ENNReal.ofReal |midPhysicalE2Density α T f Φ χ (sc z) s X| ∂(productLaw f s N)) ≤
        ENNReal.ofReal (C*(N:ℝ)^η*|midRawResidualScale (sc z) N|) := by
  intro η hη
  choose C hC HC using fun m=>hparts m η hη
  have He : ∀ᶠ N : ℕ in atTop,∀ m : Fin 11,∀ z∈K,∀ s∈Icc (0:ℝ) T,
      let V := midPhysicalE2Part (N:=N) α T f Φ χ (sc z) s m
      Measurable V ∧
      (∫⁻ X,ENNReal.ofReal |V X| ∂(productLaw f s N)) ≤ ENNReal.ofReal (C m*(N:ℝ)^η*|midRawResidualScale (sc z) N|) :=
    Filter.eventually_all.mpr HC
  refine ⟨∑ m,C m,sum_nonneg fun m _=>hC m,?_⟩
  filter_upwards [He,mid_physical_scales_eventually hsc] with N hh ha z hz s hs
  let V := midPhysicalE2Density (N:=N) α T f Φ χ (sc z) s
  let W (m : Fin 11) := midPhysicalE2Part (N:=N) α T f Φ χ (sc z) s m
  let B (m : Fin 11) := ENNReal.ofReal (C m*(N:ℝ)^η*|midRawResidualScale (sc z) N|)
  have H := mid_lintegral_finite_parts (μ:=productLaw f s N) V W (fun m=>(hh m z hz s hs).1)
    (mid_physical_E2_parts_eq hα hb hframe hχ (ha z hz) hs) B (fun m=>(hh m z hz s hs).2)
  refine H.trans_eq ?_
  unfold B
  rw [←ENNReal.ofReal_sum_of_nonneg (fun m _=>by positivity [hC m]),sum_mul,sum_mul]
end RieszChaos.ProofsB
