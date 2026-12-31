module

public import RieszChaos.ProofsB.Cut.SwcWeightedEdge
public import RieszChaos.ProofsB.Cut.SwcMixtureFiber

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory Filter Function S11
open scoped ENNReal

set_option maxHeartbeats 650000 in
/-- Good mixture edges reduce to the retained pair means without a
positivity hypothesis on the generating density. -/
theorem cut_swc_mixture_good_edge (D : CutTrial)
    (hdec : ∃ C : ℝ, 0 ≤ C ∧ ∀ N s, s ∈ profileTimeInterval D.T → ∀ z : Phase,
      0 ≤ D.F N s z ∧ D.F N s z * (1+‖z‖)^4 ≤ C)
    {η : ℝ} (hscore : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ t ∈ profileTimeInterval D.T,
      ∀ z : Phase, ‖D.a N t z‖ ≤ C*(N:ℝ)^η) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
      ∀ i j : Fin N, i ≠ j → ∀ e ∈ cut_twoVisitFactors i j,
      ∀ u ∈ Ioc 0 (signH D.row N),
      let l := cut_twoVisitMark i j e.2
      let k := e.1
      let q := cut_swc_omitted i j e
      let ρ := productLaw (D.F N) s N
      let G (Z : Config N) :=
        ENNReal.ofReal ‖fderiv ℝ (fun v : Pos => switchC D.χ D.row N ((Z l).1,v) (Z k)) (Z l).2‖
      let F (Z : Config N) := ENNReal.ofReal
        (‖predictionDeltaNoJ D.α D.g s N q Z l‖ + ‖predictionDeltaNoJ D.α D.g s N q Z k‖)
      (∫⁻ Z in cut_chart_good D s N, ENNReal.ofReal (cut_swc_edge D n s i j e u Z) ∂ρ) ≤
        ENNReal.ofReal (C₀ * (N : ℝ)^η * signRstar D.row N ^ (1+(D.row.d : ℝ))) *
          (∫⁻ Z, G Z * F Z ∂ρ) +
        (N : ℝ≥0∞)⁻¹ * (2 * ENNReal.ofReal (C₁ * (N : ℝ)^η * signRstar D.row N ^ (D.row.d : ℝ) *
          (signA D.row N + u) ^ (-1 + (D.row.d : ℝ))) * (∫⁻ Z, G Z ∂ρ)) := by
  obtain ⟨C₀,C₁,hC₀,hC₁,H⟩ := cut_swc_mixture_fiber D hdec hscore
  refine ⟨C₀,C₁,hC₀,hC₁,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),H] with N hN HN
  intro s hs n hn i j hij e he u hu l k q ρ G F
  have hf := cut_path_trial D
  have hs' : s ∈ profileTimeInterval D.T := profileTimeInterval_subset hs
  have hField : Measurable (rieszField D.α D.g s) := by
    have hm : ContinuousOn (fun x : Pos => rieszField D.α D.g s x) univ :=
      (cut_path_field_continuous hf D.flow).comp
        (continuous_const.prodMk continuous_id).continuousOn (fun x hx => ⟨hs',hx⟩)
    exact (continuousOn_univ.mp hm).measurable
  exact cut_swc_weighted_edge_of_fibers_field D n hN s hs hField hij he u
    (cut_chart_good D s N) (cut_path_good_meas D.hα hf D.hχ D.hrow D.flow hs N) _ _
    (HN s hs n hn i j hij e u hu)

end RieszChaos.ProofsB
