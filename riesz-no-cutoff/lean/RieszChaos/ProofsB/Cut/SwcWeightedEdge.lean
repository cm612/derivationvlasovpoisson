module

public import RieszChaos.ProofsB.Cut.SwcWeightedOmitted
public import RieszChaos.ProofsB.Cut.ForestVisitGood
public import RieszChaos.ProofsB.Cut.SwcSoft
public import RieszChaos.ProofsB.Cut.SwitchGradMeas

@[expose] public section
namespace RieszChaos.ProofsB

open Filter MeasureTheory Set Function S11
open scoped ENNReal

private theorem cut_swc_edge_speed_meas {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (r : ScalesRow) {N : ℕ} (hN : 1 ≤ N) (l k : Fin N) :
    Measurable (fun Z : Config N =>
      ENNReal.ofReal ‖fderiv ℝ (fun v : Pos => switchC χ r N ((Z l).1,v) (Z k)) (Z l).2‖) := by
  have hm : Measurable (fun Z : Config N => (Z l,Z k)) :=
    (measurable_pi_apply l).prodMk (measurable_pi_apply k)
  exact ((cut_switch_first_derivative_measurable hχ r hN).comp hm).norm.ennreal_ofReal

set_option maxHeartbeats 750000 in
/-- Fixed-offset switch-edge bound from the two conditional first moments
on a measurable subevent. -/
theorem cut_swc_weighted_edge_of_fibers_field (D : CutTrial)
    (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (s : ℝ) (hs : s ∈ Icc 0 D.T)
    (hField : Measurable (rieszField D.α D.g s))
    {i j : Fin N} (hij : i ≠ j) {e : Fin N × Bool} (he : e ∈ cut_twoVisitFactors i j)
    (u : ℝ) (E : Set (Config N)) (hE : MeasurableSet E) (B₀ B₁ : ℝ≥0∞)
    (H : ∀ Z : Config N,
      let q := cut_swc_omitted i j e
      let U := (update Z q) ⁻¹' E
      let P (z : Phase) := ENNReal.ofReal |cutEta D.χ D.row N u * cut_raw D n N s i j u (update Z q z)|
      let μ := vlasovMeasure (D.F N) s
      (∫⁻ z in U, P z ∂μ) ≤ B₀ ∧
      ∀ ζ : Pos, (∫⁻ z in U, ENNReal.ofReal ‖rieszKernel D.α (ζ-position z)‖ * P z ∂μ) ≤ B₁) :
      let l := cut_twoVisitMark i j e.2
      let k := e.1
      let q := cut_swc_omitted i j e
      let ρ := productLaw (D.F N) s N
      let G (Z : Config N) :=
        ENNReal.ofReal ‖fderiv ℝ (fun v : Pos => switchC D.χ D.row N ((Z l).1,v) (Z k)) (Z l).2‖
      let F (Z : Config N) := ENNReal.ofReal
        (‖predictionDeltaNoJ D.α D.g s N q Z l‖ + ‖predictionDeltaNoJ D.α D.g s N q Z k‖)
      (∫⁻ Z in E, ENNReal.ofReal (cut_swc_edge D n s i j e u Z) ∂ρ) ≤
        B₀ *
          (∫⁻ Z, G Z * F Z ∂ρ) +
        (N : ℝ≥0∞)⁻¹ * (2 * B₁ * (∫⁻ Z, G Z ∂ρ)) := by
  intro l k q ρ G F
  have hG : Measurable G := cut_swc_edge_speed_meas D.hχ D.row hN l k
  have hs' : s ∈ profileTimeInterval D.T := ⟨hs.1,by linarith [hs.2]⟩
  let μ := vlasovMeasure (D.F N) s
  let P := E.indicator (fun Z : Config N => ENNReal.ofReal
    |cutEta D.χ D.row N u * cut_raw D n N s i j u Z|)
  let K (Z : Config N) := ENNReal.ofReal
    (‖rieszKernel D.α (position (Z l) - position (Z q))‖ +
      ‖rieszKernel D.α (position (Z k) - position (Z q))‖)
  have hP : Measurable P := (measurable_const.mul
    (cut_visit_fixed_meas D n N hN s u i j)).abs.ennreal_ofReal.indicator hE
  have hForce (p : Fin N) : Measurable (fun Z : Config N =>
      ‖predictionDeltaNoJ D.α D.g s N q Z p‖) := by
    unfold predictionDeltaNoJ
    exact ((m2_measurable_newtonAccelNoJ N q p).sub
      (hField.comp ((measurable_pi_apply p).fst))).norm
  have hF' : Measurable F := ((hForce l).add (hForce k)).ennreal_ofReal
  have hKm (p : Fin N) : Measurable (fun Z : Config N =>
      ‖rieszKernel D.α (position (Z p) - position (Z q))‖) :=
    ((measurable_rieszKernel D.α).comp ((measurable_pi_apply p).fst.sub
      (measurable_pi_apply q).fst)).norm
  have hK : Measurable K := ((hKm l).add (hKm k)).ennreal_ofReal
  obtain ⟨hlq,_,hqk⟩ := cut_swc_edge_distinct hij he
  refine cut_swc_restricted_edge_marginal D n hN s hs' hij he u E hE B₀ (2*B₁)
    hP hG hF' hK ?_ ?_
  · intro Z
    let U := (update Z q) ⁻¹' E
    have hU : MeasurableSet U := hE.preimage (measurable_update Z)
    rw [show (fun z => P (update Z q z)) = U.indicator (fun z =>
        ENNReal.ofReal |cutEta D.χ D.row N u * cut_raw D n N s i j u (update Z q z)|) from
      (funext fun z => by
        by_cases hz : z ∈ U
        · have hZE : update Z q z ∈ E := hz
          rw [show P (update Z q z) = _ from indicator_of_mem hZE _, indicator_of_mem hz]
        · have hZE : update Z q z ∉ E := hz
          rw [show P (update Z q z) = 0 from indicator_of_notMem hZE _, indicator_of_notMem hz]),
      lintegral_indicator hU]
    exact (H Z).1
  · intro Z
    let U := (update Z q) ⁻¹' E
    have hU : MeasurableSet U := hE.preimage (measurable_update Z)
    let L (z : Phase) := ENNReal.ofReal ‖rieszKernel D.α (position (Z l)-position z)‖
    let R (z : Phase) := ENNReal.ofReal ‖rieszKernel D.α (position (Z k)-position z)‖
    let Q (z : Phase) := ENNReal.ofReal
      |cutEta D.χ D.row N u * cut_raw D n N s i j u (update Z q z)|
    have hpoint (z : Phase) : K (update Z q z) * P (update Z q z) =
        U.indicator (fun z => L z * Q z + R z * Q z) z := by
      by_cases hz : z ∈ U
      · have hZE : update Z q z ∈ E := hz
        rw [show P (update Z q z) = Q z from indicator_of_mem hZE _, indicator_of_mem hz]
        unfold K L R
        rw [update_of_ne hlq, update_of_ne hqk.symm, update_self,
          ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), add_mul]
      · have hZE : update Z q z ∉ E := hz
        rw [show P (update Z q z) = 0 from indicator_of_notMem hZE _, mul_zero, indicator_of_notMem hz]
    change (∫⁻ z, K (update Z q z) * P (update Z q z) ∂μ) ≤ 2*B₁
    simp_rw [hpoint]
    rw [lintegral_indicator hU]
    have hLm : Measurable L := ((measurable_rieszKernel D.α).comp
      (measurable_const.sub measurable_fst)).norm.ennreal_ofReal
    have hQ : Measurable Q := (measurable_const.mul ((cut_visit_fixed_meas D n N hN s u i j).comp
      (measurable_update Z))).abs.ennreal_ofReal
    rw [lintegral_add_left (show Measurable (fun z => L z * Q z) from hLm.mul hQ), two_mul]
    exact add_le_add ((H Z).2 (position (Z l)))
      ((H Z).2 (position (Z k)))

/-- The profile version obtains force measurability from the generating
profile. -/
theorem cut_swc_weighted_edge_of_fibers (D : CutTrial) (hf : BaseProfile D.α D.T D.g)
    (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (s : ℝ) (hs : s ∈ Icc 0 D.T)
    {i j : Fin N} (hij : i ≠ j) {e : Fin N × Bool} (he : e ∈ cut_twoVisitFactors i j)
    (u : ℝ) (E : Set (Config N)) (hE : MeasurableSet E) (B₀ B₁ : ℝ≥0∞)
    (H : ∀ Z : Config N,
      let q := cut_swc_omitted i j e
      let U := (update Z q) ⁻¹' E
      let P (z : Phase) := ENNReal.ofReal |cutEta D.χ D.row N u * cut_raw D n N s i j u (update Z q z)|
      let μ := vlasovMeasure (D.F N) s
      (∫⁻ z in U, P z ∂μ) ≤ B₀ ∧
      ∀ ζ : Pos, (∫⁻ z in U, ENNReal.ofReal ‖rieszKernel D.α (ζ-position z)‖ * P z ∂μ) ≤ B₁) :
      let l := cut_twoVisitMark i j e.2
      let k := e.1
      let q := cut_swc_omitted i j e
      let ρ := productLaw (D.F N) s N
      let G (Z : Config N) :=
        ENNReal.ofReal ‖fderiv ℝ (fun v : Pos => switchC D.χ D.row N ((Z l).1,v) (Z k)) (Z l).2‖
      let F (Z : Config N) := ENNReal.ofReal
        (‖predictionDeltaNoJ D.α D.g s N q Z l‖ + ‖predictionDeltaNoJ D.α D.g s N q Z k‖)
      (∫⁻ Z in E, ENNReal.ofReal (cut_swc_edge D n s i j e u Z) ∂ρ) ≤
        B₀ *
          (∫⁻ Z, G Z * F Z ∂ρ) +
        (N : ℝ≥0∞)⁻¹ * (2 * B₁ * (∫⁻ Z, G Z ∂ρ)) := by
  have hs' : s ∈ profileTimeInterval D.T := profileTimeInterval_subset hs
  exact cut_swc_weighted_edge_of_fibers_field D n hN s hs
    (RieszChaos.Proofs.pr_field_measurable hf.toC2 hs') hij he u E hE B₀ B₁ H

set_option maxHeartbeats 650000 in
/-- The ordinary one-row good-event edge reduces to two retained-edge
integrals with the exact coefficients from the conditional force estimate. -/
theorem cut_swc_weighted_good_edge (D : CutTrial) (hf : BaseProfile D.α D.T D.g)
    (hF : ∀ N, D.F N = D.g) (ha : ∀ N, D.a N = velocityScore D.g) :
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
        ENNReal.ofReal (C₀ * signRstar D.row N ^ (1+(D.row.d : ℝ))) *
          (∫⁻ Z, G Z * F Z ∂ρ) +
        (N : ℝ≥0∞)⁻¹ * (2 * ENNReal.ofReal (C₁ * signRstar D.row N ^ (D.row.d : ℝ) *
          (signA D.row N + u) ^ (-1 + (D.row.d : ℝ))) * (∫⁻ Z, G Z ∂ρ)) := by
  obtain ⟨C₀,C₁,hC₀,hC₁,H⟩ := cut_swc_omitted_ordinary D hf hF ha
  refine ⟨C₀,C₁,hC₀,hC₁,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),H] with N hN HN
  intro s hs n hn i j hij e he u hu l k q ρ G F
  exact cut_swc_weighted_edge_of_fibers D hf n hN s hs hij he u (cut_chart_good D s N)
    (cut_repeat_good_meas D.hα hf.toC2 D.hχ D.hrow D.flow hs N) _ _
    (HN s hs n hn i j hij e u hu)

end RieszChaos.ProofsB
