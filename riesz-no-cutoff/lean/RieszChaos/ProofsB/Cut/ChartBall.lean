module

public import RieszChaos.ProofsB.Cut.ChartInverse

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Metric S7
open scoped ENNReal

/-- A fixed-offset chart gives a cubic ball bound for any measurable
one-particle density with an integrable velocity envelope. -/
theorem cut_chart_fiber_volume {ρ : Phase → ℝ} (hρ : Measurable ρ)
    {X : Phase → Pos} (hX : Measurable X) {good : Set Phase} (hgood : MeasurableSet good)
    (hco : ∀ v x y : Pos, (x,v) ∈ good → (y,v) ∈ good →
      dist x y ≤ 4 * dist (X (x,v)) (X (y,v)))
    (target : Pos) {r : ℝ} (hr : 0 ≤ r) {Cdec : ℝ} (hCdec0 : 0 ≤ Cdec)
    (hCdec : ∀ z : Phase, ρ z ≤ Cdec * (1 + ‖velocity z‖ ^ 2) ^ (-2 : ℝ)) :
    oneParticleMeasure ρ (good ∩ X ⁻¹' closedBall target r) ≤
      ENNReal.ofReal ((5120 * Cdec * dirichletI2) * r ^ 3) := by
  have hfmeas := hρ.ennreal_ofReal
  classical
  let I2 : ℝ := dirichletI2
  have hI2_int : Integrable (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) (volume : Measure Pos) :=
    dirichletI2_integrable
  have hI2_nonneg : 0 ≤ I2 := dirichletI2_nonneg
  let A : Set Phase := good ∩ X ⁻¹' Metric.closedBall target r
  have hAmeas : MeasurableSet A := hgood.inter (isClosed_closedBall.measurableSet.preimage hX)
  have hinner : ∀ v : Pos,
      (∫⁻ x : Pos, A.indicator (fun z : Phase => ENNReal.ofReal (ρ z)) (x, v)
        ∂(volume : Measure Pos)) ≤
        ENNReal.ofReal (5120 * Cdec * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) * r ^ 3) := by
    intro v
    let Sv : Set Pos := {x : Pos | (x, v) ∈ A}
    have hSvmeas : MeasurableSet Sv :=
      hAmeas.preimage (measurable_prodMk_right (y := v))
    have hEqInner : (∫⁻ x : Pos, A.indicator
          (fun z : Phase => ENNReal.ofReal (ρ z)) (x, v) ∂(volume : Measure Pos)) =
        ∫⁻ x in Sv, ENNReal.ofReal (ρ (x, v)) ∂(volume : Measure Pos) := by
      rw [← lintegral_indicator hSvmeas (fun x : Pos => ENNReal.ofReal (ρ (x, v)))]
      apply lintegral_congr
      intro x
      by_cases hv : (x, v) ∈ A
      · have hvS : x ∈ Sv := hv
        rw [Set.indicator_of_mem hv, Set.indicator_of_mem hvS]
      · have hvS : x ∉ Sv := hv
        rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hvS]
    rw [hEqInner]
    have hvol : volume Sv ≤ ENNReal.ofReal (10 * (8*r)^3) := by
      rcases Sv.eq_empty_or_nonempty with he | ⟨y,hy⟩
      · simp [he]
      refine (measure_mono (t := closedBall y (8*r)) ?_).trans
        (volume_closedBall_le_ofReal y (by positivity))
      intro x hx
      have hx' : dist (X (x,v)) target ≤ r := hx.2
      have hy' : dist (X (y,v)) target ≤ r := hy.2
      have hb := dist_triangle_right (X (x,v)) (X (y,v)) target
      exact (hco v x y hx.1 hy.1).trans (by linarith)
    let M := Cdec * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)
    have hM : 0 ≤ M := by unfold M; positivity
    calc
      _ ≤ ∫⁻ _x in Sv, ENNReal.ofReal M ∂(volume : Measure Pos) := by
        apply lintegral_mono
        intro x
        exact ENNReal.ofReal_le_ofReal (hCdec (x,v))
      _ = ENNReal.ofReal M * volume Sv := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal (10 * (8*r)^3) := mul_le_mul_right hvol _
      _ = _ := by
        rw [← ENNReal.ofReal_mul hM]
        congr 1
        unfold M
        ring
  have houter : (∫⁻ v : Pos, ∫⁻ x : Pos,
        A.indicator (fun z : Phase => ENNReal.ofReal (ρ z)) (x, v)
          ∂(volume : Measure Pos) ∂(volume : Measure Pos)) ≤
      ∫⁻ v : Pos, ENNReal.ofReal (5120 * Cdec * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) * r ^ 3)
        ∂(volume : Measure Pos) :=
    lintegral_mono hinner
  have hfactor : (∫⁻ v : Pos,
        ENNReal.ofReal (5120 * Cdec * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) * r ^ 3)
        ∂(volume : Measure Pos)) =
      ENNReal.ofReal (5120 * Cdec * r ^ 3) *
        ∫⁻ v : Pos, ENNReal.ofReal ((1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) ∂(volume : Measure Pos) := by
    have hcoe : 0 ≤ 5120 * Cdec * r ^ 3 := by positivity
    calc (∫⁻ v : Pos,
          ENNReal.ofReal (5120 * Cdec * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) * r ^ 3)
          ∂(volume : Measure Pos))
        = ∫⁻ v : Pos, ENNReal.ofReal (5120 * Cdec * r ^ 3) *
            ENNReal.ofReal ((1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) ∂(volume : Measure Pos) := by
            apply lintegral_congr
            intro v
            rw [← ENNReal.ofReal_mul hcoe]
            congr 1
            ring
      _ = ENNReal.ofReal (5120 * Cdec * r ^ 3) *
            ∫⁻ v : Pos, ENNReal.ofReal ((1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) ∂(volume : Measure Pos) := by
            rw [lintegral_const_mul' (ENNReal.ofReal (5120 * Cdec * r ^ 3)) _ ENNReal.ofReal_ne_top]
  have hI2_eq : (∫⁻ v : Pos, ENNReal.ofReal ((1 + ‖v‖ ^ 2) ^ (-2 : ℝ))
        ∂(volume : Measure Pos)) = ENNReal.ofReal I2 := by
    have hnn : 0 ≤ᵐ[(volume : Measure Pos)] fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) :=
      Filter.Eventually.of_forall fun v => by positivity
    exact (ofReal_integral_eq_lintegral_ofReal hI2_int hnn).symm
  have hfinal : (∫⁻ v : Pos,
        ENNReal.ofReal (5120 * Cdec * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) * r ^ 3)
        ∂(volume : Measure Pos)) =
      ENNReal.ofReal (5120 * Cdec * I2 * r ^ 3) := by
    rw [hfactor, hI2_eq]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  calc oneParticleMeasure ρ A
      = (∫⁻ v : Pos, ∫⁻ x : Pos,
          A.indicator (fun z : Phase => ENNReal.ofReal (ρ z)) (x, v)
          ∂(volume : Measure Pos) ∂(volume : Measure Pos)) := by
        rw [oneParticleMeasure_apply hAmeas]
        exact phase_setLIntegral_eq_iterated_symm ρ hAmeas hfmeas
    _ ≤ _ := houter
    _ = ENNReal.ofReal (5120 * Cdec * I2 * r ^ 3) := hfinal

end RieszChaos.ProofsB
