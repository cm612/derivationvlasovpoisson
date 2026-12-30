module

public import RieszChaos.ProofsB.S7.S7Bounds

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Metric S7
open scoped ENNReal

/-- A fixed-offset chart gives a cubic ball bound for any measurable
one-particle density with an integrable velocity envelope. -/
theorem cut_repeat_chart_fiber_ball {ρ : Phase → ℝ} (hρ : Measurable ρ)
    {X : Phase → Pos} (hX : Measurable X) {good : Set Phase} (hgood : MeasurableSet good)
    (hinj_good : ∀ v : Pos, InjOn (fun x : Pos => X (x, v)) {x | (x, v) ∈ good})
    (hdiff : ∀ v x : Pos, (x, v) ∈ good → DifferentiableAt ℝ (fun x' : Pos => X (x', v)) x)
    (hdet_good : ∀ v x : Pos, (x, v) ∈ good →
      (1 / 2 : ℝ) ≤ |(fderiv ℝ (fun x' : Pos => X (x', v)) x).det|)
    (target : Pos) {r : ℝ} (hr : 0 ≤ r) {Cdec : ℝ} (hCdec0 : 0 ≤ Cdec)
    (hCdec : ∀ z : Phase, ρ z ≤ Cdec * (1 + ‖velocity z‖ ^ 2) ^ (-2 : ℝ)) :
    oneParticleMeasure ρ (good ∩ X ⁻¹' closedBall target r) ≤
      ENNReal.ofReal ((20 * Cdec * dirichletI2) * r ^ 3) := by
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
        ENNReal.ofReal (20 * Cdec * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) * r ^ 3) := by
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
    have hSv_sub_good : Sv ⊆ {x : Pos | (x, v) ∈ good} := fun x hx => hx.1
    have hinj := (hinj_good v).mono hSv_sub_good
    have hderiv_on : ∀ x ∈ Sv, HasFDerivWithinAt (fun x' : Pos => X (x', v))
        (fderiv ℝ (fun x' : Pos => X (x', v)) x) Sv x :=
      fun x hx => (hdiff v x hx.1).hasFDerivAt.hasFDerivWithinAt
    have hdet : ∀ x ∈ Sv, (1 / 2 : ℝ) ≤
        |(fderiv ℝ (fun x' : Pos => X (x', v)) x).det| := fun x hx => hdet_good v x hx.1
    have hG : ∀ x ∈ Sv, ρ (x, v) ≤ Cdec * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by
      intro x _
      simpa [velocity] using hCdec (x, v)
    have hsub : (fun x : Pos => X (x, v)) '' Sv ⊆ Metric.closedBall target r := by
      rintro y ⟨x, hx, rfl⟩
      exact hx.2
    have hM0 : 0 ≤ Cdec * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) :=
      mul_nonneg hCdec0 (by positivity)
    have hm : 0 < (1 / 2 : ℝ) := by norm_num
    have hbound := lintegral_le_of_injOn_det_ge (μ := (volume : Measure Pos))
      hSvmeas hderiv_on hinj hm hM0 hdet hG hsub
    have hball := volume_closedBall_le_ofReal target hr
    calc (∫⁻ x in Sv, ENNReal.ofReal (ρ (x, v)) ∂(volume : Measure Pos))
        ≤ ENNReal.ofReal ((Cdec * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) / (1 / 2)) *
            volume (Metric.closedBall target r) := hbound
      _ ≤ ENNReal.ofReal ((Cdec * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) / (1 / 2)) *
            ENNReal.ofReal (10 * r ^ 3) :=
          mul_le_mul_right hball _
      _ = ENNReal.ofReal (20 * Cdec * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) * r ^ 3) := by
          rw [← ENNReal.ofReal_mul (div_nonneg hM0 (by norm_num))]
          congr 1
          field_simp
          ring
  have houter : (∫⁻ v : Pos, ∫⁻ x : Pos,
        A.indicator (fun z : Phase => ENNReal.ofReal (ρ z)) (x, v)
          ∂(volume : Measure Pos) ∂(volume : Measure Pos)) ≤
      ∫⁻ v : Pos, ENNReal.ofReal (20 * Cdec * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) * r ^ 3)
        ∂(volume : Measure Pos) :=
    lintegral_mono hinner
  have hfactor : (∫⁻ v : Pos,
        ENNReal.ofReal (20 * Cdec * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) * r ^ 3)
        ∂(volume : Measure Pos)) =
      ENNReal.ofReal (20 * Cdec * r ^ 3) *
        ∫⁻ v : Pos, ENNReal.ofReal ((1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) ∂(volume : Measure Pos) := by
    have hcoe : 0 ≤ 20 * Cdec * r ^ 3 := by positivity
    calc (∫⁻ v : Pos,
          ENNReal.ofReal (20 * Cdec * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) * r ^ 3)
          ∂(volume : Measure Pos))
        = ∫⁻ v : Pos, ENNReal.ofReal (20 * Cdec * r ^ 3) *
            ENNReal.ofReal ((1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) ∂(volume : Measure Pos) := by
            apply lintegral_congr
            intro v
            rw [← ENNReal.ofReal_mul hcoe]
            congr 1
            ring
      _ = ENNReal.ofReal (20 * Cdec * r ^ 3) *
            ∫⁻ v : Pos, ENNReal.ofReal ((1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) ∂(volume : Measure Pos) := by
            rw [lintegral_const_mul' (ENNReal.ofReal (20 * Cdec * r ^ 3)) _ ENNReal.ofReal_ne_top]
  have hI2_eq : (∫⁻ v : Pos, ENNReal.ofReal ((1 + ‖v‖ ^ 2) ^ (-2 : ℝ))
        ∂(volume : Measure Pos)) = ENNReal.ofReal I2 := by
    have hnn : 0 ≤ᵐ[(volume : Measure Pos)] fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) :=
      Filter.Eventually.of_forall fun v => by positivity
    exact (ofReal_integral_eq_lintegral_ofReal hI2_int hnn).symm
  have hfinal : (∫⁻ v : Pos,
        ENNReal.ofReal (20 * Cdec * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) * r ^ 3)
        ∂(volume : Measure Pos)) =
      ENNReal.ofReal (20 * Cdec * I2 * r ^ 3) := by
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
    _ = ENNReal.ofReal (20 * Cdec * I2 * r ^ 3) := hfinal

end RieszChaos.ProofsB
