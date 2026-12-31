module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.M7RowFibre.S7.S7Bounds

/-! Version for two laws of
`RieszChaos.ProofsB.M7RowFibre.S7.S7Bounds`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators InnerProductSpace

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S7

open RieszChaos

theorem m7rf_oneParticleMeasure_fiber_r3_le_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : GPack α T f lawN lawD)
    {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N}
    (hN : 1 ≤ N) (hs : s ∈ Set.Icc (0 : ℝ) T)
    (u : ℝ) (Z : Config N)
    (hS5 : m7rf_S5FiberInput α T f χ row flow n s N i j u Z)
    {r : ℝ} (hr : 0 ≤ r)
    {Cdec : ℝ} (hCdec0 : 0 ≤ Cdec)
    (hCdec : ∀ z : Phase, lawD s z ≤ Cdec * (1 + ‖velocity z‖ ^ 2) ^ (-2 : ℝ)) :
    oneParticleMeasure (lawD s)
      {z : Phase | fiberGoodRow α T f χ row flow n s N i j Z z ∧
        ‖fiberX α χ row flow n s N i j u Z z - fiberTarget α χ row flow n s N i j u Z‖ ≤ r} ≤
      ENNReal.ofReal ((20 * Cdec * dirichletI2) * r ^ 3) := by
  classical
  let I2 : ℝ := dirichletI2
  have hI2_int : Integrable (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) (volume : Measure Pos) :=
    dirichletI2_integrable
  have hI2_nonneg : 0 ≤ I2 := dirichletI2_nonneg
  let X : Phase → Pos := fiberX α χ row flow n s N i j u Z
  let target : Pos := fiberTarget α χ row flow n s N i j u Z
  let good : Set Phase := {z : Phase | fiberGoodRow α T f χ row flow n s N i j Z z}
  let A : Set Phase := {z : Phase | fiberGoodRow α T f χ row flow n s N i j Z z ∧
    ‖fiberX α χ row flow n s N i j u Z z - fiberTarget α χ row flow n s N i j u Z‖ ≤ r}
  have hgood_sub : good ⊆ hS5.S := hS5.good_subset_S
  let Y : Phase → Pos := good.piecewise X (fun _ => 0)
  have hXcont_good : ContinuousOn X good := hS5.continuous_X.mono hgood_sub
  have hYmeas : Measurable Y :=
    hXcont_good.measurable_piecewise (continuous_const.continuousOn) hS5.measurable_good
  have hAmeas : MeasurableSet A := by
    have hset : A = good ∩ Y ⁻¹' Metric.closedBall target r := by
      ext z
      constructor
      · intro hz
        refine ⟨hz.1, ?_⟩
        have hYz : Y z = X z := Set.piecewise_eq_of_mem good X (fun _ => 0) hz.1
        simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm, hYz]
        exact hz.2
      · intro hz
        refine ⟨hz.1, ?_⟩
        have hYz : Y z = X z := Set.piecewise_eq_of_mem good X (fun _ => 0) hz.1
        simpa [Metric.mem_closedBall, dist_eq_norm, hYz] using hz.2
    rw [hset]
    exact hS5.measurable_good.inter
      (Metric.isClosed_closedBall.measurableSet.preimage hYmeas)
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hfmeas : Measurable fun z : Phase => ENNReal.ofReal (lawD s z) :=
    (hf.lawD_cont s hsprof).measurable.ennreal_ofReal
  have hinner : ∀ v : Pos,
      (∫⁻ x : Pos, A.indicator (fun z : Phase => ENNReal.ofReal (lawD s z)) (x, v)
        ∂(volume : Measure Pos)) ≤
        ENNReal.ofReal (20 * Cdec * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) * r ^ 3) := by
    intro v
    let Sv : Set Pos := {x : Pos | (x, v) ∈ A}
    have hSvmeas : MeasurableSet Sv :=
      hAmeas.preimage (measurable_prodMk_right (y := v))
    have hEqInner : (∫⁻ x : Pos, A.indicator
          (fun z : Phase => ENNReal.ofReal (lawD s z)) (x, v) ∂(volume : Measure Pos)) =
        ∫⁻ x in Sv, ENNReal.ofReal (lawD s (x, v)) ∂(volume : Measure Pos) := by
      rw [← lintegral_indicator hSvmeas (fun x : Pos => ENNReal.ofReal (lawD s (x, v)))]
      apply lintegral_congr
      intro x
      by_cases hv : (x, v) ∈ A
      · have hvS : x ∈ Sv := hv
        rw [Set.indicator_of_mem hv, Set.indicator_of_mem hvS]
      · have hvS : x ∉ Sv := hv
        rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hvS]
    rw [hEqInner]
    have hinj_good : Set.InjOn (fun x : Pos => X (x, v))
        {x : Pos | (x, v) ∈ good} := by
      refine injOn_x_section_of_estimates (X := X) (S := hS5.S) (good := good)
        (b := signBPrime row N) (h := signH row N)
        (signBPrime_pos' row hN) (signH_pos' row hN) ?_ ?_ ?_ ?_ v
      · intro z z' hz hzd
        exact hS5.good_zone z z' hz hzd
      · intro z hz
        have h := hS5.diff_x z hz
        simpa only [position, velocity, X] using h
      · intro z hz
        have h := hS5.deriv_x_bound z hz
        simpa only [position, velocity, X] using h
      · intro z hz z' hz' hvel hXeq
        exact hS5.preimage_close_x z z' hz hz' hvel hXeq
    have hSv_sub_good : Sv ⊆ {x : Pos | (x, v) ∈ good} := by
      intro x hx
      exact hx.1
    have hinj : Set.InjOn (fun x : Pos => X (x, v)) Sv :=
      hinj_good.mono hSv_sub_good
    have hderiv_on : ∀ x ∈ Sv, HasFDerivWithinAt (fun x' : Pos => X (x', v))
        (fderiv ℝ (fun x' : Pos => X (x', v)) x) Sv x := by
      intro x hx
      have hzS : (x, v) ∈ hS5.S := hgood_sub hx.1
      have h := hS5.diff_x (x, v) hzS
      have hd : DifferentiableAt ℝ (fun x' : Pos => X (x', v)) x := by
        simpa only [position, velocity, X] using h
      exact hd.hasFDerivAt.hasFDerivWithinAt
    have hdet : ∀ x ∈ Sv, (1 / 2 : ℝ) ≤
        |(fderiv ℝ (fun x' : Pos => X (x', v)) x).det| := by
      intro x hx
      have hzS : (x, v) ∈ hS5.S := hgood_sub hx.1
      have h := hS5.det_x_lower (x, v) hzS
      simpa only [position, velocity, X] using h
    have hG : ∀ x ∈ Sv, lawD s (x, v) ≤ Cdec * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by
      intro x _
      simpa [velocity] using hCdec (x, v)
    have hsub : (fun x : Pos => X (x, v)) '' Sv ⊆ Metric.closedBall target r := by
      rintro y ⟨x, hx, rfl⟩
      have hx' : (x, v) ∈ A := hx
      simp only [Metric.mem_closedBall, dist_eq_norm]
      exact hx'.2
    have hM0 : 0 ≤ Cdec * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) :=
      mul_nonneg hCdec0 (by positivity)
    have hm : 0 < (1 / 2 : ℝ) := by norm_num
    have hbound := lintegral_le_of_injOn_det_ge (μ := (volume : Measure Pos))
      hSvmeas hderiv_on hinj hm hM0 hdet hG hsub
    have hball := volume_closedBall_le_ofReal target hr
    calc (∫⁻ x in Sv, ENNReal.ofReal (lawD s (x, v)) ∂(volume : Measure Pos))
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
        A.indicator (fun z : Phase => ENNReal.ofReal (lawD s z)) (x, v)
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
  calc oneParticleMeasure (lawD s) A
      = (∫⁻ v : Pos, ∫⁻ x : Pos,
          A.indicator (fun z : Phase => ENNReal.ofReal (lawD s z)) (x, v)
          ∂(volume : Measure Pos) ∂(volume : Measure Pos)) := by
        rw [oneParticleMeasure_apply hAmeas]
        exact phase_setLIntegral_eq_iterated_symm (lawD s) hAmeas hfmeas
    _ ≤ _ := houter
    _ = ENNReal.ofReal (20 * Cdec * I2 * r ^ 3) := hfinal

end RieszChaos.ProofsB.S7
