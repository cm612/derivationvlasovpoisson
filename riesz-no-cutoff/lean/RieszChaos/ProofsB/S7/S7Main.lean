module

public import RieszChaos.ProofsB.S7.S7Bounds

/-!
# S7: the mixed bound and the conditional `eq:twopred` assembly

This module proves the mixed `r^3 c^3 / u^3` bound using the
velocity-coordinate position map at fixed initial position, and assembles
the three bounds into the uniform conditional `eq:twopred` estimate.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators InnerProductSpace

namespace RieszChaos.ProofsB.S7

open RieszChaos

theorem oneParticleMeasure_fiber_mixed_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N}
    (hij : i ≠ j) (hN : 1 ≤ N) (hs : s ∈ Set.Icc (0 : ℝ) T)
    (u : ℝ) (hu0 : 0 < u) (Z : Config N)
    (hS5 : S5FiberInput α T f χ row flow n s N i j u Z)
    {Mf : ℝ} (hMf0 : 0 ≤ Mf) (hMf : ∀ z : Phase, f s z ≤ Mf)
    {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) (ζ : Pos) :
    oneParticleMeasure (f s)
      {z : Phase | fiberGood α T f χ row flow n s N i j Z z ∧
        ‖fiberX α χ row flow n s N i j u Z z - fiberTarget α χ row flow n s N i j u Z‖ ≤ r ∧
        ‖position z - ζ‖ ≤ c} ≤
      ENNReal.ofReal (200 * Mf * r ^ 3 * c ^ 3 / u ^ 3) := by
  classical
  let X : Phase → Pos := fiberX α χ row flow n s N i j u Z
  let target : Pos := fiberTarget α χ row flow n s N i j u Z
  let good : Set Phase := {z : Phase | fiberGood α T f χ row flow n s N i j Z z}
  let A : Set Phase := {z : Phase | fiberGood α T f χ row flow n s N i j Z z ∧
    ‖fiberX α χ row flow n s N i j u Z z - fiberTarget α χ row flow n s N i j u Z‖ ≤ r ∧
    ‖position z - ζ‖ ≤ c}
  change oneParticleMeasure (f s) A ≤ _
  have hgood_sub : good ⊆ hS5.S := hS5.good_subset_S
  let Y : Phase → Pos := good.piecewise X (fun _ => 0)
  have hXcont_good : ContinuousOn X good := hS5.continuous_X.mono hgood_sub
  have hYmeas : Measurable Y :=
    hXcont_good.measurable_piecewise (continuous_const.continuousOn) hS5.measurable_good
  have hclosedXmeas : MeasurableSet (good ∩ Y ⁻¹' Metric.closedBall target r) :=
    hS5.measurable_good.inter (Metric.isClosed_closedBall.measurableSet.preimage hYmeas)
  have hEq1 : {z : Phase | z ∈ good ∧ ‖X z - target‖ ≤ r} =
      good ∩ Y ⁻¹' Metric.closedBall target r := by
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
  have hposmeas : MeasurableSet {z : Phase | ‖position z - ζ‖ ≤ c} := by
    have hset : {z : Phase | ‖position z - ζ‖ ≤ c} =
        position ⁻¹' Metric.closedBall ζ c := by
      ext z
      simp [Metric.mem_closedBall, dist_eq_norm]
    rw [hset]
    exact Metric.isClosed_closedBall.measurableSet.preimage continuous_fst.measurable
  have hAmeas : MeasurableSet A := by
    have hset : A = {z : Phase | z ∈ good ∧ ‖X z - target‖ ≤ r} ∩
        {z : Phase | ‖position z - ζ‖ ≤ c} := by
      ext z
      constructor
      · intro hz
        exact ⟨⟨hz.1, hz.2.1⟩, hz.2.2⟩
      · intro hz
        exact ⟨hz.1.1, hz.1.2, hz.2⟩
    rw [hset, hEq1]
    exact hclosedXmeas.inter hposmeas
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hfmeas : Measurable fun z : Phase => ENNReal.ofReal (f s z) :=
    (hf.toBaseProfile.schwartz.contDiff s hsprof).continuous.measurable.ennreal_ofReal
  have hinner : ∀ x : Pos,
      (∫⁻ v : Pos, A.indicator (fun z : Phase => ENNReal.ofReal (f s z)) (x, v)
        ∂(volume : Measure Pos)) ≤
        (Metric.closedBall ζ c).indicator
          (fun _ : Pos => ENNReal.ofReal (20 * Mf * r ^ 3 / u ^ 3)) x := by
    intro x
    by_cases hx : x ∈ Metric.closedBall ζ c
    · rw [Set.indicator_of_mem hx]
      let Sx : Set Pos := {v : Pos | (x, v) ∈ A}
      have hSxmeas : MeasurableSet Sx :=
        hAmeas.preimage (measurable_prodMk_left (x := x))
      have hEqInner : (∫⁻ v : Pos, A.indicator
            (fun z : Phase => ENNReal.ofReal (f s z)) (x, v) ∂(volume : Measure Pos)) =
          ∫⁻ v in Sx, ENNReal.ofReal (f s (x, v)) ∂(volume : Measure Pos) := by
        rw [← lintegral_indicator hSxmeas (fun v : Pos => ENNReal.ofReal (f s (x, v)))]
        apply lintegral_congr
        intro v
        by_cases hv : (x, v) ∈ A
        · have hvS : v ∈ Sx := hv
          rw [Set.indicator_of_mem hv, Set.indicator_of_mem hvS]
        · have hvS : v ∉ Sx := hv
          rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hvS]
      rw [hEqInner]
      have hinj_good : Set.InjOn (fun v : Pos => X (x, v))
          {v : Pos | (x, v) ∈ good} := by
        refine injOn_v_section_of_estimates (X := X) (S := hS5.S) (good := good)
          (b := signBPrime row N) (h := signH row N) (u := u)
          (signBPrime_pos' row hN) (signH_pos' row hN) hu0 ?_ ?_ ?_ ?_ x
        · intro z z' hz hzd
          exact hS5.good_zone z z' hz hzd
        · intro z hz
          have h := hS5.diff_v z hz
          simpa only [position, velocity, X] using h
        · intro z hz
          have h := hS5.deriv_v_bound z hz
          simpa only [position, velocity, X] using h
        · intro z hz z' hz' hpos hXeq
          exact hS5.preimage_close_v z z' hz hz' hpos hXeq
      have hSx_sub_good : Sx ⊆ {v : Pos | (x, v) ∈ good} := by
        intro v hv
        exact hv.1
      have hinj : Set.InjOn (fun v : Pos => X (x, v)) Sx :=
        hinj_good.mono hSx_sub_good
      have hderiv_on : ∀ v ∈ Sx, HasFDerivWithinAt (fun v' : Pos => X (x, v'))
          (fderiv ℝ (fun v' : Pos => X (x, v')) v) Sx v := by
        intro v hv
        have hzS : (x, v) ∈ hS5.S := hgood_sub hv.1
        have h := hS5.diff_v (x, v) hzS
        have hd : DifferentiableAt ℝ (fun v' : Pos => X (x, v')) v := by
          simpa only [position, velocity, X] using h
        exact hd.hasFDerivAt.hasFDerivWithinAt
      have hdet : ∀ v ∈ Sx, u ^ 3 / 2 ≤
          |(fderiv ℝ (fun v' : Pos => X (x, v')) v).det| := by
        intro v hv
        have hzS : (x, v) ∈ hS5.S := hgood_sub hv.1
        have h := hS5.det_v_lower (x, v) hzS
        simpa only [position, velocity, X] using h
      have hG : ∀ v ∈ Sx, f s (x, v) ≤ Mf := fun v _ => hMf (x, v)
      have hsub : (fun v : Pos => X (x, v)) '' Sx ⊆ Metric.closedBall target r := by
        rintro y ⟨v, hv, rfl⟩
        have hv' : (x, v) ∈ A := hv
        simp only [Metric.mem_closedBall, dist_eq_norm]
        exact hv'.2.1
      have hm : 0 < u ^ 3 / 2 := by positivity
      have hbound := lintegral_le_of_injOn_det_ge (μ := (volume : Measure Pos))
        hSxmeas hderiv_on hinj hm hMf0 hdet hG hsub
      have hball := volume_closedBall_le_ofReal target hr
      calc (∫⁻ v in Sx, ENNReal.ofReal (f s (x, v)) ∂(volume : Measure Pos))
          ≤ ENNReal.ofReal (Mf / (u ^ 3 / 2)) * volume (Metric.closedBall target r) :=
            hbound
        _ ≤ ENNReal.ofReal (Mf / (u ^ 3 / 2)) * ENNReal.ofReal (10 * r ^ 3) :=
            mul_le_mul_right hball _
        _ = ENNReal.ofReal (20 * Mf * r ^ 3 / u ^ 3) := by
            rw [← ENNReal.ofReal_mul (div_nonneg hMf0 (by positivity))]
            congr 1
            field_simp [hu0.ne']
            ring
    · rw [Set.indicator_of_notMem hx]
      have hzero : ∀ v : Pos,
          A.indicator (fun z : Phase => ENNReal.ofReal (f s z)) (x, v) = 0 := by
        intro v
        rw [Set.indicator_of_notMem]
        intro hmem
        have hxmem : x ∈ Metric.closedBall ζ c := by
          simp only [Metric.mem_closedBall, dist_eq_norm]
          exact hmem.2.2
        exact hx hxmem
      have hfun : (fun v : Pos => A.indicator
          (fun z : Phase => ENNReal.ofReal (f s z)) (x, v)) = fun _ => 0 :=
        funext hzero
      rw [hfun]
      simp
  rw [oneParticleMeasure_apply hAmeas]
  rw [phase_setLIntegral_eq_iterated (f s) hAmeas hfmeas]
  have houter : (∫⁻ x : Pos, ∫⁻ v : Pos,
        A.indicator (fun z : Phase => ENNReal.ofReal (f s z)) (x, v)
          ∂(volume : Measure Pos) ∂(volume : Measure Pos)) ≤
      ∫⁻ x : Pos, (Metric.closedBall ζ c).indicator
        (fun _ : Pos => ENNReal.ofReal (20 * Mf * r ^ 3 / u ^ 3)) x
        ∂(volume : Measure Pos) :=
    lintegral_mono hinner
  have hclosed : (∫⁻ x : Pos, (Metric.closedBall ζ c).indicator
        (fun _ : Pos => ENNReal.ofReal (20 * Mf * r ^ 3 / u ^ 3)) x
        ∂(volume : Measure Pos)) =
      ENNReal.ofReal (20 * Mf * r ^ 3 / u ^ 3) * volume (Metric.closedBall ζ c : Set Pos) := by
    rw [lintegral_indicator (Metric.isClosed_closedBall.measurableSet), setLIntegral_const]
  have hball2 := volume_closedBall_le_ofReal ζ hc
  have hstep : (∫⁻ x : Pos, (Metric.closedBall ζ c).indicator
        (fun _ : Pos => ENNReal.ofReal (20 * Mf * r ^ 3 / u ^ 3)) x
        ∂(volume : Measure Pos)) ≤ ENNReal.ofReal (200 * Mf * r ^ 3 * c ^ 3 / u ^ 3) := by
    rw [hclosed]
    calc ENNReal.ofReal (20 * Mf * r ^ 3 / u ^ 3) * volume (Metric.closedBall ζ c : Set Pos)
        ≤ ENNReal.ofReal (20 * Mf * r ^ 3 / u ^ 3) * ENNReal.ofReal (10 * c ^ 3) :=
          mul_le_mul_right hball2 _
      _ = ENNReal.ofReal ((20 * Mf * r ^ 3 / u ^ 3) * (10 * c ^ 3)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (200 * Mf * r ^ 3 * c ^ 3 / u ^ 3) := by
          congr 1; ring
  exact le_trans houter hstep


lemma fiberY_eq {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N}
    (hij : i ≠ j) (u : ℝ) (Z : Config N) (z : Phase) :
    predictedPos α χ row flow n s N i j i u (Function.update Z j z) -
        predictedPos α χ row flow n s N i j j u (Function.update Z j z) =
      fiberTarget α χ row flow n s N i j u Z -
        fiberX α χ row flow n s N i j u Z z := by
  rw [fiberTarget_eq hij u Z z]
  rfl

/-- The uniform conditional `eq:twopred` bound.  For every profile there is a
single constant `C` (depending only on the profile and row, not on `N`, the
configuration or the offset) such that, conditioning on all labels except
`j`, the one-particle `f_s`-measure of the good event intersected with
`|X_i(u)-X_j(u)| ≤ r` and `|x_j-ζ| ≤ c` is at most
`C * min (r^3) (min (c^3) (r^3 c^3/u^3))`, uniformly under the explicit S5
inputs `S5FiberInput`. -/
theorem twopred_fiber_bound_uniform
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (flow : IndependentVlasovFlow α T f) {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N},
        i ≠ j → 1 ≤ N → s ∈ Set.Icc (0 : ℝ) T →
        ∀ {u : ℝ}, 0 < u → u ≤ signH row N →
        ∀ (Z : Config N), S5FiberInput α T f χ row flow n s N i j u Z →
        ∀ {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) (ζ : Pos),
          oneParticleMeasure (f s)
            {z : Phase | fiberGood α T f χ row flow n s N i j Z z ∧
              ‖fiberX α χ row flow n s N i j u Z z -
                fiberTarget α χ row flow n s N i j u Z‖ ≤ r ∧
              ‖position z - ζ‖ ≤ c} ≤
            ENNReal.ofReal (C * min (r ^ 3) (min (c ^ 3) (r ^ 3 * c ^ 3 / u ^ 3))) := by
  obtain ⟨Cdec, hCdec0, hCdec⟩ := exists_profile_velocity_majorant hf
  obtain ⟨Mρ, hMρ0, hMρ⟩ := densityPackage_spatialDensity_uniform_bound hf.toBaseProfile.toC2
  let C : ℝ := max (max (20 * Cdec * dirichletI2) (10 * Mρ)) (200 * Cdec)
  have hC0 : 0 ≤ C := by
    have h20 : 0 ≤ 20 * Cdec * dirichletI2 :=
      mul_nonneg (mul_nonneg (by norm_num) hCdec0) dirichletI2_nonneg
    exact le_trans h20 (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨C, hC0, ?_⟩
  intro flow n s N i j hij hN hs u hu0 huh Z hS5 r c hr hc ζ
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hCdec_s : ∀ z : Phase, f s z ≤ Cdec * (1 + ‖velocity z‖ ^ 2) ^ (-2 : ℝ) :=
    hCdec s hsprof
  have hMρ_s : ∀ x : Pos, ∫ v : Pos, f s (x, v) ∂(volume : Measure Pos) ≤ Mρ := by
    intro x
    have h := hMρ s hsprof x
    have hpos : 0 ≤ spatialDensity f s x :=
      (densityPackage_spatialDensity_pos hf.toBaseProfile.toC2 hsprof x).le
    rw [abs_of_nonneg hpos] at h
    simpa [spatialDensity] using h
  have hMf : ∀ z : Phase, f s z ≤ Cdec := by
    intro z
    have hle : (1 + ‖velocity z‖ ^ 2) ^ (-2 : ℝ) ≤ 1 := by
      have hb : 1 ≤ 1 + ‖velocity z‖ ^ 2 := by nlinarith [sq_nonneg ‖velocity z‖]
      exact Real.rpow_le_one_of_one_le_of_nonpos hb (by norm_num)
    calc f s z ≤ Cdec * (1 + ‖velocity z‖ ^ 2) ^ (-2 : ℝ) := hCdec_s z
      _ ≤ Cdec * 1 := mul_le_mul_of_nonneg_left hle hCdec0
      _ = Cdec := mul_one Cdec
  let A : Set Phase := {z : Phase | fiberGood α T f χ row flow n s N i j Z z ∧
    ‖fiberX α χ row flow n s N i j u Z z - fiberTarget α χ row flow n s N i j u Z‖ ≤ r ∧
    ‖position z - ζ‖ ≤ c}
  have hr3 := oneParticleMeasure_fiber_r3_le (f := f) hf (χ := χ) (row := row)
    (flow := flow) hN hs u Z hS5 hr hCdec0 hCdec_s
  have hr3' : oneParticleMeasure (f s) A ≤
      ENNReal.ofReal ((20 * Cdec * dirichletI2) * r ^ 3) := by
    refine le_trans (measure_mono ?_) hr3
    intro z hz
    exact ⟨hz.1, hz.2.1⟩
  have hc3base := oneParticleMeasure_position_closedBall_le_of_density (f := f) hf hs ζ hc
    hMρ0 hMρ_s
  have hc3' : oneParticleMeasure (f s) A ≤ ENNReal.ofReal ((10 * Mρ) * c ^ 3) := by
    refine le_trans (measure_mono ?_) hc3base
    intro z hz
    simp only [Metric.mem_closedBall, dist_eq_norm]
    exact hz.2.2
  have hmixed := oneParticleMeasure_fiber_mixed_le (α := α) (T := T) (f := f)
    hα hf hχ hrow hij hN hs u hu0 Z hS5 hCdec0 hMf hr hc ζ
  have h20_le : 20 * Cdec * dirichletI2 ≤ C :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have h10_le : 10 * Mρ ≤ C :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have h200_le : 200 * Cdec ≤ C := le_max_right _ _
  have hq_nonneg : 0 ≤ r ^ 3 * c ^ 3 / u ^ 3 := by positivity
  have hmin_nonneg : 0 ≤ min (r ^ 3) (min (c ^ 3) (r ^ 3 * c ^ 3 / u ^ 3)) :=
    le_min (pow_nonneg hr 3) (le_min (pow_nonneg hc 3) hq_nonneg)
  have h1 : oneParticleMeasure (f s) A ≤ ENNReal.ofReal (C * r ^ 3) := by
    refine le_trans hr3' ?_
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right h20_le (pow_nonneg hr 3)
  have h2 : oneParticleMeasure (f s) A ≤ ENNReal.ofReal (C * c ^ 3) := by
    refine le_trans hc3' ?_
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right h10_le (pow_nonneg hc 3)
  have h3 : oneParticleMeasure (f s) A ≤
      ENNReal.ofReal (C * (r ^ 3 * c ^ 3 / u ^ 3)) := by
    have hmix_eq : 200 * Cdec * r ^ 3 * c ^ 3 / u ^ 3 =
        (200 * Cdec) * (r ^ 3 * c ^ 3 / u ^ 3) := by ring
    refine le_trans hmixed ?_
    rw [hmix_eq]
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right h200_le hq_nonneg
  have hmin : oneParticleMeasure (f s) A ≤
      min (ENNReal.ofReal (C * r ^ 3))
        (min (ENNReal.ofReal (C * c ^ 3))
          (ENNReal.ofReal (C * (r ^ 3 * c ^ 3 / u ^ 3)))) :=
    le_min h1 (le_min h2 h3)
  have hscale : C * min (r ^ 3) (min (c ^ 3) (r ^ 3 * c ^ 3 / u ^ 3)) =
      min (C * r ^ 3) (min (C * c ^ 3) (C * (r ^ 3 * c ^ 3 / u ^ 3))) := by
    rw [mul_min_of_nonneg (r ^ 3) (min (c ^ 3) (r ^ 3 * c ^ 3 / u ^ 3)) hC0,
      mul_min_of_nonneg (c ^ 3) (r ^ 3 * c ^ 3 / u ^ 3) hC0]
  refine le_trans hmin ?_
  rw [hscale]
  simp [ENNReal.ofReal_min]

theorem twopred_fiber_bound
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N}
    (hij : i ≠ j) (hN : 1 ≤ N) (hs : s ∈ Set.Icc (0 : ℝ) T)
    (u : ℝ) (hu0 : 0 < u) (huh : u ≤ signH row N) (Z : Config N)
    (hS5 : S5FiberInput α T f χ row flow n s N i j u Z)
    {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) (ζ : Pos) :
    ∃ C : ℝ, 0 ≤ C ∧
      oneParticleMeasure (f s)
        {z : Phase | fiberGood α T f χ row flow n s N i j Z z ∧
          ‖fiberX α χ row flow n s N i j u Z z - fiberTarget α χ row flow n s N i j u Z‖ ≤ r ∧
          ‖position z - ζ‖ ≤ c} ≤
        ENNReal.ofReal (C * min (r ^ 3) (min (c ^ 3) (r ^ 3 * c ^ 3 / u ^ 3))) := by
  obtain ⟨C, hC0, hbound⟩ := twopred_fiber_bound_uniform hα hf hχ hrow
  exact ⟨C, hC0, hbound flow hij hN hs hu0 huh Z hS5 hr hc ζ⟩

theorem twopred_fiber_prob_le_predictedPath
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N}
    (hij : i ≠ j) (hN : 1 ≤ N) (hs : s ∈ Set.Icc (0 : ℝ) T)
    (u : ℝ) (hu0 : 0 < u) (huh : u ≤ signH row N) (Z : Config N)
    (hS5 : S5FiberInput α T f χ row flow n s N i j u Z)
    {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) (ζ : Pos) :
    ∃ C : ℝ, 0 ≤ C ∧
      (oneParticleMeasure (f s)
        {z : Phase | PredictionGood 1 α T f χ flow s N (Function.update Z j z) ∧
          ‖position (predictedPath α χ row flow.Φ n s N i j i u (Function.update Z j z)) -
            position (predictedPath α χ row flow.Φ n s N i j j u (Function.update Z j z))‖ ≤ r ∧
          ‖position z - ζ‖ ≤ c}).toReal ≤
        C * min (r ^ 3) (min (c ^ 3) (r ^ 3 * c ^ 3 / u ^ 3)) := by
  obtain ⟨C, hC0, hbound⟩ := twopred_fiber_bound (α := α) (T := T) (f := f)
    hα hf hχ hrow hij hN hs u hu0 huh Z hS5 hr hc ζ
  refine ⟨C, hC0, ?_⟩
  have hset : {z : Phase | PredictionGood 1 α T f χ flow s N (Function.update Z j z) ∧
        ‖position (predictedPath α χ row flow.Φ n s N i j i u (Function.update Z j z)) -
          position (predictedPath α χ row flow.Φ n s N i j j u (Function.update Z j z))‖ ≤ r ∧
        ‖position z - ζ‖ ≤ c} =
      {z : Phase | fiberGood α T f χ row flow n s N i j Z z ∧
        ‖fiberX α χ row flow n s N i j u Z z - fiberTarget α χ row flow n s N i j u Z‖ ≤ r ∧
        ‖position z - ζ‖ ≤ c} := by
    ext z
    constructor
    · intro hz
      refine ⟨hz.1, ?_, hz.2.2⟩
      have hg := fiberY_eq (α := α) (T := T) (f := f) (χ := χ) (row := row)
        (flow := flow) (n := n) (s := s) (N := N) (i := i) (j := j) hij u Z z
      have hnorm : ‖position (predictedPath α χ row flow.Φ n s N i j i u (Function.update Z j z)) -
            position (predictedPath α χ row flow.Φ n s N i j j u (Function.update Z j z))‖ =
          ‖fiberX α χ row flow n s N i j u Z z - fiberTarget α χ row flow n s N i j u Z‖ := by
        have e1 : position (predictedPath α χ row flow.Φ n s N i j i u (Function.update Z j z)) -
              position (predictedPath α χ row flow.Φ n s N i j j u (Function.update Z j z)) =
            predictedPos α χ row flow n s N i j i u (Function.update Z j z) -
              predictedPos α χ row flow n s N i j j u (Function.update Z j z) := rfl
        rw [e1, hg, norm_sub_rev]
      simpa [hnorm] using hz.2.1
    · intro hz
      refine ⟨hz.1, ?_, hz.2.2⟩
      have hg := fiberY_eq (α := α) (T := T) (f := f) (χ := χ) (row := row)
        (flow := flow) (n := n) (s := s) (N := N) (i := i) (j := j) hij u Z z
      have hnorm : ‖position (predictedPath α χ row flow.Φ n s N i j i u (Function.update Z j z)) -
            position (predictedPath α χ row flow.Φ n s N i j j u (Function.update Z j z))‖ =
          ‖fiberX α χ row flow n s N i j u Z z - fiberTarget α χ row flow n s N i j u Z‖ := by
        have e1 : position (predictedPath α χ row flow.Φ n s N i j i u (Function.update Z j z)) -
              position (predictedPath α χ row flow.Φ n s N i j j u (Function.update Z j z)) =
            predictedPos α χ row flow n s N i j i u (Function.update Z j z) -
              predictedPos α χ row flow n s N i j j u (Function.update Z j z) := rfl
        rw [e1, hg, norm_sub_rev]
      simpa [hnorm] using hz.2.1
  rw [hset]
  have hmin_nonneg : 0 ≤ min (r ^ 3) (min (c ^ 3) (r ^ 3 * c ^ 3 / u ^ 3)) := by
    have hq : 0 ≤ r ^ 3 * c ^ 3 / u ^ 3 := by positivity
    exact le_min (pow_nonneg hr 3) (le_min (pow_nonneg hc 3) hq)
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  simpa [ENNReal.toReal_ofReal (mul_nonneg hC0 hmin_nonneg)] using hle

end RieszChaos.ProofsB.S7
