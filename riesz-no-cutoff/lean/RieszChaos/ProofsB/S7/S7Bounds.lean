module

public import RieszChaos.ProofsB.S7.S7Core
public import RieszChaos.ProofsB.DensityBounds
public import RieszChaos.ProofsB.RieszFlowPotential

/-!
# S7 bounds from Fubini, the density, and the one-particle position map

This module assembles the Fubini reduction in phase space, the uniform
profile constants, the `c^3` bound from the initial spatial density, and the
`r^3` bound from the position map at fixed velocity.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators InnerProductSpace

namespace RieszChaos.ProofsB.S7

open RieszChaos

/-! ## Fubini in phase space -/

lemma phase_lintegral_eq_iterated {F : Phase → ENNReal}
    (hF : AEMeasurable F (volume : Measure Phase)) :
    (∫⁻ z : Phase, F z ∂(volume : Measure Phase)) =
      ∫⁻ x : Pos, ∫⁻ v : Pos, F (x, v) ∂(volume : Measure Pos) ∂(volume : Measure Pos) := by
  rw [Measure.volume_eq_prod Pos Pos]
  rw [Measure.volume_eq_prod Pos Pos] at hF
  exact lintegral_prod F hF

lemma phase_setLIntegral_eq_iterated (f : Phase → ℝ) {A : Set Phase}
    (hA : MeasurableSet A) (hf : Measurable fun z : Phase => ENNReal.ofReal (f z)) :
    (∫⁻ z in A, ENNReal.ofReal (f z) ∂(volume : Measure Phase)) =
      ∫⁻ x : Pos, ∫⁻ v : Pos, A.indicator (fun z : Phase => ENNReal.ofReal (f z)) (x, v)
        ∂(volume : Measure Pos) ∂(volume : Measure Pos) := by
  rw [← lintegral_indicator hA (fun z : Phase => ENNReal.ofReal (f z))]
  exact phase_lintegral_eq_iterated ((hf.indicator hA).aemeasurable)


lemma phase_lintegral_eq_iterated_symm {F : Phase → ENNReal}
    (hF : AEMeasurable F (volume : Measure Phase)) :
    (∫⁻ z : Phase, F z ∂(volume : Measure Phase)) =
      ∫⁻ v : Pos, ∫⁻ x : Pos, F (x, v) ∂(volume : Measure Pos) ∂(volume : Measure Pos) := by
  rw [Measure.volume_eq_prod Pos Pos]
  rw [Measure.volume_eq_prod Pos Pos] at hF
  exact lintegral_prod_symm F hF

lemma phase_setLIntegral_eq_iterated_symm (f : Phase → ℝ) {A : Set Phase}
    (hA : MeasurableSet A) (hf : Measurable fun z : Phase => ENNReal.ofReal (f z)) :
    (∫⁻ z in A, ENNReal.ofReal (f z) ∂(volume : Measure Phase)) =
      ∫⁻ v : Pos, ∫⁻ x : Pos, A.indicator (fun z : Phase => ENNReal.ofReal (f z)) (x, v)
        ∂(volume : Measure Pos) ∂(volume : Measure Pos) := by
  rw [← lintegral_indicator hA (fun z : Phase => ENNReal.ofReal (f z))]
  exact phase_lintegral_eq_iterated_symm ((hf.indicator hA).aemeasurable)

/-! ## Uniform profile constants and the `c^3` bound -/

/-- The fixed velocity integral `∫ (1+|v|²)^{-2} dv` in `ℝ³`. -/
noncomputable def dirichletI2 : ℝ :=
  ∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) ∂(volume : Measure Pos)

lemma dirichletI2_integrable :
    Integrable (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) (volume : Measure Pos) :=
  integrable_one_add_norm_sq_rpow_neg (p := 2) (by norm_num)

lemma dirichletI2_nonneg : 0 ≤ dirichletI2 :=
  integral_nonneg fun v => by positivity

/-- Uniform velocity-decay majorant of `f_t` on `[0,T+1]`. -/
lemma exists_profile_velocity_majorant {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : StrongProfile α T f) :
    ∃ Cdec : ℝ, 0 ≤ Cdec ∧
      ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
        f t z ≤ Cdec * (1 + ‖velocity z‖ ^ 2) ^ (-2 : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := schwartz_value_bound hf.toBaseProfile.toC2
  refine ⟨C, hC0, fun t ht z => ?_⟩
  have hpos : 0 < f t z := hf.toBaseProfile.positive t ht z
  have hval : f t z ≤ C * (1 + phaseNormSq z) ^ (-4 : ℝ) := by
    simpa [Real.norm_eq_abs, abs_of_pos hpos] using hC t ht z
  have h2 := one_add_phaseNormSq_rpow_neg_four_le z.1 z.2
  have hxle : (1 + ‖z.1‖ ^ 2) ^ (-2 : ℝ) ≤ 1 := by
    have hxbase : 1 ≤ 1 + ‖z.1‖ ^ 2 := by nlinarith [sq_nonneg ‖z.1‖]
    exact Real.rpow_le_one_of_one_le_of_nonpos hxbase (by norm_num)
  calc f t z ≤ C * (1 + phaseNormSq z) ^ (-4 : ℝ) := hval
    _ ≤ C * ((1 + ‖z.1‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖z.2‖ ^ 2) ^ (-2 : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 hC0
    _ ≤ C * (1 * (1 + ‖z.2‖ ^ 2) ^ (-2 : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hC0
        exact mul_le_mul_of_nonneg_right hxle (by positivity)
    _ = C * (1 + ‖velocity z‖ ^ 2) ^ (-2 : ℝ) := by
        rw [one_mul]
        rfl

theorem oneParticleMeasure_position_closedBall_le_of_density
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile α T f)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (ζ : Pos) {c : ℝ} (hc : 0 ≤ c)
    {Mρ : ℝ} (hMρ0 : 0 ≤ Mρ)
    (hMρ : ∀ x : Pos, ∫ v : Pos, f s (x, v) ∂(volume : Measure Pos) ≤ Mρ) :
    oneParticleMeasure (f s) {z : Phase | position z ∈ Metric.closedBall ζ c} ≤
      ENNReal.ofReal (10 * Mρ * c ^ 3) := by
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hfcont : Continuous (f s) :=
    (hf.toBaseProfile.schwartz.contDiff s hsprof).continuous
  have hfmeas : Measurable fun z : Phase => ENNReal.ofReal (f s z) :=
    hfcont.measurable.ennreal_ofReal
  let Cset : Set Phase := {z : Phase | position z ∈ Metric.closedBall ζ c}
  have hCmeas : MeasurableSet Cset := by
    have : Cset = position ⁻¹' Metric.closedBall ζ c := rfl
    rw [this]
    exact Metric.isClosed_closedBall.measurableSet.preimage continuous_fst.measurable
  have hCballmeas : MeasurableSet (Metric.closedBall ζ c : Set Pos) :=
    Metric.isClosed_closedBall.measurableSet
  have hinner : ∀ x : Pos,
      (∫⁻ v : Pos, Cset.indicator (fun z : Phase => ENNReal.ofReal (f s z)) (x, v)
          ∂(volume : Measure Pos)) ≤
        (Metric.closedBall ζ c).indicator (fun _ : Pos => ENNReal.ofReal Mρ) x := by
    intro x
    by_cases hx : x ∈ Metric.closedBall ζ c
    · rw [Set.indicator_of_mem hx]
      have hEq : (fun v : Pos =>
            Cset.indicator (fun z : Phase => ENNReal.ofReal (f s z)) (x, v)) =
          fun v : Pos => ENNReal.ofReal (f s (x, v)) := by
        funext v
        rw [Set.indicator_of_mem (show (x, v) ∈ Cset from hx)]
      rw [hEq]
      have hint : Integrable (fun v : Pos => f s (x, v)) (volume : Measure Pos) :=
        hf.toBaseProfile.classical.spatialDensity_integrable s hsprof x
      have hnn : 0 ≤ᵐ[volume] fun v : Pos => f s (x, v) :=
        Filter.Eventually.of_forall fun v =>
          (hf.toBaseProfile.positive s hsprof (x, v)).le
      rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
      exact ENNReal.ofReal_le_ofReal (hMρ x)
    · rw [Set.indicator_of_notMem hx]
      have hzero : ∀ v : Pos,
          Cset.indicator (fun z : Phase => ENNReal.ofReal (f s z)) (x, v) = 0 := by
        intro v
        rw [Set.indicator_of_notMem]
        intro hmem
        exact hx hmem
      simp [hzero]
  rw [oneParticleMeasure_apply hCmeas]
  rw [phase_setLIntegral_eq_iterated (f s) hCmeas hfmeas]
  have houter : (∫⁻ x : Pos, ∫⁻ v : Pos,
        Cset.indicator (fun z : Phase => ENNReal.ofReal (f s z)) (x, v)
          ∂(volume : Measure Pos) ∂(volume : Measure Pos)) ≤
      ∫⁻ x : Pos, (Metric.closedBall ζ c).indicator (fun _ : Pos => ENNReal.ofReal Mρ) x
        ∂(volume : Measure Pos) :=
    lintegral_mono hinner
  have hclosed : (∫⁻ x : Pos, (Metric.closedBall ζ c).indicator
        (fun _ : Pos => ENNReal.ofReal Mρ) x ∂(volume : Measure Pos)) =
      ENNReal.ofReal Mρ * volume (Metric.closedBall ζ c : Set Pos) := by
    rw [lintegral_indicator hCballmeas (fun _ : Pos => ENNReal.ofReal Mρ)]
    rw [setLIntegral_const]
  have hball := volume_closedBall_le_ofReal ζ hc
  have hstep : (∫⁻ x : Pos, (Metric.closedBall ζ c).indicator
        (fun _ : Pos => ENNReal.ofReal Mρ) x ∂(volume : Measure Pos)) ≤
      ENNReal.ofReal (10 * Mρ * c ^ 3) := by
    rw [hclosed]
    calc ENNReal.ofReal Mρ * volume (Metric.closedBall ζ c : Set Pos)
        ≤ ENNReal.ofReal Mρ * ENNReal.ofReal (10 * c ^ 3) :=
          mul_le_mul_right hball (ENNReal.ofReal Mρ)
      _ = ENNReal.ofReal (Mρ * (10 * c ^ 3)) := by
          rw [ENNReal.ofReal_mul hMρ0]
      _ = ENNReal.ofReal (10 * Mρ * c ^ 3) := by
          congr 1; ring
  exact le_trans houter hstep

theorem oneParticleMeasure_position_closedBall_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (ζ : Pos) {c : ℝ} (hc : 0 ≤ c) :
    ∃ C : ℝ, 0 ≤ C ∧
      oneParticleMeasure (f s) {z : Phase | position z ∈ Metric.closedBall ζ c} ≤
        ENNReal.ofReal (C * c ^ 3) := by
  obtain ⟨Mρ, hMρ0, hMρ⟩ :=
    densityPackage_spatialDensity_uniform_bound hf.toBaseProfile.toC2
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hMρ' : ∀ x : Pos, ∫ v : Pos, f s (x, v) ∂(volume : Measure Pos) ≤ Mρ := by
    intro x
    have h := hMρ s hsprof x
    have hpos : 0 ≤ spatialDensity f s x :=
      (densityPackage_spatialDensity_pos hf.toBaseProfile.toC2 hsprof x).le
    rw [abs_of_nonneg hpos] at h
    simpa [spatialDensity] using h
  refine ⟨10 * Mρ, by positivity, ?_⟩
  have h := oneParticleMeasure_position_closedBall_le_of_density hf hs ζ hc hMρ0 hMρ'
  exact h


theorem oneParticleMeasure_fiber_r3_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile α T f)
    {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N}
    (hN : 1 ≤ N) (hs : s ∈ Set.Icc (0 : ℝ) T)
    (u : ℝ) (Z : Config N)
    (hS5 : S5FiberInput α T f χ row flow n s N i j u Z)
    {r : ℝ} (hr : 0 ≤ r)
    {Cdec : ℝ} (hCdec0 : 0 ≤ Cdec)
    (hCdec : ∀ z : Phase, f s z ≤ Cdec * (1 + ‖velocity z‖ ^ 2) ^ (-2 : ℝ)) :
    oneParticleMeasure (f s)
      {z : Phase | fiberGood α T f χ row flow n s N i j Z z ∧
        ‖fiberX α χ row flow n s N i j u Z z - fiberTarget α χ row flow n s N i j u Z‖ ≤ r} ≤
      ENNReal.ofReal ((20 * Cdec * dirichletI2) * r ^ 3) := by
  classical
  let I2 : ℝ := dirichletI2
  have hI2_int : Integrable (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) (volume : Measure Pos) :=
    dirichletI2_integrable
  have hI2_nonneg : 0 ≤ I2 := dirichletI2_nonneg
  let X : Phase → Pos := fiberX α χ row flow n s N i j u Z
  let target : Pos := fiberTarget α χ row flow n s N i j u Z
  let good : Set Phase := {z : Phase | fiberGood α T f χ row flow n s N i j Z z}
  let A : Set Phase := {z : Phase | fiberGood α T f χ row flow n s N i j Z z ∧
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
  have hfmeas : Measurable fun z : Phase => ENNReal.ofReal (f s z) :=
    (hf.toBaseProfile.schwartz.contDiff s hsprof).continuous.measurable.ennreal_ofReal
  have hinner : ∀ v : Pos,
      (∫⁻ x : Pos, A.indicator (fun z : Phase => ENNReal.ofReal (f s z)) (x, v)
        ∂(volume : Measure Pos)) ≤
        ENNReal.ofReal (20 * Cdec * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) * r ^ 3) := by
    intro v
    let Sv : Set Pos := {x : Pos | (x, v) ∈ A}
    have hSvmeas : MeasurableSet Sv :=
      hAmeas.preimage (measurable_prodMk_right (y := v))
    have hEqInner : (∫⁻ x : Pos, A.indicator
          (fun z : Phase => ENNReal.ofReal (f s z)) (x, v) ∂(volume : Measure Pos)) =
        ∫⁻ x in Sv, ENNReal.ofReal (f s (x, v)) ∂(volume : Measure Pos) := by
      rw [← lintegral_indicator hSvmeas (fun x : Pos => ENNReal.ofReal (f s (x, v)))]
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
    have hG : ∀ x ∈ Sv, f s (x, v) ≤ Cdec * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by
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
    calc (∫⁻ x in Sv, ENNReal.ofReal (f s (x, v)) ∂(volume : Measure Pos))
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
        A.indicator (fun z : Phase => ENNReal.ofReal (f s z)) (x, v)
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
  calc oneParticleMeasure (f s) A
      = (∫⁻ v : Pos, ∫⁻ x : Pos,
          A.indicator (fun z : Phase => ENNReal.ofReal (f s z)) (x, v)
          ∂(volume : Measure Pos) ∂(volume : Measure Pos)) := by
        rw [oneParticleMeasure_apply hAmeas]
        exact phase_setLIntegral_eq_iterated_symm (f s) hAmeas hfmeas
    _ ≤ _ := houter
    _ = ENNReal.ofReal (20 * Cdec * I2 * r ^ 3) := hfinal

end RieszChaos.ProofsB.S7
