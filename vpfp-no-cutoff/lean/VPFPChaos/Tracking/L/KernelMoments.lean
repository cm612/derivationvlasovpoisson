module

public import VPFPChaos.Tracking.L.Kernel
public import VPFPChaos.Tracking.L.KernelOutside
public import VPFPChaos.Tracking.L.Neighbour

/-!
# Block L: kernel moment bounds under the spatial law

Using the radial estimates of `LKernel.lean` and the density bound
`trkL_spatialDensity_le`, this file proves the first-moment bound inside a ball
and the second-moment bound outside a ball for `kC(x - y)` under
`trkL_spatialMeasure fIn`.

Main declarations: `trkL_kC_norm_sq`, `trkL_kernel_ball_eq`,
`trkL_kernel_outside_eq`, `trkL_spatial_kernel_ball_le`,
`trkL_spatial_kernel_outside_sq_le`.
-/

@[expose] public section

namespace VPFPChaos.Tracking

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open VPFPChaos.Tracking.X2

/-- `kC` is measurable. -/
lemma trkL_kC_measurable : Measurable kC := by
  unfold kC
  fun_prop

/-- `‖kC z‖² = |z|⁻⁴`. -/
lemma trkL_kC_norm_sq (z : Pos) : ‖kC z‖ ^ 2 = (‖z‖ ^ 4)⁻¹ := by
  rw [trkL_kC_norm_all]
  by_cases h : ‖z‖ = 0
  · simp [h]
  · rw [inv_pow]
    congr 1
    ring

/-- The ball integral of `‖kC (x - y)‖` over `closedBall x r` equals the
centred radial integral over `closedBall 0 r`. -/
lemma trkL_kernel_ball_eq (x : Pos) (r : ℝ) :
    ∫⁻ y in Metric.closedBall x r, ENNReal.ofReal ‖kC (x - y)‖ ∂volume
      = ∫⁻ z in Metric.closedBall (0 : Pos) r, ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) ∂volume := by
  classical
  let f : Pos → ℝ≥0∞ := (Metric.closedBall (0 : Pos) r).indicator
    (fun z : Pos => ENNReal.ofReal ((‖z‖ ^ 2)⁻¹))
  have hfm : Measurable f := by
    have hg : Measurable (fun z : Pos => ENNReal.ofReal ((‖z‖ ^ 2)⁻¹)) :=
      ENNReal.measurable_ofReal.comp (by fun_prop : Measurable fun z : Pos => (‖z‖ ^ 2)⁻¹)
    exact hg.indicator (Metric.isClosed_closedBall.measurableSet)
  have hmp := MeasurePreserving.lintegral_comp (volume.measurePreserving_sub_left x)
    (f := f) hfm
  have hleft : ∫⁻ a, f (x - a) ∂volume =
      ∫⁻ y in Metric.closedBall x r, ENNReal.ofReal ‖kC (x - y)‖ ∂volume := by
    rw [← lintegral_indicator (Metric.isClosed_closedBall.measurableSet)
      (fun y : Pos => ENNReal.ofReal ‖kC (x - y)‖)]
    apply lintegral_congr
    intro y
    by_cases hy : y ∈ Metric.closedBall x r
    · have hy0 : x - y ∈ Metric.closedBall (0 : Pos) r := by
        simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hy
      change (if x - y ∈ Metric.closedBall (0 : Pos) r
          then ENNReal.ofReal ((‖x - y‖ ^ 2)⁻¹) else 0) =
        (if y ∈ Metric.closedBall x r then ENNReal.ofReal ‖kC (x - y)‖ else 0)
      rw [if_pos hy0, if_pos hy, trkL_kC_norm_all]
    · have hy0 : x - y ∉ Metric.closedBall (0 : Pos) r := by
        intro hmem
        apply hy
        simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hmem
      change (if x - y ∈ Metric.closedBall (0 : Pos) r
          then ENNReal.ofReal ((‖x - y‖ ^ 2)⁻¹) else 0) =
        (if y ∈ Metric.closedBall x r then ENNReal.ofReal ‖kC (x - y)‖ else 0)
      rw [if_neg hy0, if_neg hy]
  have hright : ∫⁻ b, f b ∂volume =
      ∫⁻ z in Metric.closedBall (0 : Pos) r, ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) ∂volume := by
    simp only [f]
    exact lintegral_indicator (Metric.isClosed_closedBall.measurableSet)
      (fun z : Pos => ENNReal.ofReal ((‖z‖ ^ 2)⁻¹))
  rw [← hleft, hmp, hright]

/-- The complement integral of `‖kC (x - y)‖²` over `(closedBall x r)ᶜ` equals the
centred radial integral of `|z|⁻⁴` over `(closedBall 0 r)ᶜ`. -/
lemma trkL_kernel_outside_eq (x : Pos) (r : ℝ) :
    ∫⁻ y in (Metric.closedBall x r)ᶜ, ENNReal.ofReal (‖kC (x - y)‖ ^ 2) ∂volume
      = ∫⁻ z in (Metric.closedBall (0 : Pos) r)ᶜ,
          ENNReal.ofReal ((‖z‖ ^ 4)⁻¹) ∂volume := by
  classical
  let f : Pos → ℝ≥0∞ := (Metric.closedBall (0 : Pos) r)ᶜ.indicator
    (fun z : Pos => ENNReal.ofReal ((‖z‖ ^ 4)⁻¹))
  have hfm : Measurable f := by
    have hg : Measurable (fun z : Pos => ENNReal.ofReal ((‖z‖ ^ 4)⁻¹)) :=
      ENNReal.measurable_ofReal.comp (by fun_prop : Measurable fun z : Pos => (‖z‖ ^ 4)⁻¹)
    exact hg.indicator Metric.isClosed_closedBall.measurableSet.compl
  have hmp := MeasurePreserving.lintegral_comp (volume.measurePreserving_sub_left x)
    (f := f) hfm
  have hleft : ∫⁻ a, f (x - a) ∂volume =
      ∫⁻ y in (Metric.closedBall x r)ᶜ, ENNReal.ofReal (‖kC (x - y)‖ ^ 2) ∂volume := by
    rw [← lintegral_indicator Metric.isClosed_closedBall.measurableSet.compl
      (fun y : Pos => ENNReal.ofReal (‖kC (x - y)‖ ^ 2))]
    apply lintegral_congr
    intro y
    simp only [f]
    rw [Set.indicator_apply, Set.indicator_apply]
    by_cases hy : y ∈ (Metric.closedBall x r)ᶜ
    · have hy0 : x - y ∈ (Metric.closedBall (0 : Pos) r)ᶜ := by
        intro hmem
        apply hy
        simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hmem
      rw [if_pos hy0, if_pos hy, trkL_kC_norm_sq]
    · have hy0 : x - y ∉ (Metric.closedBall (0 : Pos) r)ᶜ := by
        intro hmem
        apply hy
        simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hmem
      rw [if_neg hy0, if_neg hy]
  have hright : ∫⁻ b, f b ∂volume =
      ∫⁻ z in (Metric.closedBall (0 : Pos) r)ᶜ,
          ENNReal.ofReal ((‖z‖ ^ 4)⁻¹) ∂volume := by
    simp only [f]
    exact lintegral_indicator Metric.isClosed_closedBall.measurableSet.compl
      (fun z : Pos => ENNReal.ofReal ((‖z‖ ^ 4)⁻¹))
  rw [← hleft, hmp, hright]

/-- **First-moment kernel bound under the spatial law.** For `0 < r ≤ 1`,
`∫_{|x-y| ≤ r} |kC(x-y)| dμ(y) ≤ A · 8π r`, with `A = C₀ ∫ e^{-κ|v|²} dv`. -/
theorem trkL_spatial_kernel_ball_le {T C₀ m κ ν : ℝ} (hC₀ : 0 < C₀) (hm : 3 < m)
    (hκ : 0 < κ) {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hdata : IsData T C₀ m κ ν fIn W E γ)
    (x : Pos) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∫⁻ y in Metric.closedBall x r, ENNReal.ofReal ‖kC (x - y)‖
        ∂(trkL_spatialMeasure fIn)
      ≤ ENNReal.ofReal (trkL_spatialConst C₀ κ * (8 * Real.pi * r)) := by
  set A : ℝ := trkL_spatialConst C₀ κ with hA
  have hApos : 0 < A := by
    dsimp [A]
    unfold trkL_spatialConst
    have hv : 0 < trkX2_velInt κ := trkX2_velInt_pos hκ
    positivity
  have hρ_meas : Measurable (trkL_spatialDensity fIn) := by
    unfold trkL_spatialDensity
    exact Measurable.lintegral_prod_right' (ENNReal.measurable_ofReal.comp hdata.measurable)
  have hk_meas : Measurable fun y : Pos => kC (x - y) :=
    trkL_kC_measurable.comp (measurable_const.sub measurable_id)
  have hg_meas : Measurable (fun y : Pos => ENNReal.ofReal ‖kC (x - y)‖) :=
    ENNReal.measurable_ofReal.comp (continuous_norm.measurable.comp hk_meas)
  have hBmeas : MeasurableSet (Metric.closedBall x r) := Metric.isClosed_closedBall.measurableSet
  calc ∫⁻ y in Metric.closedBall x r, ENNReal.ofReal ‖kC (x - y)‖
        ∂(trkL_spatialMeasure fIn)
      = ∫⁻ y in Metric.closedBall x r,
          trkL_spatialDensity fIn y * ENNReal.ofReal ‖kC (x - y)‖ ∂volume := by
        rw [trkL_spatialMeasure_eq_withDensity hdata.measurable]
        exact setLIntegral_withDensity_eq_setLIntegral_mul (volume) hρ_meas hg_meas hBmeas
    _ ≤ ∫⁻ y in Metric.closedBall x r,
          ENNReal.ofReal A * ENNReal.ofReal ‖kC (x - y)‖ ∂volume := by
        refine lintegral_mono_ae ?_
        filter_upwards [MeasureTheory.ae_restrict_mem hBmeas] with y hy
        have hρle : trkL_spatialDensity fIn y ≤ ENNReal.ofReal A := by
          refine (trkL_spatialDensity_le hC₀ hκ hdata.bound y).trans ?_
          have hpoly : (1 + ‖y‖ ^ 2) ^ (-(m / 2)) ≤ 1 :=
            trkX2_poly_le_one m (by linarith) y
          have hmul : A * (1 + ‖y‖ ^ 2) ^ (-(m / 2)) ≤ A := by
            simpa using mul_le_mul_of_nonneg_left hpoly hApos.le
          exact ENNReal.ofReal_le_ofReal (by simpa [hA] using hmul)
        rw [mul_comm (trkL_spatialDensity fIn y), mul_comm (ENNReal.ofReal A)]
        exact mul_le_mul_right hρle _
    _ = ENNReal.ofReal A *
          ∫⁻ y in Metric.closedBall x r, ENNReal.ofReal ‖kC (x - y)‖ ∂volume := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal A *
          ∫⁻ z in Metric.closedBall (0 : Pos) r, ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) ∂volume := by
        rw [trkL_kernel_ball_eq]
    _ ≤ ENNReal.ofReal A * ENNReal.ofReal (8 * Real.pi * r) := by
        gcongr
        exact trkL_lintegral_norm_inv_sq_ball r hr0
    _ = ENNReal.ofReal (A * (8 * Real.pi * r)) := by
        rw [← ENNReal.ofReal_mul hApos.le]

/-- **Second-moment kernel bound under the spatial law.** For `0 < r ≤ 1`,
`∫_{|x-y| > r} |kC(x-y)|² dμ(y) ≤ A · 8 (∫(1+|z|²)⁻² dz) / r`. -/
theorem trkL_spatial_kernel_outside_sq_le {T C₀ m κ ν : ℝ} (hC₀ : 0 < C₀) (hm : 3 < m)
    (hκ : 0 < κ) {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hdata : IsData T C₀ m κ ν fIn W E γ)
    (x : Pos) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∫⁻ y in (Metric.closedBall x r)ᶜ, ENNReal.ofReal (‖kC (x - y)‖ ^ 2)
        ∂(trkL_spatialMeasure fIn)
      ≤ ENNReal.ofReal (trkL_spatialConst C₀ κ * (8 * trkX2_posInt 4 / r)) := by
  set A : ℝ := trkL_spatialConst C₀ κ with hA
  have hApos : 0 < A := by
    dsimp [A]
    unfold trkL_spatialConst
    have hv : 0 < trkX2_velInt κ := trkX2_velInt_pos hκ
    positivity
  have hρ_meas : Measurable (trkL_spatialDensity fIn) := by
    unfold trkL_spatialDensity
    exact Measurable.lintegral_prod_right' (ENNReal.measurable_ofReal.comp hdata.measurable)
  have hk_meas : Measurable fun y : Pos => kC (x - y) :=
    trkL_kC_measurable.comp (measurable_const.sub measurable_id)
  have hnorm_meas : Measurable fun y : Pos => ‖kC (x - y)‖ :=
    continuous_norm.measurable.comp hk_meas
  have hg_meas : Measurable (fun y : Pos => ENNReal.ofReal (‖kC (x - y)‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      ((by fun_prop : Measurable fun t : ℝ => t ^ 2).comp hnorm_meas)
  have hcomp_meas : MeasurableSet ((Metric.closedBall x r)ᶜ) :=
    Metric.isClosed_closedBall.measurableSet.compl
  have hstep : ∫⁻ y in (Metric.closedBall x r)ᶜ, ENNReal.ofReal (‖kC (x - y)‖ ^ 2)
        ∂(trkL_spatialMeasure fIn)
      ≤ ENNReal.ofReal A *
          ∫⁻ y in (Metric.closedBall x r)ᶜ, ENNReal.ofReal (‖kC (x - y)‖ ^ 2) ∂volume := by
    calc ∫⁻ y in (Metric.closedBall x r)ᶜ, ENNReal.ofReal (‖kC (x - y)‖ ^ 2)
          ∂(trkL_spatialMeasure fIn)
        = ∫⁻ y in (Metric.closedBall x r)ᶜ,
            trkL_spatialDensity fIn y * ENNReal.ofReal (‖kC (x - y)‖ ^ 2) ∂volume := by
          rw [trkL_spatialMeasure_eq_withDensity hdata.measurable]
          exact setLIntegral_withDensity_eq_setLIntegral_mul (volume) hρ_meas hg_meas hcomp_meas
      _ ≤ ∫⁻ y in (Metric.closedBall x r)ᶜ,
            ENNReal.ofReal A * ENNReal.ofReal (‖kC (x - y)‖ ^ 2) ∂volume := by
          refine lintegral_mono_ae ?_
          filter_upwards [MeasureTheory.ae_restrict_mem hcomp_meas] with y hy
          have hρle : trkL_spatialDensity fIn y ≤ ENNReal.ofReal A := by
            refine (trkL_spatialDensity_le hC₀ hκ hdata.bound y).trans ?_
            have hpoly : (1 + ‖y‖ ^ 2) ^ (-(m / 2)) ≤ 1 :=
              trkX2_poly_le_one m (by linarith) y
            have hmul : A * (1 + ‖y‖ ^ 2) ^ (-(m / 2)) ≤ A := by
              simpa using mul_le_mul_of_nonneg_left hpoly hApos.le
            exact ENNReal.ofReal_le_ofReal (by simpa [hA] using hmul)
          rw [mul_comm (trkL_spatialDensity fIn y), mul_comm (ENNReal.ofReal A)]
          exact mul_le_mul_right hρle _
      _ = ENNReal.ofReal A *
            ∫⁻ y in (Metric.closedBall x r)ᶜ,
              ENNReal.ofReal (‖kC (x - y)‖ ^ 2) ∂volume := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hradial : ∫⁻ y in (Metric.closedBall x r)ᶜ, ENNReal.ofReal (‖kC (x - y)‖ ^ 2) ∂volume
      ≤ ENNReal.ofReal (8 * trkX2_posInt 4 / r) := by
    rw [trkL_kernel_outside_eq]
    have hsplit : (Metric.closedBall (0 : Pos) r)ᶜ =
        (Metric.closedBall (0 : Pos) 1 \ Metric.closedBall (0 : Pos) r) ∪
          (Metric.closedBall (0 : Pos) 1)ᶜ := by
      ext z
      simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_sdiff]
      constructor
      · intro hz
        by_cases h1 : z ∈ Metric.closedBall (0 : Pos) 1
        · exact Or.inl ⟨h1, hz⟩
        · exact Or.inr h1
      · rintro (⟨_, hz⟩ | hz)
        · exact hz
        · intro hr
          exact hz (Metric.closedBall_subset_closedBall hr1 hr)
    have hle_union := lintegral_union_le (μ := (volume : Measure Pos))
      (fun z : Pos => ENNReal.ofReal ((‖z‖ ^ 4)⁻¹))
      (Metric.closedBall (0 : Pos) 1 \ Metric.closedBall (0 : Pos) r)
      ((Metric.closedBall (0 : Pos) 1)ᶜ)
    have hann := trkL_lintegral_norm_inv_four_annulus r hr0
    have hout := trkL_lintegral_norm_inv_four_outside
    calc ∫⁻ z in (Metric.closedBall (0 : Pos) r)ᶜ,
          ENNReal.ofReal ((‖z‖ ^ 4)⁻¹) ∂volume
        = ∫⁻ z in (Metric.closedBall (0 : Pos) 1 \ Metric.closedBall (0 : Pos) r) ∪
              (Metric.closedBall (0 : Pos) 1)ᶜ,
            ENNReal.ofReal ((‖z‖ ^ 4)⁻¹) ∂volume := by rw [hsplit]
      _ ≤ (∫⁻ z in (Metric.closedBall (0 : Pos) 1 \ Metric.closedBall (0 : Pos) r),
              ENNReal.ofReal ((‖z‖ ^ 4)⁻¹) ∂volume) +
            ∫⁻ z in (Metric.closedBall (0 : Pos) 1)ᶜ,
              ENNReal.ofReal ((‖z‖ ^ 4)⁻¹) ∂volume := hle_union
      _ ≤ ENNReal.ofReal (4 * trkX2_posInt 4 / r) +
            ENNReal.ofReal (4 * trkX2_posInt 4) := add_le_add hann hout
      _ ≤ ENNReal.ofReal (8 * trkX2_posInt 4 / r) := by
          have hpos : 0 ≤ trkX2_posInt 4 := trkX2_posInt_nonneg 4
          have hnn1 : 0 ≤ 4 * trkX2_posInt 4 / r :=
            div_nonneg (mul_nonneg (by norm_num) hpos) hr0.le
          have hnn2 : 0 ≤ 4 * trkX2_posInt 4 :=
            mul_nonneg (by norm_num) hpos
          rw [← ENNReal.ofReal_add hnn1 hnn2]
          apply ENNReal.ofReal_le_ofReal
          have h1 : 4 * trkX2_posInt 4 ≤ 4 * trkX2_posInt 4 / r := by
            rw [le_div_iff₀ hr0]
            simpa using mul_le_mul_of_nonneg_left hr1 hnn2
          have hEq : 4 * trkX2_posInt 4 / r + 4 * trkX2_posInt 4 / r =
              8 * trkX2_posInt 4 / r := by
            field_simp [hr0.ne']
            ring
          linarith
  calc ∫⁻ y in (Metric.closedBall x r)ᶜ, ENNReal.ofReal (‖kC (x - y)‖ ^ 2)
        ∂(trkL_spatialMeasure fIn)
      ≤ ENNReal.ofReal A *
          ∫⁻ y in (Metric.closedBall x r)ᶜ, ENNReal.ofReal (‖kC (x - y)‖ ^ 2) ∂volume :=
        hstep
    _ ≤ ENNReal.ofReal A * ENNReal.ofReal (8 * trkX2_posInt 4 / r) := by
        gcongr
    _ = ENNReal.ofReal (A * (8 * trkX2_posInt 4 / r)) := by
        rw [← ENNReal.ofReal_mul hApos.le]

end VPFPChaos.Tracking
