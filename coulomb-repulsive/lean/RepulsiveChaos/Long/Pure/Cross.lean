module
public import RepulsiveChaos.Fast.Impact.CrossNorm
public import RepulsiveChaos.Stress.Setting
public import RepulsiveChaos.Infra.Convex

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal

/-- (CH1) For unit vectors the cross norm is the sine of the angle. -/
theorem crossNorm_eq_sine (v w : Pos) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    crossNorm v w = sineAngle v w := by
  simp [crossNorm, sineAngle, hv, hw]

/-- (CH2) Triangle inequality of the rank-one projection metric: by `rankOne_sine` the quantity `sineAngle v w` is the operator norm
of `v⊗v - w⊗w` (first part gives `≤`, the attained `u` of the second part gives `≥`). -/
theorem crossNorm_triangle (u v w : Pos) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    crossNorm u w ≤ crossNorm u v + crossNorm v w := by
  rw [crossNorm_eq_sine u w hu hw, crossNorm_eq_sine u v hu hv, crossNorm_eq_sine v w hv hw]
  obtain ⟨-, x, hx1, hx2⟩ := rankOne_sine u w hu hw
  have h1 := (rankOne_sine u v hu hv).1 x
  have h2 := (rankOne_sine v w hv hw).1 x
  rw [hx1, mul_one] at h1 h2
  have htri : ‖(inner ℝ u x) • u - (inner ℝ w x) • w‖ ≤
      ‖(inner ℝ u x) • u - (inner ℝ v x) • v‖ + ‖(inner ℝ v x) • v - (inner ℝ w x) • w‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  rw [hx2] at htri
  linarith


theorem continuous_crossNorm : Continuous (fun p : Pos × Pos => crossNorm p.1 p.2) := by
  unfold crossNorm
  fun_prop

theorem crossNorm_le_one_of_unit (x y : Pos) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    crossNorm x y ≤ 1 := by
  rw [crossNorm_eq_sine x y hx hy]
  unfold sineAngle
  exact Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (inner ℝ x y : ℝ)])

/-- The cross norm is integrable on a product of probability laws carried by unit vectors. -/
theorem crossNorm_integrable_prod (α β : Measure Pos) [IsProbabilityMeasure α]
    [IsProbabilityMeasure β] (ha : ∀ᵐ x ∂α, ‖x‖ = 1) (hb : ∀ᵐ y ∂β, ‖y‖ = 1) :
    Integrable (fun p : Pos × Pos => crossNorm p.1 p.2) (α.prod β) := by
  refine Integrable.mono' (integrable_const (1:ℝ)) continuous_crossNorm.aestronglyMeasurable ?_
  have h1 : ∀ᵐ p ∂(α.prod β), ‖p.1‖ = 1 := Measure.quasiMeasurePreserving_fst.ae ha
  have h2 : ∀ᵐ p ∂(α.prod β), ‖p.2‖ = 1 := Measure.quasiMeasurePreserving_snd.ae hb
  filter_upwards [h1, h2] with p hp1 hp2
  rw [Real.norm_eq_abs, abs_of_nonneg (crossNorm_nonneg _ _)]
  exact crossNorm_le_one_of_unit _ _ hp1 hp2

theorem integrable_cross_left (x : Pos) (hx : ‖x‖ = 1) (ν : Measure Pos) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ y ∂ν, ‖y‖ = 1) : Integrable (fun y => crossNorm x y) ν := by
  refine Integrable.mono' (integrable_const (1:ℝ)) ?_ ?_
  · exact (continuous_crossNorm.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [hν] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (crossNorm_nonneg _ _)]
    exact crossNorm_le_one_of_unit _ _ hx hy

theorem integrable_cross_right (z : Pos) (hz : ‖z‖ = 1) (ν : Measure Pos) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ y ∂ν, ‖y‖ = 1) : Integrable (fun y => crossNorm y z) ν := by
  refine Integrable.mono' (integrable_const (1:ℝ)) ?_ ?_
  · exact (continuous_crossNorm.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  · filter_upwards [hν] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (crossNorm_nonneg _ _)]
    exact crossNorm_le_one_of_unit _ _ hy hz

/-- Two-step triangle inequality for measure-valued chains: integrating the pointwise
triangle inequality over the middle law. -/
theorem chain_step (μ ν ρ : Measure Pos) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ] (hμ : ∀ᵐ x ∂μ, ‖x‖ = 1) (hν : ∀ᵐ y ∂ν, ‖y‖ = 1)
    (hρ : ∀ᵐ z ∂ρ, ‖z‖ = 1) :
    (∫ x, ∫ z, crossNorm x z ∂ρ ∂μ) ≤
      (∫ x, ∫ y, crossNorm x y ∂ν ∂μ) + ∫ y, ∫ z, crossNorm y z ∂ρ ∂ν := by
  have hpt : ∀ x, ‖x‖ = 1 → ∀ z, ‖z‖ = 1 →
      crossNorm x z ≤ (∫ y, crossNorm x y ∂ν) + ∫ y, crossNorm y z ∂ν := by
    intro x hx z hz
    have hI1 := integrable_cross_left x hx ν hν
    have hI2 := integrable_cross_right z hz ν hν
    calc crossNorm x z = ∫ _y, crossNorm x z ∂ν := by simp
      _ ≤ ∫ y, (crossNorm x y + crossNorm y z) ∂ν :=
          integral_mono_ae (integrable_const _) (hI1.add hI2)
            (by filter_upwards [hν] with y hy; exact crossNorm_triangle x y z hx hy hz)
      _ = (∫ y, crossNorm x y ∂ν) + ∫ y, crossNorm y z ∂ν := integral_add hI1 hI2
  have hfst : ∀ᵐ p ∂(μ.prod ρ), ‖p.1‖ = 1 := Measure.quasiMeasurePreserving_fst.ae hμ
  have hsnd : ∀ᵐ p ∂(μ.prod ρ), ‖p.2‖ = 1 := Measure.quasiMeasurePreserving_snd.ae hρ
  have hPint := crossNorm_integrable_prod μ ρ hμ hρ
  have hμν := crossNorm_integrable_prod μ ν hμ hν
  have hνρ := crossNorm_integrable_prod ν ρ hν hρ
  set A : Pos → ℝ := fun x => ∫ y, crossNorm x y ∂ν with hAdef
  set B : Pos → ℝ := fun z => ∫ y, crossNorm y z ∂ν with hBdef
  have hAint : Integrable A μ := hμν.integral_prod_left
  have hBint : Integrable B ρ := hνρ.integral_prod_right
  have hAP : Integrable (fun p : Pos × Pos => A p.1) (μ.prod ρ) := hAint.comp_fst ρ
  have hBP : Integrable (fun p : Pos × Pos => B p.2) (μ.prod ρ) := hBint.comp_snd μ
  have hpt' : ∀ᵐ p ∂(μ.prod ρ), crossNorm p.1 p.2 ≤ A p.1 + B p.2 := by
    filter_upwards [hfst, hsnd] with p h1 h2
    exact hpt p.1 h1 p.2 h2
  have hmono : ∫ p : Pos × Pos, crossNorm p.1 p.2 ∂(μ.prod ρ) ≤
      ∫ p : Pos × Pos, (A p.1 + B p.2) ∂(μ.prod ρ) :=
    integral_mono_ae hPint (hAP.add hBP) hpt'
  have hLHS : ∫ p : Pos × Pos, crossNorm p.1 p.2 ∂(μ.prod ρ) =
      ∫ x, ∫ z, crossNorm x z ∂ρ ∂μ := integral_prod _ hPint
  rw [integral_add hAP hBP, hLHS] at hmono
  have hA' : ∫ p : Pos × Pos, A p.1 ∂(μ.prod ρ) = ∫ x, ∫ y, crossNorm x y ∂ν ∂μ := by
    rw [integral_fun_fst, probReal_univ, one_smul]
  have hB' : ∫ p : Pos × Pos, B p.2 ∂(μ.prod ρ) = ∫ y, ∫ z, crossNorm y z ∂ρ ∂ν := by
    rw [integral_fun_snd, probReal_univ, one_smul]
    exact (integral_integral_swap hνρ).symm
  rw [hA', hB'] at hmono
  exact hmono

/-- (CH3) Measure-valued chain: for probability measures `ν 0, …, ν (m+1)` on unit vectors with `m ≥ 0`,
`∫∫ crossNorm ∂ν(m+1) ∂ν 0 ≤ ∑_{r ≤ m} ∫∫ crossNorm ∂ν(r+1) ∂ν r`. Induction on `m`, with the
two-step inequality `chain_step` as the induction step. -/
theorem crossNorm_measure_chain (m : ℕ) (ν : ℕ → Measure Pos) (hprob : ∀ r ≤ m + 1, IsProbabilityMeasure (ν r))
    (hunit : ∀ r ≤ m + 1, ∀ᵐ v ∂ν r, ‖v‖ = 1) :
    (∫ x, ∫ y, crossNorm x y ∂ν (m + 1) ∂ν 0) ≤
      ∑ r ∈ Finset.range (m + 1), ∫ x, ∫ y, crossNorm x y ∂ν (r + 1) ∂ν r := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have ih' := ih (fun r hr => hprob r (by omega)) (fun r hr => hunit r (by omega))
    haveI := hprob 0 (by omega)
    haveI := hprob (m + 1) (by omega)
    haveI := hprob (m + 1 + 1) (by omega)
    have hstep := chain_step (ν 0) (ν (m + 1)) (ν (m + 1 + 1)) (hunit 0 (by omega))
      (hunit (m + 1) (by omega)) (hunit (m + 1 + 1) (by omega))
    rw [Finset.sum_range_succ]
    linarith

end RepulsiveChaos
