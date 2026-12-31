module
public import VPFPChaos.Tracking.L.TruncatedCoulomb
public import VPFPChaos.Tracking.L.InitialForce

/-!
# Block L: sharpness of the uniform density hypothesis

The truncated-Coulomb convergence lemma requires a uniform density bound for the measures
involved.  This file gives an explicit sequence of probability measures with a spike
approaching the evaluation point: they converge weakly against every bounded continuous
test function, but the Coulomb potential at the origin diverges.  Hence no convergence
statement for `∫ kC (x - y) dμ_n` can hold from weak convergence alone; a uniform
small-ball bound (such as `trkL_densityBoundedBy M`) is essential.
-/

@[expose] public section

namespace VPFPChaos.Tracking

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

/-- The first standard basis vector of `Pos = ℝ³`. -/
noncomputable def trkL_sharp_e1 : Pos := EuclideanSpace.single 0 (1 : ℝ)

/-- `trkL_sharp_e1` has norm one. -/
lemma trkL_sharp_e1_norm : ‖trkL_sharp_e1‖ = 1 :=
  EuclideanSpace.orthonormal_single.1 0

/-- The weight of the moving spike. -/
noncomputable def trkL_sharp_weight (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

/-- The moving spike point `(n+1)⁻¹ e₁`. -/
noncomputable def trkL_sharp_point (n : ℕ) : Pos := trkL_sharp_weight n • trkL_sharp_e1

/-- The probability measure `(1 - 1/(n+1)) δ₀ + (1/(n+1)) δ_{(n+1)⁻¹ e₁}`. -/
noncomputable def trkL_sharp_measure (n : ℕ) : Measure Pos :=
  ENNReal.ofReal (1 - trkL_sharp_weight n) • Measure.dirac (0 : Pos) +
    ENNReal.ofReal (trkL_sharp_weight n) • Measure.dirac (trkL_sharp_point n)

/-- The spike weight is positive. -/
lemma trkL_sharp_weight_pos (n : ℕ) : 0 < trkL_sharp_weight n := by
  unfold trkL_sharp_weight
  positivity

/-- The spike weight is at most one. -/
lemma trkL_sharp_weight_le_one (n : ℕ) : trkL_sharp_weight n ≤ 1 := by
  unfold trkL_sharp_weight
  rw [div_le_one (by positivity)]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-- The moving spike has norm `1/(n+1)`. -/
lemma trkL_sharp_point_norm (n : ℕ) : ‖trkL_sharp_point n‖ = trkL_sharp_weight n := by
  unfold trkL_sharp_point
  rw [norm_smul, trkL_sharp_e1_norm, mul_one, Real.norm_eq_abs,
    abs_of_pos (trkL_sharp_weight_pos n)]

/-- The spike points converge to the origin. -/
lemma trkL_sharp_point_tendsto : Tendsto trkL_sharp_point atTop (𝓝 (0 : Pos)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  have hw : Tendsto trkL_sharp_weight atTop (𝓝 (0 : ℝ)) := by
    unfold trkL_sharp_weight
    simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine hw.congr' ?_
  filter_upwards with n
  exact (trkL_sharp_point_norm n).symm

/-- Every `trkL_sharp_measure n` is a probability measure. -/
lemma trkL_sharp_measure_isProbability (n : ℕ) :
    IsProbabilityMeasure (trkL_sharp_measure n) := by
  constructor
  unfold trkL_sharp_measure
  have h0 : 0 ≤ 1 - trkL_sharp_weight n := by
    linarith [trkL_sharp_weight_le_one n]
  have h1 : 0 ≤ trkL_sharp_weight n := (trkL_sharp_weight_pos n).le
  simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h0 h1]
  norm_num

/-- The integral of a vector-valued function against the spike measure. -/
lemma trkL_sharp_integral {G : Pos → Pos} (n : ℕ) :
    ∫ y, G y ∂(trkL_sharp_measure n)
      = (1 - trkL_sharp_weight n) • G 0
        + trkL_sharp_weight n • G (trkL_sharp_point n) := by
  have hint0 : Integrable G (ENNReal.ofReal (1 - trkL_sharp_weight n) • Measure.dirac (0 : Pos)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hint1 : Integrable G
      (ENNReal.ofReal (trkL_sharp_weight n) • Measure.dirac (trkL_sharp_point n)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  unfold trkL_sharp_measure
  rw [integral_add_measure hint0 hint1, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  have h0 : 0 ≤ 1 - trkL_sharp_weight n := by linarith [trkL_sharp_weight_le_one n]
  have h1 : 0 ≤ trkL_sharp_weight n := (trkL_sharp_weight_pos n).le
  rw [ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal h1]

/-- **Weak convergence of the spike measures.** Every bounded continuous test function
has integrals converging to the value at the origin. -/
lemma trkL_sharp_weak_tendsto (G : Pos → Pos) (hG : Continuous G)
    (_hGb : ∃ B : ℝ, ∀ y : Pos, ‖G y‖ ≤ B) :
    Tendsto (fun n : ℕ => ∫ y, G y ∂(trkL_sharp_measure n)) atTop (𝓝 (G 0)) := by
  have hw : Tendsto trkL_sharp_weight atTop (𝓝 (0 : ℝ)) := by
    unfold trkL_sharp_weight
    simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hw1 : Tendsto (fun n : ℕ => 1 - trkL_sharp_weight n) atTop (𝓝 (1 - 0 : ℝ)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub hw
  have hpt : Tendsto (fun n : ℕ => trkL_sharp_point n) atTop (𝓝 (0 : Pos)) :=
    trkL_sharp_point_tendsto
  have hGp : Tendsto (fun n : ℕ => G (trkL_sharp_point n)) atTop (𝓝 (G 0)) :=
    (hG.tendsto 0).comp hpt
  have hsum : Tendsto
      (fun n : ℕ => (1 - trkL_sharp_weight n) • G 0 + trkL_sharp_weight n • G (trkL_sharp_point n))
      atTop (𝓝 ((1 - 0 : ℝ) • G 0 + (0 : ℝ) • G 0)) := by
    refine Tendsto.add ?_ ?_
    · exact hw1.smul (tendsto_const_nhds (x := G 0))
    · exact hw.smul hGp
  have hfun : Tendsto (fun n : ℕ => ∫ y, G y ∂(trkL_sharp_measure n))
      atTop (𝓝 ((1 - 0 : ℝ) • G 0 + (0 : ℝ) • G 0)) := by
    refine hsum.congr' ?_
    filter_upwards with n
    exact (trkL_sharp_integral (G := G) n).symm
  simpa using hfun

/-- The Coulomb kernel at the reflected spike point. -/
lemma trkL_sharp_kC_point (n : ℕ) :
    kC (0 - trkL_sharp_point n) = (-(((n : ℝ) + 1) ^ 2)) • trkL_sharp_e1 := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnorm : ‖(0 : Pos) - trkL_sharp_point n‖ = 1 / ((n : ℝ) + 1) := by
    rw [zero_sub, norm_neg, trkL_sharp_point_norm, trkL_sharp_weight]
  have hx : (0 : Pos) - trkL_sharp_point n = (-trkL_sharp_weight n) • trkL_sharp_e1 := by
    unfold trkL_sharp_point
    rw [zero_sub, ← neg_smul]
  unfold kC
  rw [hnorm, hx, smul_smul]
  congr 1
  unfold trkL_sharp_weight
  field_simp [hpos.ne']

/-- The Coulomb integral against the spike measure is `-(n+1) e₁`. -/
lemma trkL_sharp_coulomb_integral (n : ℕ) :
    ∫ y, kC (0 - y) ∂(trkL_sharp_measure n) = (-((n : ℝ) + 1)) • trkL_sharp_e1 := by
  rw [trkL_sharp_integral (G := fun y : Pos => kC (0 - y)) n]
  have hzero : kC ((0 : Pos) - 0) = 0 := by simp [kC]
  rw [hzero, trkL_sharp_kC_point n, smul_zero, zero_add, smul_smul]
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hcoeff : trkL_sharp_weight n * (-(((n : ℝ) + 1) ^ 2)) = -((n : ℝ) + 1) := by
    unfold trkL_sharp_weight
    field_simp [hpos.ne']
  rw [hcoeff]

/-- The norm of the Coulomb integral is `n + 1`. -/
lemma trkL_sharp_coulomb_norm (n : ℕ) :
    ‖∫ y, kC (0 - y) ∂(trkL_sharp_measure n)‖ = (n : ℝ) + 1 := by
  rw [trkL_sharp_coulomb_integral n, norm_smul, trkL_sharp_e1_norm, mul_one,
    Real.norm_eq_abs]
  have hnn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  rw [abs_of_nonpos (by linarith)]
  ring

/-- **Sharpness of the uniform density hypothesis.** There is a sequence of probability
measures converging against every bounded continuous vector-valued test function to
`δ₀`, whose Coulomb potentials at the origin have norms tending to infinity.  Hence weak
convergence alone does not imply convergence of `∫ kC (x - y) dμ_n`. -/
theorem trkL_uniform_density_sharpness :
    ∃ (μs : ℕ → Measure Pos) (μ0 : Measure Pos),
      IsProbabilityMeasure μ0 ∧
      (∀ n : ℕ, IsProbabilityMeasure (μs n)) ∧
      (∀ G : Pos → Pos, Continuous G →
        (∃ B : ℝ, ∀ y : Pos, ‖G y‖ ≤ B) →
        Tendsto (fun n : ℕ => ∫ y, G y ∂μs n) atTop (𝓝 (∫ y, G y ∂μ0))) ∧
      ¬ Tendsto (fun n : ℕ => ∫ y, kC (0 - y) ∂μs n) atTop
          (𝓝 (∫ y, kC (0 - y) ∂μ0)) := by
  refine ⟨trkL_sharp_measure, Measure.dirac (0 : Pos), inferInstance,
    trkL_sharp_measure_isProbability, ?_, ?_⟩
  · intro G hG hGb
    have hweak := trkL_sharp_weak_tendsto G hG hGb
    simpa [integral_dirac] using hweak
  · have hzero : ∫ y, kC (0 - y) ∂(Measure.dirac (0 : Pos)) = 0 := by
      simp [integral_dirac, kC]
    rw [hzero]
    intro hconv
    have hnorm := hconv.norm
    have hbad : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop (𝓝 (0 : ℝ)) := by
      have h0 : ‖(0 : Pos)‖ = 0 := norm_zero
      rw [h0] at hnorm
      refine hnorm.congr' ?_
      filter_upwards with n
      exact trkL_sharp_coulomb_norm n
    obtain ⟨N, hN⟩ := (eventually_atTop.1 ((Metric.tendsto_nhds.mp hbad) 1 one_pos))
    have hN' := hN N le_rfl
    rw [Real.dist_eq, sub_zero] at hN'
    have hpos : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
    rw [abs_of_nonneg hpos] at hN'
    linarith

end VPFPChaos.Tracking
