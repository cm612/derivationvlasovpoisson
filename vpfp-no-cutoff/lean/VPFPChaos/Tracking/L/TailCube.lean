module

public import VPFPChaos.Tracking.L.SpatialDensity
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Block L: cube mass and tail bounds for the spatial law

This file proves that the spatial density bound of `SpatialDensity.lean` gives a
uniform large cube containing mass at least `1/2`, and the radial tail estimate
needed for the grid pair lower bound of the close-pair tag argument.
-/

@[expose] public section

namespace VPFPChaos.Tracking

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open VPFPChaos.Tracking.X2

/-- The closed cube `[-R,R]³` in position space. -/
noncomputable def trkL_cube (R : ℝ) : Set Pos := {x : Pos | ∀ i : Fin 3, |x i| ≤ R}

/-- The cube `[-R,R]³` is measurable. -/
theorem trkL_cube_measurable (R : ℝ) : MeasurableSet (trkL_cube R) := by
  have heq : trkL_cube R = ⋂ i : Fin 3, (fun x : Pos => x i) ⁻¹' Set.Icc (-R) R := by
    ext x
    simp [trkL_cube, abs_le]
  rw [heq]
  refine MeasurableSet.iInter fun i => ?_
  have hcont : Continuous fun x : Pos => x i := by fun_prop
  exact measurableSet_Icc.preimage hcont.measurable

/-- The spatial profile `(1 + |x|²)^{-m/2}` is nonnegative. -/
theorem trkL_poly_nonneg (m : ℝ) (x : Pos) : 0 ≤ (1 + ‖x‖ ^ 2) ^ (-(m / 2)) :=
  Real.rpow_nonneg (by positivity) _

/-- The Gaussian velocity integral is strictly positive for `κ > 0`. -/
theorem trkX2_velInt_pos {κ : ℝ} (hκ : 0 < κ) : 0 < trkX2_velInt κ := by
  unfold trkX2_velInt
  have h : ∫ v : Pos, Real.exp (-(κ * ‖v‖ ^ 2)) = (Real.pi / κ) ^ (3 / 2 : ℝ) := by
    convert GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Pos) hκ using 2
    · ring
    · simp [finrank_euclideanSpace_fin]
  rw [h]
  positivity

/-- Every point of `Pos` lies in `trkL_cube n` for all sufficiently large natural `n`. -/
lemma trkL_eventually_mem_cube (x : Pos) :
    ∀ᶠ n : ℕ in atTop, x ∈ trkL_cube (n : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (∑ i : Fin 3, |x i|)
  filter_upwards [eventually_ge_atTop N] with n hn
  intro i
  have hle : |x i| ≤ ∑ j : Fin 3, |x j| :=
    Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)
  have hNn : (∑ j : Fin 3, |x j|) < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
  exact le_of_lt (lt_of_le_of_lt hle hNn)

/-- The radial tail integral of the spatial profile over the complement of `trkL_cube n`
tends to zero. -/
theorem trkL_tail_cube_tendsto (m : ℝ) (hm : 3 < m) :
    Tendsto (fun n : ℕ =>
      ∫ x in (trkL_cube (n : ℝ))ᶜ, (1 + ‖x‖ ^ 2) ^ (-(m / 2)) ∂(volume : Measure Pos))
      atTop (𝓝 0) := by
  set w : Pos → ℝ := fun x => (1 + ‖x‖ ^ 2) ^ (-(m / 2)) with hw
  have hint : Integrable w (volume : Measure Pos) := trkX2_poly_integrable m hm
  let F : ℕ → Pos → ℝ := fun n => (trkL_cube (n : ℝ))ᶜ.indicator w
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume : Measure Pos) := by
    intro n
    exact hint.aestronglyMeasurable.indicator (trkL_cube_measurable (n : ℝ)).compl
  have hbound : ∀ n : ℕ, ∀ᵐ x : Pos ∂(volume : Measure Pos), ‖F n x‖ ≤ w x := by
    intro n
    refine Filter.Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ (trkL_cube (n : ℝ))ᶜ
    · simp only [F, Set.indicator_of_mem hx, Real.norm_eq_abs]
      exact le_of_eq (abs_of_nonneg (trkL_poly_nonneg m x))
    · have hw0 : 0 ≤ w x := trkL_poly_nonneg m x
      simp [F, hx, hw0]
  have hlim : ∀ᵐ x : Pos ∂(volume : Measure Pos),
      Tendsto (fun n : ℕ => F n x) atTop (𝓝 0) := by
    refine Filter.Eventually.of_forall fun x => ?_
    have hev := trkL_eventually_mem_cube x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hn
    simp [F, Set.indicator, hn]
  have hconv := tendsto_integral_of_dominated_convergence
    (F := F) (f := fun _ : Pos => (0 : ℝ)) w hmeas hint hbound hlim
  have hzero : (∫ _ : Pos, (0 : ℝ) ∂(volume : Measure Pos)) = 0 := by simp
  rw [hzero] at hconv
  refine hconv.congr' ?_
  filter_upwards with n
  exact integral_indicator (trkL_cube_measurable (n : ℝ)).compl

/-- The spatial density is bounded by `C₀ (∫ e^{-κ|v|²} dv) (1+|x|²)^{-m/2}`. -/
lemma trkL_density_bound_of_IsData {T C₀ m κ ν : ℝ} (hT : 0 < T)
    (hC₀ : 0 < C₀) (hκ : 0 < κ) {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hdata : IsData T C₀ m κ ν fIn W E γ) :
    ∀ x : Pos, trkL_spatialDensity fIn x ≤
      ENNReal.ofReal (trkL_spatialConst C₀ κ * (1 + ‖x‖ ^ 2) ^ (-(m / 2))) :=
  trkL_spatialDensity_le hC₀ hκ hdata.bound

/-- The mass of a cube complement is bounded by the tail integral of the profile. -/
theorem trkL_spatialMeasure_compl_cube_le {T C₀ m κ ν : ℝ} (hT : 0 < T)
    (hC₀ : 0 < C₀) (hm : 3 < m) (hκ : 0 < κ) {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hdata : IsData T C₀ m κ ν fIn W E γ) (R : ℝ) :
    trkL_spatialMeasure fIn (trkL_cube R)ᶜ
      ≤ ENNReal.ofReal (trkL_spatialConst C₀ κ *
          ∫ x in (trkL_cube R)ᶜ, (1 + ‖x‖ ^ 2) ^ (-(m / 2)) ∂(volume : Measure Pos)) := by
  rw [trkL_spatialMeasure_eq_withDensity hdata.measurable,
    withDensity_apply _ (trkL_cube_measurable R).compl]
  have hbound := trkL_spatialDensity_le hC₀ hκ hdata.bound
  have hC1 : 0 ≤ trkL_spatialConst C₀ κ := by
    unfold trkL_spatialConst
    have hv : 0 < trkX2_velInt κ := trkX2_velInt_pos hκ
    positivity
  calc ∫⁻ x in (trkL_cube R)ᶜ, trkL_spatialDensity fIn x ∂(volume : Measure Pos)
      ≤ ∫⁻ x in (trkL_cube R)ᶜ,
          ENNReal.ofReal (trkL_spatialConst C₀ κ * (1 + ‖x‖ ^ 2) ^ (-(m / 2)))
          ∂(volume : Measure Pos) := lintegral_mono_ae (Filter.Eventually.of_forall fun x => hbound x)
    _ = ENNReal.ofReal (trkL_spatialConst C₀ κ) *
          ∫⁻ x in (trkL_cube R)ᶜ, ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (-(m / 2)))
            ∂(volume : Measure Pos) := by
        have hfun : (fun x : Pos => ENNReal.ofReal
            (trkL_spatialConst C₀ κ * (1 + ‖x‖ ^ 2) ^ (-(m / 2))))
            = fun x : Pos => ENNReal.ofReal (trkL_spatialConst C₀ κ) *
                ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (-(m / 2))) := by
          funext x
          exact ENNReal.ofReal_mul hC1
        rw [hfun, lintegral_const_mul'']
        exact (ENNReal.measurable_ofReal.comp
          (by fun_prop : Measurable fun x : Pos =>
            (1 + ‖x‖ ^ 2) ^ (-(m / 2)))).aemeasurable
    _ = ENNReal.ofReal (trkL_spatialConst C₀ κ *
          ∫ x in (trkL_cube R)ᶜ, (1 + ‖x‖ ^ 2) ^ (-(m / 2)) ∂(volume : Measure Pos)) := by
        have hint := trkX2_poly_integrable m hm
        have hint_on : IntegrableOn (fun x : Pos => (1 + ‖x‖ ^ 2) ^ (-(m / 2)))
            (trkL_cube R)ᶜ (volume : Measure Pos) := hint.integrableOn
        have heq : ∫⁻ x in (trkL_cube R)ᶜ, ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (-(m / 2)))
              ∂(volume : Measure Pos)
            = ENNReal.ofReal (∫ x in (trkL_cube R)ᶜ,
                (1 + ‖x‖ ^ 2) ^ (-(m / 2)) ∂(volume : Measure Pos)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hint_on
            (Filter.Eventually.of_forall fun x => trkL_poly_nonneg m x)]
        rw [heq, ← ENNReal.ofReal_mul hC1]

/-- There is a cube radius `R ≥ 1`, depending only on `C₀, m, κ`, such that every initial
density satisfying the `IsData` bound gives mass at least `1/2` to `trkL_cube R`. -/
theorem trkL_exists_cube_mass {C₀ m κ : ℝ} (hC₀ : 0 < C₀) (hm : 3 < m) (hκ : 0 < κ) :
    ∃ R : ℝ, 1 ≤ R ∧
      ∀ {T C₀' m' κ' ν : ℝ} {fIn : Phase → ℝ}
        {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
        {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase},
        0 < T → C₀' = C₀ → m' = m → κ' = κ →
        IsData T C₀' m' κ' ν fIn W E γ →
        ENNReal.ofReal (1 / 2) ≤ trkL_spatialMeasure fIn (trkL_cube R) := by
  have hC1pos : 0 < trkL_spatialConst C₀ κ := by
    unfold trkL_spatialConst
    have hv : 0 < trkX2_velInt κ := trkX2_velInt_pos hκ
    positivity
  have hε : 0 < 1 / (2 * (trkL_spatialConst C₀ κ + 1)) := by positivity
  have hEv := (trkL_tail_cube_tendsto m hm).eventually (Iio_mem_nhds hε)
  have hEv2 : ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧ ∫ x in (trkL_cube (n : ℝ))ᶜ, (1 + ‖x‖ ^ 2) ^ (-(m / 2))
        ∂(volume : Measure Pos) < 1 / (2 * (trkL_spatialConst C₀ κ + 1)) :=
    (eventually_ge_atTop 1).and hEv
  rw [eventually_atTop] at hEv2
  obtain ⟨N, hN⟩ := hEv2
  have hN1 : 1 ≤ N := (hN N le_rfl).1
  have hNtail : ∫ x in (trkL_cube (N : ℝ))ᶜ, (1 + ‖x‖ ^ 2) ^ (-(m / 2))
      ∂(volume : Measure Pos) < 1 / (2 * (trkL_spatialConst C₀ κ + 1)) :=
    (hN N le_rfl).2
  refine ⟨(N : ℝ), by exact_mod_cast hN1, ?_⟩
  intro T C₀' m' κ' ν fIn W E γ hT hC₀eq hmeq hκeq hdata
  rw [hC₀eq, hmeq, hκeq] at hdata
  have hprob : IsProbabilityMeasure (trkL_spatialMeasure fIn) :=
    trkL_spatialMeasure_isProbability hdata
  letI : IsProbabilityMeasure (trkL_spatialMeasure fIn) := hprob
  set μ : Measure Pos := trkL_spatialMeasure fIn with hμ
  set S : Set Pos := trkL_cube (N : ℝ) with hS
  have hSmeas : MeasurableSet S := trkL_cube_measurable (N : ℝ)
  have hcompl := trkL_spatialMeasure_compl_cube_le hT hC₀ hm hκ hdata (N : ℝ)
  have htail_le : trkL_spatialConst C₀ κ *
      ∫ x in (trkL_cube (N : ℝ))ᶜ, (1 + ‖x‖ ^ 2) ^ (-(m / 2)) ∂(volume : Measure Pos)
      ≤ 1 / 2 := by
    have hmul := mul_lt_mul_of_pos_left hNtail hC1pos
    have hden : 0 < 2 * (trkL_spatialConst C₀ κ + 1) := by positivity
    have hle : trkL_spatialConst C₀ κ *
        (1 / (2 * (trkL_spatialConst C₀ κ + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ hden]
      nlinarith
    exact le_of_lt (lt_of_lt_of_le hmul hle)
  have hcompl_le : μ Sᶜ ≤ ENNReal.ofReal (1 / 2) := by
    refine hcompl.trans ?_
    exact ENNReal.ofReal_le_ofReal htail_le
  have hreal_compl : μ.real Sᶜ ≤ 1 / 2 := by
    rw [measureReal_def]
    calc (μ Sᶜ).toReal ≤ (ENNReal.ofReal (1 / 2)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hcompl_le
      _ = 1 / 2 := ENNReal.toReal_ofReal (by norm_num)
  have hadd : μ.real S + μ.real Sᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hSmeas, measureReal_def, measure_univ]
    simp
  have hrealS : 1 / 2 ≤ μ.real S := by linarith
  have hfin : μ S ≠ ⊤ := measure_ne_top μ S
  calc ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal (μ.real S) := ENNReal.ofReal_le_ofReal hrealS
    _ = μ S := by rw [measureReal_def, ENNReal.ofReal_toReal hfin]

end VPFPChaos.Tracking
