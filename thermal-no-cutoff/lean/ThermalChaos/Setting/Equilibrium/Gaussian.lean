module

public import ThermalChaos.Setting.EquilibriumDefs
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! Part E, block EA: Gaussian facts, probability of `mu`, and the normalisation of `thermalShape`
(plan `harness/blueprint/lean/EquilibriumProofs.lean`, section EA).  Hypotheses that come from other
blocks (`green` measurability and the potential bound `fe_potential_sup`) are explicit in the `_of`
versions. -/

@[expose] public section
namespace ThermalChaos.EquilibriumProofs

open ThermalChaos MeasureTheory Set
open scoped ENNReal

/-- EA1. `mu g ρ univ = 1` for a probability density. -/
theorem ea_mu_univ (g : Geometry) (C : ℝ) (ρ : Position g → ℝ) (hρ : probabilityDensity g C ρ) :
    mu g ρ univ = 1 := by
  obtain ⟨_, hnn, hint, hint1⟩ := hρ
  have hnn' : 0 ≤ᵐ[positionMeasure g] ρ := hnn.mono fun x hx => hx.1
  rw [mu, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint hnn', hint1]
  simp

/-- EA3. Gaussian integrability and integral on `Pos` (three-dimensional Euclidean space). -/
theorem ea_gaussian (c : ℝ) (hc : 0 < c) :
    Integrable (fun x : Pos => Real.exp (-c * ‖x‖ ^ 2)) ∧
      ∫ x : Pos, Real.exp (-c * ‖x‖ ^ 2) = (Real.pi / c) ^ (3 / 2 : ℝ) := by
  have hi := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Pos) (b := (c : ℂ))
    (by simpa using hc) 0 0
  refine ⟨?_, ?_⟩
  · refine Integrable.congr hi.norm (Filter.Eventually.of_forall fun v => ?_)
    simp [Complex.norm_exp]
    left
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  · have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Pos) hc
    rw [h, finrank_euclideanSpace_fin]
    norm_num

/-- EA3'. `maxwell β` is integrable with total mass `1` for `β > 0`. -/
theorem ea_maxwell (β : ℝ) (hβ : 0 < β) : Integrable (maxwell β) volume ∧ ∫ v, maxwell β v = 1 := by
  have hG := ea_gaussian (β / 2) (by positivity)
  have hfun : maxwell β = fun v : Pos => (β / (2 * Real.pi)) ^ (3 / 2 : ℝ)
      * Real.exp (-(β / 2) * ‖v‖ ^ 2) := by
    funext v
    unfold maxwell
    congr 2
    ring
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact hG.1.const_mul _
  · rw [hfun, integral_const_mul, hG.2, ← Real.mul_rpow (by positivity) (by positivity)]
    have h1 : β / (2 * Real.pi) * (Real.pi / (β / 2)) = 1 := by
      field_simp
    rw [h1, Real.one_rpow]

/-- EA1'. `mu` is a probability measure (frozen `mu_probability`). -/
theorem mu_probability_proof (g : Geometry) (C : ℝ) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g C ρ) : IsProbabilityMeasure (mu g ρ) :=
  ⟨ea_mu_univ g C ρ hρ⟩

/-- The cell is measurable. -/
theorem cell_measurableSet : MeasurableSet cell := by
  have h : cell = ⋂ i : Fin 3, ({x : Pos | 0 ≤ x i} ∩ {x : Pos | x i < 1}) := by
    ext x
    simp [cell, forall_and]
  rw [h]
  refine MeasurableSet.iInter fun i => MeasurableSet.inter ?_ ?_
  · exact measurableSet_le measurable_const (by fun_prop)
  · exact measurableSet_lt (by fun_prop) measurable_const

theorem positionDomain_measurableSet (g : Geometry) : MeasurableSet (positionDomain g) := by
  cases g with
  | torus => exact cell_measurableSet
  | trap ω => exact MeasurableSet.univ

/-- Mass of the position measure: `positionMeasure g univ = volume (positionDomain g)`. -/
theorem positionMeasure_univ (g : Geometry) :
    positionMeasure g univ = volume (positionDomain g) := by
  rw [positionMeasure, Measure.comap_apply _ Subtype.val_injective
    (fun s hs => ((MeasurableEmbedding.subtypeVal (positionDomain_measurableSet g)).measurableSet_image).2 hs)
    _ MeasurableSet.univ,
    Set.image_univ, Subtype.range_coe]

/-- The cell has positive volume (it contains a ball around its centre). -/
theorem cell_volume_pos : 0 < volume cell := by
  let c : Pos := WithLp.toLp 2 (fun _ : Fin 3 => (1 / 2 : ℝ))
  have hball : Metric.ball c (1 / 2) ⊆ cell := by
    intro x hx i
    have h1 : ‖(x - c) i‖ ≤ ‖x - c‖ := PiLp.norm_apply_le (x - c) i
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have h2 : |x i - 1 / 2| < 1 / 2 := by
      have : (x - c) i = x i - 1 / 2 := by simp [c]
      rw [this, Real.norm_eq_abs] at h1
      linarith [h1, abs_nonneg (x i - 1 / 2)]
    rw [abs_lt] at h2
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  exact lt_of_lt_of_le (Metric.measure_ball_pos volume c (by norm_num)) (measure_mono hball)

/-- The cell has finite volume (it lies in a ball). -/
theorem cell_volume_lt_top : volume cell < ⊤ := by
  have hsub : cell ⊆ Metric.closedBall (0 : Pos) 2 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    have hi : ∀ i : Fin 3, ‖x i‖ ^ 2 ≤ 1 := by
      intro i
      have h := hx i
      have h1 : |x i| ≤ 1 := abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [Real.norm_eq_abs]
      nlinarith [abs_nonneg (x i)]
    simp only [Fin.sum_univ_three]
    nlinarith [hi 0, hi 1, hi 2]
  exact lt_of_le_of_lt (measure_mono hsub) measure_closedBall_lt_top


/-- EA2 (with `green` measurability as a hypothesis, `green` being part of `green_bounds`).
The potential is measurable on `Pos`. -/
theorem ea_potential_measurable_of (g : Geometry) (C : ℝ) (hgm : Measurable (green g))
    (ρ : Position g → ℝ) (hρ : probabilityDensity g C ρ) :
    Measurable (potential g ρ) := by
  have : IsFiniteMeasure (mu g ρ) := ⟨by rw [ea_mu_univ g C ρ hρ]; exact ENNReal.one_lt_top⟩
  have hm : StronglyMeasurable (fun q : Pos × Position g => green g (q.1 - q.2.val)) :=
    (hgm.comp (measurable_fst.sub (measurable_subtypeVal.comp measurable_snd))).stronglyMeasurable
  exact (hm.integral_prod_right' (ν := mu g ρ)).measurable

/-- EA4 (with the potential bound `fe_potential_sup` as a hypothesis). Two-sided bounds on the shape. -/
theorem ea_shape_bounds_of (g : Geometry) (s : Sign) (β C : ℝ) (hβ : 0 < β)
    (hFE : ∃ U₀ : ℝ, 0 < U₀ ∧ ∀ ρ : Position g → ℝ, probabilityDensity g C ρ → ∀ x : Pos,
      |potential g ρ x| ≤ U₀) :
    ∃ U₀ : ℝ, 0 < U₀ ∧ ∀ ρ : Position g → ℝ, probabilityDensity g C ρ → ∀ x : Pos,
      Real.exp (-β * U₀ - β * W g x) ≤ thermalShape g s β ρ x ∧
        thermalShape g s β ρ x ≤ Real.exp (β * U₀ - β * W g x) := by
  obtain ⟨U₀, hU0, hU⟩ := hFE
  refine ⟨U₀, hU0, fun ρ hρ x => ?_⟩
  have hsP : |s.val * potential g ρ x| ≤ U₀ := by
    have hs : |s.val| = 1 := by cases s <;> simp [Sign.val]
    rw [abs_mul, hs, one_mul]
    exact hU ρ hρ x
  rw [abs_le] at hsP
  unfold thermalShape
  constructor
  · apply Real.exp_le_exp.2
    nlinarith [mul_nonneg hβ.le (show (0 : ℝ) ≤ s.val * potential g ρ x + U₀ by linarith [hsP.1])]
  · apply Real.exp_le_exp.2
    nlinarith [mul_nonneg hβ.le (show (0 : ℝ) ≤ U₀ - s.val * potential g ρ x by linarith [hsP.2])]

/-- Integrability transfer: functions on `Pos` integrable on the position domain. -/
theorem integrable_position_iff (g : Geometry) (f : Pos → ℝ) :
    Integrable (fun x : Position g => f x.val) (positionMeasure g) ↔
      IntegrableOn f (positionDomain g) volume :=
  (integrableOn_iff_comap_subtypeVal (positionDomain_measurableSet g)).symm

/-- Dominator on the torus: a constant on the cell. -/
theorem dominator_torus (U₁ β : ℝ) :
    IntegrableOn (fun x : Pos => Real.exp (β * U₁ - β * W .torus x)) (positionDomain .torus) volume := by
  have hc : (fun x : Pos => Real.exp (β * U₁ - β * W .torus x)) = fun _ => Real.exp (β * U₁) := by
    funext x
    rw [W, mul_zero, sub_zero]
  rw [hc]
  exact integrableOn_const cell_volume_lt_top.ne

/-- Dominator on the trap: a Gaussian on all of `Pos`. -/
theorem dominator_trap (U₁ β ω : ℝ) (hω : 0 < ω) (hβ : 0 < β) :
    IntegrableOn (fun x : Pos => Real.exp (β * U₁ - β * W (.trap ω) x)) (positionDomain (.trap ω)) volume := by
  have hc : (fun x : Pos => Real.exp (β * U₁ - β * W (.trap ω) x))
      = fun x => Real.exp (β * U₁) * Real.exp (-(β * ω ^ 2 / 2) * ‖x‖ ^ 2) := by
    funext x
    rw [← Real.exp_add, W]
    congr 1
    ring
  rw [hc, positionDomain, integrableOn_univ]
  exact (ea_gaussian (β * ω ^ 2 / 2) (by positivity)).1.const_mul _

/-- The position measure of the whole space is positive. -/
theorem positionMeasure_univ_pos (g : Geometry) : 0 < positionMeasure g univ := by
  rw [positionMeasure_univ]
  cases g with
  | torus => exact cell_volume_pos
  | trap ω => simp [positionDomain]

/-- Positive integrand with integrable square gives positive integral. -/
theorem integral_pos_of_pos_fun (g : Geometry) (f : Position g → ℝ) (hf : ∀ x, 0 < f x)
    (hint : Integrable f (positionMeasure g)) : 0 < ∫ x, f x ∂positionMeasure g := by
  rw [integral_pos_iff_support_of_nonneg (fun x => (hf x).le) hint]
  have hsupp : Function.support f = univ := Set.eq_univ_of_forall fun x => Function.mem_support.2 (hf x).ne'
  rw [hsupp]
  exact positionMeasure_univ_pos g

/-- EA-thermal. Integrability and positivity of the thermal normalizer (frozen `thermalNorm_facts`,
with the `green` measurability and the potential bound `fe_potential_sup` as hypotheses). -/
theorem thermalNorm_facts_of (g : Geometry) (hg : ValidGeometry g) (s : Sign)
    (β C : ℝ) (hβ : 0 < β) (hC : 0 < C) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g C ρ)
    (hFE : ∃ U₀ : ℝ, 0 < U₀ ∧ ∀ ρ' : Position g → ℝ, probabilityDensity g C ρ' → ∀ x : Pos,
      |potential g ρ' x| ≤ U₀)
    (hgm : Measurable (green g)) :
    Integrable (fun x : Position g => thermalShape g s β ρ x.val) (positionMeasure g) ∧
      0 < thermalNorm g s β ρ := by
  obtain ⟨U₁, hU1, hb⟩ := ea_shape_bounds_of g s β C hβ hFE
  have hpot : Measurable (potential g ρ) := ea_potential_measurable_of g C hgm ρ hρ
  have hWm : Measurable (W g) := by
    cases g with
    | torus => exact measurable_const
    | trap ω => unfold W; fun_prop
  have hmeas : Measurable (fun x : Pos => thermalShape g s β ρ x) := by
    unfold thermalShape
    exact (measurable_const.mul (hWm.sub (measurable_const.mul hpot))).exp
  -- integrable dominator on the position domain
  have hD : IntegrableOn (fun x : Pos => Real.exp (β * U₁ - β * W g x)) (positionDomain g) volume := by
    cases g with
    | torus => exact dominator_torus U₁ β
    | trap ω => exact dominator_trap U₁ β ω (by simpa [ValidGeometry] using hg) hβ
  have hint : Integrable (fun x : Position g => thermalShape g s β ρ x.val) (positionMeasure g) := by
    refine Integrable.mono' ((integrable_position_iff g _).2 hD)
      (hmeas.comp measurable_subtypeVal).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun x => ?_
    have hx : 0 ≤ thermalShape g s β ρ x.val := by
      unfold thermalShape; exact (Real.exp_pos _).le
    rw [Real.norm_of_nonneg hx]
    exact (hb ρ hρ x.val).2
  refine ⟨hint, ?_⟩
  unfold thermalNorm
  exact integral_pos_of_pos_fun g _ (fun x => by unfold thermalShape; exact Real.exp_pos _) hint

end ThermalChaos.EquilibriumProofs
