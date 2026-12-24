module

public import ThermalChaos.Setting.Equilibrium.Norm
public import CoulombCutoff.Infra.Potential.LocalIntegrability

/-! Part E, block EF: the trap equilibrium example (`trap_equilibrium_example`).
EF1 (`ef_trap_potential_sup`): for the trap, `green = invRadius`, and for densities bounded by `C₀`
with mass `1` the potential is bounded by `2π C₀ + 1`, uniformly in `ω`. -/

@[expose] public section
namespace ThermalChaos.EquilibriumProofs

open ThermalChaos MeasureTheory Set
open scoped ENNReal

/-- The unit-ball kernel `‖z‖^{-1}` restricted to the unit ball. -/
noncomputable def efH (z : Pos) : ℝ :=
  indicator (Metric.ball (0 : Pos) 1) (fun z : Pos => ‖z‖ ^ (-(1 : ℝ))) z

theorem efH_integrable : Integrable efH :=
  (integrable_indicator_iff measurableSet_ball).2
    (CoulombCutoff.integrableOn_rpow_norm_ball (s := 1) (by norm_num) one_pos)

theorem efH_integral : ∫ z, efH z = 2 * Real.pi := by
  unfold efH
  rw [integral_indicator measurableSet_ball]
  have h := CoulombCutoff.integral_rpow_norm_ball (s := 1) (r := 1) (by norm_num) one_pos
  rw [h]
  norm_num
  ring

theorem trap_green (ω : ℝ) : green (.trap ω) = invRadius := rfl

theorem trap_integral_eq (ω : ℝ) (F : Pos → ℝ) :
    ∫ y : Position (.trap ω), F y.val ∂positionMeasure (.trap ω) = ∫ z, F z := by
  show ∫ y : (univ : Set Pos), F y ∂((volume : Measure Pos).comap Subtype.val) = _
  rw [integral_subtype_comap MeasurableSet.univ, Measure.restrict_univ]

theorem trap_integrable_iff (ω : ℝ) (F : Pos → ℝ) :
    Integrable (fun y : Position (.trap ω) => F y.val) (positionMeasure (.trap ω)) ↔ Integrable F := by
  rw [integrable_position_iff, show positionDomain (.trap ω) = univ from rfl, integrableOn_univ]

/-- EF1. Uniform potential bound for the trap. -/
theorem ef_trap_potential_sup (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ (ω : ℝ) (ρ : Position (.trap ω) → ℝ), probabilityDensity (.trap ω) C₀ ρ → ∀ x : Pos,
      |potential (.trap ω) ρ x| ≤ B₀ := by
  refine ⟨2 * Real.pi * C₀ + 1, by positivity, fun ω ρ hρ x => ?_⟩
  obtain ⟨hmeas, hnn, hint, hmass⟩ := hρ
  have hnn' : ∀ᵐ y ∂positionMeasure (.trap ω), 0 ≤ ρ y := hnn.mono fun y hy => hy.1
  have hle' : ∀ᵐ y ∂positionMeasure (.trap ω), ρ y ≤ C₀ := hnn.mono fun y hy => hy.2
  -- Step 1: the potential as an integral against `ρ`
  have hU : potential (.trap ω) ρ x
      = ∫ y, ρ y * ‖x - y.val‖ ^ (-(1 : ℝ)) ∂positionMeasure (.trap ω) := by
    unfold potential mu
    rw [integral_withDensity_eq_integral_toReal_smul₀ (f := fun y => ENNReal.ofReal (ρ y))
      (ENNReal.measurable_ofReal.comp hmeas).aemeasurable
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [hnn'] with y hy
    rw [smul_eq_mul, ENNReal.toReal_ofReal hy, trap_green, invRadius, Real.rpow_neg_one, mul_comm]
  -- Step 2: nonnegativity
  have hpos : 0 ≤ᵐ[positionMeasure (.trap ω)] fun y => ρ y * ‖x - y.val‖ ^ (-(1 : ℝ)) := by
    filter_upwards [hnn'] with y hy
    exact mul_nonneg hy (Real.rpow_nonneg (norm_nonneg _) _)
  -- Step 3: domination by an integrable function
  have hgi : Integrable (fun y : Position (.trap ω) => C₀ * efH (x - y.val) + ρ y)
      (positionMeasure (.trap ω)) := by
    refine Integrable.add ?_ hint
    refine Integrable.const_mul ?_ _
    exact (trap_integrable_iff ω (fun z => efH (x - z))).2 (efH_integrable.comp_sub_left x)
  have hbound : (fun y : Position (.trap ω) => ρ y * ‖x - y.val‖ ^ (-(1 : ℝ)))
      ≤ᵐ[positionMeasure (.trap ω)] (fun y : Position (.trap ω) => C₀ * efH (x - y.val) + ρ y) := by
    filter_upwards [hnn] with y hy
    obtain ⟨h0, h1⟩ := hy
    have hκ : 0 ≤ ‖x - y.val‖ ^ (-(1 : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
    by_cases h : ‖x - y.val‖ < 1
    · have hH : efH (x - y.val) = ‖x - y.val‖ ^ (-(1 : ℝ)) := by
        unfold efH
        rw [indicator_of_mem (mem_ball_zero_iff.2 h)]
      rw [hH]
      nlinarith [mul_le_mul_of_nonneg_right h1 hκ]
    · have hH : efH (x - y.val) = 0 := by
        unfold efH
        rw [indicator_of_notMem (fun hm => h (mem_ball_zero_iff.1 hm))]
      have hκ1 : ‖x - y.val‖ ^ (-(1 : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg_one]
        exact inv_le_one_of_one_le₀ (not_lt.1 h)
      rw [hH]
      nlinarith [mul_le_mul_of_nonneg_left hκ1 h0]
  have hmono := integral_mono_of_nonneg hpos hgi hbound
  have hsplit : ∫ y : Position (.trap ω), (C₀ * efH (x - y.val) + ρ y) ∂positionMeasure (.trap ω)
      = 2 * Real.pi * C₀ + 1 := by
    have hH : Integrable (fun y : Position (.trap ω) => C₀ * efH (x - y.val)) (positionMeasure (.trap ω)) :=
      hgi.sub hint |> fun _ => (trap_integrable_iff ω (fun z => efH (x - z))).2
        (efH_integrable.comp_sub_left x) |>.const_mul C₀
    rw [integral_add hH hint, integral_const_mul, trap_integral_eq ω (fun z => efH (x - z)),
      integral_sub_left_eq_self efH volume x, efH_integral, hmass]
    ring
  have hnonneg : 0 ≤ ∫ y, ρ y * ‖x - y.val‖ ^ (-(1 : ℝ)) ∂positionMeasure (.trap ω) :=
    integral_nonneg_of_ae hpos
  rw [hU, abs_of_nonneg hnonneg]
  linarith

/-- `maxwell 1 ≤ 1`. -/
theorem maxwell_one_le_one (v : Pos) : maxwell 1 v ≤ 1 := by
  unfold maxwell
  have h1 : (1 / (2 * Real.pi)) ^ (3 / 2 : ℝ) ≤ 1 :=
    Real.rpow_le_one (by positivity) (by
      rw [div_le_one (by positivity)]
      linarith [Real.pi_gt_three]) (by norm_num)
  have h2 : Real.exp (-1 * ‖v‖ ^ 2 / 2) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖v‖])
  have h3 : 0 ≤ Real.exp (-1 * ‖v‖ ^ 2 / 2) := (Real.exp_pos _).le
  calc (1 / (2 * Real.pi)) ^ (3 / 2 : ℝ) * Real.exp (-1 * ‖v‖ ^ 2 / 2)
      ≤ 1 * 1 := mul_le_mul h1 h2 h3 (by norm_num)
    _ = 1 := by norm_num

/-- EF2. Members of `K` are probability densities with bound `2`. -/
theorem ef_set_facts (ω : ℝ) (hω : 0 < ω) (ρ : Position (.trap ω) → ℝ) (hc : Continuous ρ) (h0 : ∀ x, 0 ≤ ρ x)
    (hb : ∀ x, ρ x ≤ 2 * maxwell 1 x.val) (h1 : ∫ x, ρ x ∂positionMeasure (.trap ω) = 1) :
    probabilityDensity (.trap ω) 2 ρ := by
  refine ⟨hc.measurable, Filter.Eventually.of_forall fun x => ⟨h0 x, ?_⟩, ?_, h1⟩
  · linarith [hb x, maxwell_one_le_one x.val]
  · refine Integrable.mono' ((trap_integrable_iff ω (fun v => 2 * maxwell 1 v)).2
      ((ea_maxwell 1 one_pos).1.const_mul 2)) hc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (h0 x)]
    exact hb x

theorem maxwell_nonneg (v : Pos) : 0 ≤ maxwell 1 v := by
  unfold maxwell; positivity

/-- Shape decomposition on the trap: `shape = (maxwell 1 / κ) · exp(β s U)` when `β ω² = 1`. -/
theorem ef_shape_eq (ω β : ℝ) (hβω : β * ω ^ 2 = 1) (s : Sign) (ρ : Position (.trap ω) → ℝ) (z : Pos) :
    thermalShape (.trap ω) s β ρ z
      = (maxwell 1 z / (1 / (2 * Real.pi)) ^ (3 / 2 : ℝ)) * Real.exp (β * (s.val * potential (.trap ω) ρ z)) := by
  have hk : (1 / (2 * Real.pi)) ^ (3 / 2 : ℝ) ≠ 0 := by positivity
  have hm : maxwell 1 z = (1 / (2 * Real.pi)) ^ (3 / 2 : ℝ) * Real.exp (-(‖z‖ ^ 2 / 2)) := by
    unfold maxwell
    rw [show -(1 : ℝ) * ‖z‖ ^ 2 / 2 = -(‖z‖ ^ 2 / 2) by ring]
  have hs : thermalShape (.trap ω) s β ρ z
      = Real.exp (-(‖z‖ ^ 2 / 2)) * Real.exp (β * (s.val * potential (.trap ω) ρ z)) := by
    unfold thermalShape
    rw [← Real.exp_add]
    congr 1
    have h2 : β * (ω ^ 2 * ‖z‖ ^ 2 / 2) = ‖z‖ ^ 2 / 2 := by
      rw [show β * (ω ^ 2 * ‖z‖ ^ 2 / 2) = (β * ω ^ 2) * ‖z‖ ^ 2 / 2 by ring, hβω, one_mul]
    simp only [W]
    linear_combination (-1 : ℝ) * h2
  rw [hs, hm]
  field_simp

/-- EF3 with the continuity of the trap potential (EB block, `eb_potential_continuous`) as a hypothesis. -/
theorem ef_map_maps_of (s : Sign)
    (hpc : ∀ (ω : ℝ) (ρ : Position (.trap ω) → ℝ), probabilityDensity (.trap ω) 2 ρ →
      Continuous (potential (.trap ω) ρ)) :
    ∃ β₁ : ℝ, 0 < β₁ ∧ ∀ β : ℝ, 0 < β → β ≤ β₁ → ∀ ω : ℝ, 0 < ω → β * ω ^ 2 = 1 →
    ∀ ρ : Position (.trap ω) → ℝ, Continuous ρ → (∀ x, 0 ≤ ρ x) → (∀ x, ρ x ≤ 2 * maxwell 1 x.val) →
      (∫ x, ρ x ∂positionMeasure (.trap ω) = 1) →
      Continuous (fun x : Position (.trap ω) => canonicalRho (.trap ω) s β ρ x.val) ∧
      (∀ x : Position (.trap ω), 0 ≤ canonicalRho (.trap ω) s β ρ x.val ∧
        canonicalRho (.trap ω) s β ρ x.val ≤ 2 * maxwell 1 x.val) ∧
      ∫ x, canonicalRho (.trap ω) s β ρ x.val ∂positionMeasure (.trap ω) = 1 := by
  obtain ⟨B₀, hB₀, hBd⟩ := ef_trap_potential_sup 2 two_pos
  refine ⟨Real.log 2 / (2 * B₀), div_pos (Real.log_pos one_lt_two) (by linarith), fun β hβ hβ₁ ω hω hβω ρ hc h0 hb h1 => ?_⟩
  have hρ2 : probabilityDensity (.trap ω) 2 ρ := ef_set_facts ω hω ρ hc h0 hb h1
  have hUb : ∀ z, |potential (.trap ω) ρ z| ≤ B₀ := hBd ω ρ hρ2
  have hUc : Continuous (potential (.trap ω) ρ) := hpc ω ρ hρ2
  have hg : ValidGeometry (.trap ω) := hω
  -- the weight `a` and its two-sided bounds
  have ha_bd : ∀ z, |β * (s.val * potential (.trap ω) ρ z)| ≤ β * B₀ := by
    intro z
    have hs1 : |s.val| = 1 := by cases s <;> simp [Sign.val]
    rw [abs_mul, abs_mul, hs1, one_mul, abs_of_pos hβ]
    exact mul_le_mul_of_nonneg_left (hUb z) hβ.le
  have ha_hi : ∀ z, Real.exp (β * (s.val * potential (.trap ω) ρ z)) ≤ Real.exp (β * B₀) :=
    fun z => Real.exp_le_exp.2 (abs_le.1 (ha_bd z)).2
  have ha_lo : ∀ z, Real.exp (-(β * B₀)) ≤ Real.exp (β * (s.val * potential (.trap ω) ρ z)) :=
    fun z => Real.exp_le_exp.2 (abs_le.1 (ha_bd z)).1
  have hac : Continuous (fun z : Pos => Real.exp (β * (s.val * potential (.trap ω) ρ z))) :=
    (continuous_const.mul (continuous_const.mul hUc)).rexp
  have hmc : Continuous (maxwell 1) := by unfold maxwell; fun_prop
  have hm_int := (ea_maxwell 1 one_pos).1
  have hm_one := (ea_maxwell 1 one_pos).2
  have hZi : Integrable (fun z : Pos => maxwell 1 z * Real.exp (β * (s.val * potential (.trap ω) ρ z))) := by
    refine Integrable.mono' (hm_int.mul_const (Real.exp (β * B₀))) (hmc.mul hac).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (maxwell_nonneg z) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left (ha_hi z) (maxwell_nonneg z)
  have hZlo : Real.exp (-(β * B₀)) ≤ ∫ z : Pos, maxwell 1 z * Real.exp (β * (s.val * potential (.trap ω) ρ z)) := by
    calc Real.exp (-(β * B₀)) = ∫ z : Pos, Real.exp (-(β * B₀)) * maxwell 1 z := by
          rw [integral_const_mul, hm_one, mul_one]
      _ ≤ ∫ z : Pos, maxwell 1 z * Real.exp (β * (s.val * potential (.trap ω) ρ z)) :=
          integral_mono (hm_int.const_mul _) hZi (fun z => by
            nlinarith [ha_lo z, maxwell_nonneg z])
  set Z := ∫ z : Pos, maxwell 1 z * Real.exp (β * (s.val * potential (.trap ω) ρ z)) with hZdef
  have hZpos : 0 < Z := lt_of_lt_of_le (Real.exp_pos _) hZlo
  have hk : (0 : ℝ) < (1 / (2 * Real.pi)) ^ (3 / 2 : ℝ) := by positivity
  have hT : ∫ x : Position (.trap ω), thermalShape (.trap ω) s β ρ x.val ∂positionMeasure (.trap ω)
      = ∫ z : Pos, thermalShape (.trap ω) s β ρ z :=
    trap_integral_eq ω (fun z => thermalShape (.trap ω) s β ρ z)
  have hNeq : thermalNorm (.trap ω) s β ρ = Z / (1 / (2 * Real.pi)) ^ (3 / 2 : ℝ) := by
    unfold thermalNorm
    rw [hT, hZdef, ← integral_div]
    congr 1
    funext z
    rw [ef_shape_eq ω β hβω s ρ z]
    ring
  have hNpos : 0 < thermalNorm (.trap ω) s β ρ := by
    rw [hNeq]; exact div_pos hZpos hk
  have hNne : thermalNorm (.trap ω) s β ρ ≠ 0 := hNpos.ne'
  have hcan : ∀ z : Pos, canonicalRho (.trap ω) s β ρ z
      = maxwell 1 z * Real.exp (β * (s.val * potential (.trap ω) ρ z)) / Z := by
    intro z
    unfold canonicalRho
    rw [ef_shape_eq ω β hβω s ρ z, hNeq]
    field_simp
  -- the upper bound on the weight: `e^{βB₀} ≤ 2 e^{-βB₀}`
  have h2 : 2 * (β * B₀) ≤ Real.log 2 := by
    have := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * B₀)).1 hβ₁
    linarith
  have hexp2 : Real.exp (2 * (β * B₀)) ≤ 2 := by
    calc Real.exp (2 * (β * B₀)) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 h2
      _ = 2 := Real.exp_log two_pos
  have hprod : Real.exp (β * B₀) * Real.exp (β * B₀) = Real.exp (2 * (β * B₀)) := by
    rw [← Real.exp_add]; ring_nf
  have hinv : Real.exp (β * B₀) * Real.exp (-(β * B₀)) = 1 := by
    rw [← Real.exp_add]; simp
  have hβB : Real.exp (β * B₀) ≤ 2 * Real.exp (-(β * B₀)) := by
    have hee : Real.exp (β * B₀) * Real.exp (β * B₀) ≤ Real.exp (β * B₀) * (2 * Real.exp (-(β * B₀))) := by
      nlinarith [hprod, hexp2, hinv]
    exact le_of_mul_le_mul_left hee (Real.exp_pos _)
  have hcanpos : ∀ z : Pos, 0 ≤ canonicalRho (.trap ω) s β ρ z := by
    intro z
    rw [hcan z]
    exact div_nonneg (mul_nonneg (maxwell_nonneg z) (Real.exp_pos _).le) hZpos.le
  have hcanle : ∀ z : Pos, canonicalRho (.trap ω) s β ρ z ≤ 2 * maxwell 1 z := by
    intro z
    rw [hcan z, div_le_iff₀ hZpos]
    have ha2 : Real.exp (β * (s.val * potential (.trap ω) ρ z)) ≤ 2 * Z :=
      le_trans (ha_hi z) (le_trans hβB (by linarith [hZlo]))
    nlinarith [mul_le_mul_of_nonneg_left ha2 (maxwell_nonneg z)]
  have hsh : Continuous (fun z : Pos => thermalShape (.trap ω) s β ρ z) := by
    have hfun : (fun z : Pos => thermalShape (.trap ω) s β ρ z)
        = fun z : Pos => Real.exp (-β * (ω ^ 2 * ‖z‖ ^ 2 / 2 - s.val * potential (.trap ω) ρ z)) := by
      funext z
      rfl
    rw [hfun]
    fun_prop
  have hcanc : Continuous (fun z : Pos => canonicalRho (.trap ω) s β ρ z) :=
    (hsh.div_const _)
  refine ⟨hcanc.comp continuous_subtypeVal, fun x => ⟨hcanpos x.val, hcanle x.val⟩, ?_⟩
  unfold canonicalRho
  rw [integral_div]
  exact div_self hNne


/-! ### EF4 helpers -/

theorem maxwell_pos (v : Pos) : 0 < maxwell 1 v := by
  unfold maxwell; positivity

theorem maxwell_continuous : Continuous (maxwell 1) := by
  unfold maxwell; fun_prop

theorem efl_exp_diff (a b : ℝ) (hab : a ≤ b) :
    0 ≤ Real.exp b - Real.exp a ∧ Real.exp b - Real.exp a ≤ Real.exp b * (b - a) := by
  have h1 : Real.exp a ≤ Real.exp b := Real.exp_le_exp.2 hab
  have h2 : (a - b) + 1 ≤ Real.exp (a - b) := Real.add_one_le_exp (a - b)
  have h3 : Real.exp a = Real.exp b * Real.exp (a - b) := by
    rw [← Real.exp_add]; congr 1; ring
  have h4 : Real.exp b * ((a - b) + 1) ≤ Real.exp a := by
    rw [h3]; exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos b).le
  constructor
  · linarith
  · nlinarith [h4]

theorem efl_abs_exp_le (a b M : ℝ) (ha : a ≤ M) (hb : b ≤ M) :
    |Real.exp b - Real.exp a| ≤ Real.exp M * |b - a| := by
  rcases le_total a b with h | h
  · obtain ⟨h0, h1⟩ := efl_exp_diff a b h
    rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.2 h)]
    have h2 : Real.exp b * (b - a) ≤ Real.exp M * (b - a) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hb) (sub_nonneg.2 h)
    linarith
  · obtain ⟨h0, h1⟩ := efl_exp_diff b a h
    rw [abs_sub_comm (Real.exp b) (Real.exp a), abs_of_nonneg h0, abs_sub_comm b a,
      abs_of_nonneg (sub_nonneg.2 h)]
    have h2 : Real.exp a * (a - b) ≤ Real.exp M * (a - b) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ha) (sub_nonneg.2 h)
    linarith

theorem efl_arg_abs (s : Sign) (β B u : ℝ) (hβ : 0 < β) (hu : |u| ≤ B) :
    |β * (s.val * u)| ≤ β * B := by
  have hs1 : |s.val| = 1 := by cases s <;> simp [Sign.val]
  rw [abs_mul, abs_mul, hs1, one_mul, abs_of_pos hβ]
  exact mul_le_mul_of_nonneg_left hu hβ.le

theorem efl_exp_weight (s : Sign) (β B u : ℝ) (hβ : 0 < β) (hu : |u| ≤ B) :
    Real.exp (-(β * B)) ≤ Real.exp (β * (s.val * u)) ∧ Real.exp (β * (s.val * u)) ≤ Real.exp (β * B) := by
  obtain ⟨h1, h2⟩ := abs_le.1 (efl_arg_abs s β B u hβ hu)
  exact ⟨Real.exp_le_exp.2 h1, Real.exp_le_exp.2 h2⟩

theorem efl_exp_weight_diff (s : Sign) (β B u v : ℝ) (hβ : 0 < β) (hu : |u| ≤ B) (hv : |v| ≤ B) :
    |Real.exp (β * (s.val * u)) - Real.exp (β * (s.val * v))| ≤ Real.exp (β * B) * (β * |u - v|) := by
  have hs1 : |s.val| = 1 := by cases s <;> simp [Sign.val]
  have hd : |β * (s.val * u) - β * (s.val * v)| = β * |u - v| := by
    rw [show β * (s.val * u) - β * (s.val * v) = β * (s.val * (u - v)) by ring, abs_mul, abs_mul, hs1,
      one_mul, abs_of_pos hβ]
  rw [← hd]
  exact efl_abs_exp_le _ _ _ (abs_le.1 (efl_arg_abs s β B v hβ hv)).2 (abs_le.1 (efl_arg_abs s β B u hβ hu)).2

theorem efl_kernel_le (z y : Pos) (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    w * ‖z - y‖ ^ (-(1 : ℝ)) ≤ efH (z - y) + w := by
  have hκ : 0 ≤ ‖z - y‖ ^ (-(1 : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
  by_cases h : ‖z - y‖ < 1
  · have hH : efH (z - y) = ‖z - y‖ ^ (-(1 : ℝ)) := by
      unfold efH
      rw [indicator_of_mem (mem_ball_zero_iff.2 h)]
    rw [hH]
    nlinarith [mul_le_mul_of_nonneg_right hw1 hκ]
  · have hH : efH (z - y) = 0 := by
      unfold efH
      rw [indicator_of_notMem (fun hm => h (mem_ball_zero_iff.1 hm))]
    have hκ1 : ‖z - y‖ ^ (-(1 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg_one]
      exact inv_le_one_of_one_le₀ (not_lt.1 h)
    rw [hH]
    nlinarith [mul_le_mul_of_nonneg_left hκ1 hw0]

theorem trap_potential_eq (ω : ℝ) (ρ : Position (.trap ω) → ℝ) (hmeas : Measurable ρ)
    (hnn : ∀ y, 0 ≤ ρ y) (z : Pos) :
    potential (.trap ω) ρ z = ∫ y, ρ y * ‖z - y.val‖ ^ (-(1 : ℝ)) ∂positionMeasure (.trap ω) := by
  unfold potential mu
  rw [integral_withDensity_eq_integral_toReal_smul₀ (f := fun y => ENNReal.ofReal (ρ y))
    (ENNReal.measurable_ofReal.comp hmeas).aemeasurable
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (hnn y), trap_green, invRadius, Real.rpow_neg_one, mul_comm]

theorem trap_kernel_integrable (ω : ℝ) (z : Pos) (f : Position (.trap ω) → ℝ) (hf : Measurable f)
    (hb : ∀ y, |f y| ≤ 2 * maxwell 1 y.val) :
    Integrable (fun y : Position (.trap ω) => f y * ‖z - y.val‖ ^ (-(1 : ℝ))) (positionMeasure (.trap ω)) := by
  have hG : Integrable (fun w : Pos => 2 * (efH (z - w) + maxwell 1 w)) :=
    ((efH_integrable.comp_sub_left z).add (ea_maxwell 1 one_pos).1).const_mul 2
  have hG' := (trap_integrable_iff ω (fun w : Pos => 2 * (efH (z - w) + maxwell 1 w))).2 hG
  have hκm : Measurable (fun y : Position (.trap ω) => ‖z - y.val‖ ^ (-(1 : ℝ))) :=
    (measurable_norm.comp (measurable_const.sub measurable_subtypeVal)).pow_const _
  refine Integrable.mono' hG' (hf.mul hκm).aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  have hκ : 0 ≤ ‖z - y.val‖ ^ (-(1 : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hκ]
  calc |f y| * ‖z - y.val‖ ^ (-(1 : ℝ)) ≤ (2 * maxwell 1 y.val) * ‖z - y.val‖ ^ (-(1 : ℝ)) :=
        mul_le_mul_of_nonneg_right (hb y) hκ
    _ = 2 * (maxwell 1 y.val * ‖z - y.val‖ ^ (-(1 : ℝ))) := by ring
    _ ≤ 2 * (efH (z - y.val) + maxwell 1 y.val) :=
        mul_le_mul_of_nonneg_left (efl_kernel_le z y.val _ (maxwell_nonneg _) (maxwell_one_le_one _)) (by norm_num)

theorem trap_H_integral (ω : ℝ) (z : Pos) :
    ∫ y : Position (.trap ω), efH (z - y.val) ∂positionMeasure (.trap ω) = 2 * Real.pi := by
  have h := trap_integral_eq ω (fun w => efH (z - w))
  rw [show (∫ y : Position (.trap ω), efH (z - y.val) ∂positionMeasure (.trap ω))
      = ∫ w : Pos, efH (z - w) from h]
  rw [integral_sub_left_eq_self efH volume z, efH_integral]

theorem trap_m_integral (ω : ℝ) : ∫ y : Position (.trap ω), maxwell 1 y.val ∂positionMeasure (.trap ω) = 1 := by
  rw [trap_integral_eq ω (maxwell 1)]
  exact (ea_maxwell 1 one_pos).2

theorem efl_potential_diff (ω : ℝ) (ρ ρ' : Position (.trap ω) → ℝ) (hm : Measurable ρ) (hm' : Measurable ρ')
    (h0 : ∀ y, 0 ≤ ρ y) (h0' : ∀ y, 0 ≤ ρ' y) (hb : ∀ y, ρ y ≤ 2 * maxwell 1 y.val)
    (hb' : ∀ y, ρ' y ≤ 2 * maxwell 1 y.val) (D : ℝ) (hD0 : 0 ≤ D)
    (hD : ∀ y, |ρ y - ρ' y| ≤ D * maxwell 1 y.val) (z : Pos) :
    |potential (.trap ω) ρ z - potential (.trap ω) ρ' z| ≤ D * (2 * Real.pi + 1) := by
  have hk1 := trap_kernel_integrable ω z ρ hm (fun y => by
    rw [abs_of_nonneg (h0 y)]; exact hb y)
  have hk2 := trap_kernel_integrable ω z ρ' hm' (fun y => by
    rw [abs_of_nonneg (h0' y)]; exact hb' y)
  have hHi : Integrable (fun y : Position (.trap ω) => efH (z - y.val)) (positionMeasure (.trap ω)) :=
    (trap_integrable_iff ω (fun w => efH (z - w))).2 (efH_integrable.comp_sub_left z)
  have hmi : Integrable (fun y : Position (.trap ω) => maxwell 1 y.val) (positionMeasure (.trap ω)) :=
    (trap_integrable_iff ω (maxwell 1)).2 (ea_maxwell 1 one_pos).1
  rw [trap_potential_eq ω ρ hm h0 z, trap_potential_eq ω ρ' hm' h0' z, ← integral_sub hk1 hk2]
  calc |∫ y, (ρ y * ‖z - y.val‖ ^ (-(1 : ℝ)) - ρ' y * ‖z - y.val‖ ^ (-(1 : ℝ))) ∂positionMeasure (.trap ω)|
      = ‖∫ y, (ρ y * ‖z - y.val‖ ^ (-(1 : ℝ)) - ρ' y * ‖z - y.val‖ ^ (-(1 : ℝ))) ∂positionMeasure (.trap ω)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ y, ‖ρ y * ‖z - y.val‖ ^ (-(1 : ℝ)) - ρ' y * ‖z - y.val‖ ^ (-(1 : ℝ))‖ ∂positionMeasure (.trap ω) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y, D * (efH (z - y.val) + maxwell 1 y.val) ∂positionMeasure (.trap ω) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => norm_nonneg _)
          ((hHi.add hmi).const_mul D) (Filter.Eventually.of_forall fun y => ?_)
        dsimp only
        have hκ : 0 ≤ ‖z - y.val‖ ^ (-(1 : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
        rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg hκ]
        calc |ρ y - ρ' y| * ‖z - y.val‖ ^ (-(1 : ℝ)) ≤ (D * maxwell 1 y.val) * ‖z - y.val‖ ^ (-(1 : ℝ)) :=
              mul_le_mul_of_nonneg_right (hD y) hκ
          _ = D * (maxwell 1 y.val * ‖z - y.val‖ ^ (-(1 : ℝ))) := by ring
          _ ≤ D * (efH (z - y.val) + maxwell 1 y.val) :=
              mul_le_mul_of_nonneg_left (efl_kernel_le z y.val _ (maxwell_nonneg _) (maxwell_one_le_one _)) hD0
    _ = D * (2 * Real.pi + 1) := by
        rw [integral_const_mul, integral_add hHi hmi, trap_H_integral ω z, trap_m_integral ω]

noncomputable def efWeight (ω : ℝ) (s : Sign) (β : ℝ) (ρ : Position (.trap ω) → ℝ) (z : Pos) : ℝ :=
  Real.exp (β * (s.val * potential (.trap ω) ρ z))

noncomputable def efZ (ω : ℝ) (s : Sign) (β : ℝ) (ρ : Position (.trap ω) → ℝ) : ℝ :=
  ∫ z : Pos, maxwell 1 z * efWeight ω s β ρ z

theorem efWeight_nonneg (ω : ℝ) (s : Sign) (β : ℝ) (ρ : Position (.trap ω) → ℝ) (z : Pos) :
    0 ≤ efWeight ω s β ρ z :=
  (Real.exp_pos _).le

theorem ef_integrand_int (ω : ℝ) (hω : 0 < ω) (s : Sign) (β B₀ : ℝ) (hβ : 0 < β) (ρ : Position (.trap ω) → ℝ)
    (hρ : probabilityDensity (.trap ω) 2 ρ) (hUb : ∀ z, |potential (.trap ω) ρ z| ≤ B₀) :
    Integrable (fun z : Pos => maxwell 1 z * efWeight ω s β ρ z) := by
  have hm_int := (ea_maxwell 1 one_pos).1
  have hUm : Measurable (potential (.trap ω) ρ) := ea_potential_measurable (.trap ω) hω 2 two_pos ρ hρ
  have hwm : Measurable (efWeight ω s β ρ) := by
    unfold efWeight
    exact Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_const.mul hUm))
  refine Integrable.mono' (hm_int.mul_const (Real.exp (β * B₀)))
    (maxwell_continuous.measurable.mul hwm).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (maxwell_nonneg z) (efWeight_nonneg ω s β ρ z))]
  exact mul_le_mul_of_nonneg_left (efl_exp_weight s β B₀ _ hβ (hUb z)).2 (maxwell_nonneg z)

theorem efZ_bounds (ω : ℝ) (hω : 0 < ω) (s : Sign) (β B₀ : ℝ) (hβ : 0 < β) (ρ : Position (.trap ω) → ℝ)
    (hρ : probabilityDensity (.trap ω) 2 ρ) (hUb : ∀ z, |potential (.trap ω) ρ z| ≤ B₀) :
    Real.exp (-(β * B₀)) ≤ efZ ω s β ρ ∧ efZ ω s β ρ ≤ Real.exp (β * B₀) := by
  have hm_int := (ea_maxwell 1 one_pos).1
  have hm_one := (ea_maxwell 1 one_pos).2
  have hI := ef_integrand_int ω hω s β B₀ hβ ρ hρ hUb
  have hwb : ∀ z : Pos, Real.exp (-(β * B₀)) ≤ efWeight ω s β ρ z ∧ efWeight ω s β ρ z ≤ Real.exp (β * B₀) :=
    fun z => efl_exp_weight s β B₀ _ hβ (hUb z)
  constructor
  · unfold efZ
    calc Real.exp (-(β * B₀)) = ∫ z : Pos, Real.exp (-(β * B₀)) * maxwell 1 z := by
          rw [integral_const_mul, hm_one, mul_one]
      _ ≤ ∫ z : Pos, maxwell 1 z * efWeight ω s β ρ z :=
          integral_mono (hm_int.const_mul _) hI (fun z => by
            nlinarith [mul_le_mul_of_nonneg_left (hwb z).1 (maxwell_nonneg z)])
  · unfold efZ
    calc ∫ z : Pos, maxwell 1 z * efWeight ω s β ρ z ≤ ∫ z : Pos, maxwell 1 z * Real.exp (β * B₀) :=
          integral_mono hI (hm_int.mul_const _) (fun z => mul_le_mul_of_nonneg_left (hwb z).2 (maxwell_nonneg z))
      _ = Real.exp (β * B₀) := by rw [integral_mul_const, hm_one, one_mul]

theorem efZ_diff (ω : ℝ) (hω : 0 < ω) (s : Sign) (β B₀ L : ℝ) (hβ : 0 < β) (ρ ρ' : Position (.trap ω) → ℝ)
    (hρ : probabilityDensity (.trap ω) 2 ρ) (hρ' : probabilityDensity (.trap ω) 2 ρ')
    (hUb : ∀ z, |potential (.trap ω) ρ z| ≤ B₀) (hUb' : ∀ z, |potential (.trap ω) ρ' z| ≤ B₀)
    (hL : ∀ z : Pos, |potential (.trap ω) ρ z - potential (.trap ω) ρ' z| ≤ L) :
    |efZ ω s β ρ - efZ ω s β ρ'| ≤ Real.exp (β * B₀) * (β * L) := by
  have hm_int := (ea_maxwell 1 one_pos).1
  have hm_one := (ea_maxwell 1 one_pos).2
  have hI1 := ef_integrand_int ω hω s β B₀ hβ ρ hρ hUb
  have hI2 := ef_integrand_int ω hω s β B₀ hβ ρ' hρ' hUb'
  have hdiff : efZ ω s β ρ - efZ ω s β ρ'
      = ∫ z : Pos, maxwell 1 z * (efWeight ω s β ρ z - efWeight ω s β ρ' z) := by
    unfold efZ
    rw [← integral_sub hI1 hI2]
    congr 1
    funext z
    ring
  rw [hdiff]
  have hpt : ∀ z : Pos, |efWeight ω s β ρ z - efWeight ω s β ρ' z| ≤ Real.exp (β * B₀) * (β * L) := by
    intro z
    unfold efWeight
    refine (efl_exp_weight_diff s β B₀ _ _ hβ (hUb z) (hUb' z)).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hL z) hβ.le) (Real.exp_pos _).le
  calc |∫ z : Pos, maxwell 1 z * (efWeight ω s β ρ z - efWeight ω s β ρ' z)|
      = ‖∫ z : Pos, maxwell 1 z * (efWeight ω s β ρ z - efWeight ω s β ρ' z)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ z : Pos, ‖maxwell 1 z * (efWeight ω s β ρ z - efWeight ω s β ρ' z)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z : Pos, maxwell 1 z * (Real.exp (β * B₀) * (β * L)) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => norm_nonneg _)
          (hm_int.mul_const _) (Filter.Eventually.of_forall fun z => ?_)
        dsimp only
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (maxwell_nonneg z)]
        exact mul_le_mul_of_nonneg_left (hpt z) (maxwell_nonneg z)
    _ = Real.exp (β * B₀) * (β * L) := by rw [integral_mul_const, hm_one, one_mul]

theorem efl_ratio (a a' Z Z' E q c : ℝ) (hq : 0 < q) (hqE : q * E = 1) (hE : 0 < E)
    (hE4 : E * E * E * E ≤ 2) (hc : 0 ≤ c) (ha0 : 0 ≤ a') (ha'E : a' ≤ E)
    (hZ : q ≤ Z) (hZ' : q ≤ Z') (hZE : Z' ≤ E) (hda : |a - a'| ≤ E * c) (hdZ : |Z - Z'| ≤ E * c) :
    |a / Z - a' / Z'| ≤ 4 * c := by
  have hZpos : 0 < Z := lt_of_lt_of_le hq hZ
  have hZ'pos : 0 < Z' := lt_of_lt_of_le hq hZ'
  have hE2 : E * E ≤ 2 * (q * q) := by
    have h1 : E * E = (E * E * E * E) * (q * q) := by
      have : (E * E * E * E) * (q * q) = E * E * ((q * E) * (q * E)) := by ring
      rw [this, hqE]; ring
    nlinarith [mul_le_mul_of_nonneg_right hE4 (mul_self_nonneg q)]
  rw [div_sub_div _ _ hZpos.ne' hZ'pos.ne', abs_div, abs_of_pos (mul_pos hZpos hZ'pos),
    div_le_iff₀ (mul_pos hZpos hZ'pos)]
  have e1 : a * Z' - Z * a' = (a - a') * Z' + a' * (Z' - Z) := by ring
  have h1 : |a * Z' - Z * a'| ≤ E * c * E + E * (E * c) := by
    rw [e1]
    calc |(a - a') * Z' + a' * (Z' - Z)| ≤ |(a - a') * Z'| + |a' * (Z' - Z)| := abs_add_le _ _
      _ = |a - a'| * Z' + a' * |Z - Z'| := by
          rw [abs_mul, abs_mul, abs_sub_comm Z' Z, abs_of_pos hZ'pos, abs_of_nonneg ha0]
      _ ≤ E * c * E + E * (E * c) :=
          add_le_add (mul_le_mul hda hZE hZ'pos.le (by positivity))
            (mul_le_mul ha'E hdZ (abs_nonneg _) hE.le)
  have hZZ : q * q ≤ Z * Z' := mul_le_mul hZ hZ' hq.le hZpos.le
  nlinarith [mul_le_mul_of_nonneg_left hZZ (by linarith : (0 : ℝ) ≤ 4 * c),
    mul_le_mul_of_nonneg_left hE2 hc]

theorem ef_canonical (ω : ℝ) (s : Sign) (β : ℝ) (hβω : β * ω ^ 2 = 1) (ρ : Position (.trap ω) → ℝ) (z : Pos) :
    canonicalRho (.trap ω) s β ρ z = maxwell 1 z * efWeight ω s β ρ z / efZ ω s β ρ := by
  have hT : ∫ x : Position (.trap ω), thermalShape (.trap ω) s β ρ x.val ∂positionMeasure (.trap ω)
      = ∫ w : Pos, thermalShape (.trap ω) s β ρ w :=
    trap_integral_eq ω (fun w => thermalShape (.trap ω) s β ρ w)
  have hthN : thermalNorm (.trap ω) s β ρ = efZ ω s β ρ / (1 / (2 * Real.pi)) ^ (3 / 2 : ℝ) := by
    unfold thermalNorm efZ
    rw [hT, ← integral_div]
    congr 1
    funext w
    rw [ef_shape_eq ω β hβω s ρ w]
    unfold efWeight
    ring
  unfold canonicalRho
  rw [ef_shape_eq ω β hβω s ρ z, hthN]
  unfold efWeight
  rcases eq_or_ne (efZ ω s β ρ) 0 with hZ | hZ
  · rw [hZ]
    simp
  · have hk : (1 / (2 * Real.pi)) ^ (3 / 2 : ℝ) ≠ 0 := by positivity
    field_simp


/-- EF4. Contraction of the canonical map in the weighted sup norm (`κ = 4(2π+1)` absolute). -/
theorem ef_contraction (s : Sign) : ∃ β₂ κ : ℝ, 0 < β₂ ∧ 0 < κ ∧ ∀ β : ℝ, 0 < β → β ≤ β₂ → ∀ ω : ℝ, 0 < ω → β * ω ^ 2 = 1 →
    ∀ ρ ρ' : Position (.trap ω) → ℝ, Continuous ρ → Continuous ρ' → (∀ x, 0 ≤ ρ x ∧ ρ x ≤ 2 * maxwell 1 x.val) →
      (∀ x, 0 ≤ ρ' x ∧ ρ' x ≤ 2 * maxwell 1 x.val) → (∫ x, ρ x ∂positionMeasure (.trap ω) = 1) →
      (∫ x, ρ' x ∂positionMeasure (.trap ω) = 1) → ∀ x : Position (.trap ω),
        |canonicalRho (.trap ω) s β ρ x.val - canonicalRho (.trap ω) s β ρ' x.val| ≤
          κ * β * maxwell 1 x.val * ⨆ y : Position (.trap ω), |ρ y - ρ' y| / maxwell 1 y.val := by
  obtain ⟨B₀, hB₀, hBd⟩ := ef_trap_potential_sup 2 two_pos
  refine ⟨Real.log 2 / (4 * B₀), 4 * (2 * Real.pi + 1), div_pos (Real.log_pos one_lt_two) (by linarith),
    by positivity, ?_⟩
  intro β hβ hβ₂ ω hω hβω ρ ρ' hc hc' hρb hρ'b hm1 hm1' x
  have hβ4 : 4 * (β * B₀) ≤ Real.log 2 := by
    have := (le_div_iff₀ (by linarith : (0 : ℝ) < 4 * B₀)).1 hβ₂
    linarith
  have hE4 : Real.exp (β * B₀) * Real.exp (β * B₀) * Real.exp (β * B₀) * Real.exp (β * B₀) ≤ 2 := by
    have e : Real.exp (β * B₀) * Real.exp (β * B₀) * Real.exp (β * B₀) * Real.exp (β * B₀)
        = Real.exp (4 * (β * B₀)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
    rw [e]
    calc Real.exp (4 * (β * B₀)) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 hβ4
      _ = 2 := Real.exp_log two_pos
  have hqE : Real.exp (-(β * B₀)) * Real.exp (β * B₀) = 1 := by
    rw [← Real.exp_add]; simp
  have hρ2 : probabilityDensity (.trap ω) 2 ρ :=
    ef_set_facts ω hω ρ hc (fun y => (hρb y).1) (fun y => (hρb y).2) hm1
  have hρ'2 : probabilityDensity (.trap ω) 2 ρ' :=
    ef_set_facts ω hω ρ' hc' (fun y => (hρ'b y).1) (fun y => (hρ'b y).2) hm1'
  have hUb := hBd ω ρ hρ2
  have hUb' := hBd ω ρ' hρ'2
  have hmeas : Measurable ρ := hc.measurable
  have hmeas' : Measurable ρ' := hc'.measurable
  have hmpos : ∀ y : Position (.trap ω), 0 < maxwell 1 y.val := fun y => maxwell_pos y.val
  set D := ⨆ y : Position (.trap ω), |ρ y - ρ' y| / maxwell 1 y.val with hDdef
  have hbdd : BddAbove (Set.range fun y : Position (.trap ω) => |ρ y - ρ' y| / maxwell 1 y.val) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨y, rfl⟩
    rw [div_le_iff₀ (hmpos y)]
    obtain ⟨h1a, h1b⟩ := hρb y
    obtain ⟨h2a, h2b⟩ := hρ'b y
    rw [abs_le]
    constructor <;> linarith
  have hD_le : ∀ y : Position (.trap ω), |ρ y - ρ' y| ≤ D * maxwell 1 y.val :=
    fun y => (div_le_iff₀ (hmpos y)).1 (le_ciSup hbdd y)
  have hD0 : 0 ≤ D :=
    le_trans (div_nonneg (abs_nonneg _) (hmpos x).le) (le_ciSup hbdd x)
  have hL : ∀ z : Pos, |potential (.trap ω) ρ z - potential (.trap ω) ρ' z| ≤ D * (2 * Real.pi + 1) :=
    fun z => efl_potential_diff ω ρ ρ' hmeas hmeas' (fun y => (hρb y).1) (fun y => (hρ'b y).1)
      (fun y => (hρb y).2) (fun y => (hρ'b y).2) D hD0 hD_le z
  have hZ := efZ_bounds ω hω s β B₀ hβ ρ hρ2 hUb
  have hZ' := efZ_bounds ω hω s β B₀ hβ ρ' hρ'2 hUb'
  have hZd := efZ_diff ω hω s β B₀ (D * (2 * Real.pi + 1)) hβ ρ ρ' hρ2 hρ'2 hUb hUb' hL
  have hmax : ∀ z : Pos, |efWeight ω s β ρ z - efWeight ω s β ρ' z|
      ≤ Real.exp (β * B₀) * (β * (D * (2 * Real.pi + 1))) := by
    intro z
    unfold efWeight
    refine (efl_exp_weight_diff s β B₀ _ _ hβ (hUb z) (hUb' z)).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hL z) hβ.le) (Real.exp_pos _).le
  have key := efl_ratio (efWeight ω s β ρ x.val) (efWeight ω s β ρ' x.val) (efZ ω s β ρ) (efZ ω s β ρ')
    (Real.exp (β * B₀)) (Real.exp (-(β * B₀))) (β * (D * (2 * Real.pi + 1)))
    (Real.exp_pos _) hqE (Real.exp_pos _) hE4
    (mul_nonneg hβ.le (mul_nonneg hD0 (by positivity)))
    (efWeight_nonneg ω s β ρ' x.val)
    (by
      unfold efWeight
      exact (efl_exp_weight s β B₀ _ hβ (hUb' x.val)).2)
    hZ.1 hZ'.1 hZ'.2 (hmax x.val) hZd
  rw [ef_canonical ω s β hβω ρ x.val, ef_canonical ω s β hβω ρ' x.val]
  have hfac : maxwell 1 x.val * efWeight ω s β ρ x.val / efZ ω s β ρ
      - maxwell 1 x.val * efWeight ω s β ρ' x.val / efZ ω s β ρ'
      = maxwell 1 x.val * (efWeight ω s β ρ x.val / efZ ω s β ρ
        - efWeight ω s β ρ' x.val / efZ ω s β ρ') := by ring
  rw [hfac, abs_mul, abs_of_nonneg (maxwell_nonneg _)]
  calc maxwell 1 x.val * |efWeight ω s β ρ x.val / efZ ω s β ρ - efWeight ω s β ρ' x.val / efZ ω s β ρ'|
      ≤ maxwell 1 x.val * (4 * (β * (D * (2 * Real.pi + 1)))) :=
        mul_le_mul_of_nonneg_left key (maxwell_nonneg _)
    _ = 4 * (2 * Real.pi + 1) * β * maxwell 1 x.val * D := by ring


/-! ### EF5: Banach fixed point -/

/-- Bounded continuous functions on the trap phase space: `g` stands for the density `maxwell · g`. -/
abbrev EFX (ω : ℝ) := BoundedContinuousFunction (Position (.trap ω)) ℝ

theorem ef_int_mul (ω : ℝ) (g : EFX ω) :
    Integrable (fun x : Position (.trap ω) => maxwell 1 x.val * g x) (positionMeasure (.trap ω)) := by
  refine Integrable.mono' (((trap_integrable_iff ω (maxwell 1)).2 (ea_maxwell 1 one_pos).1).mul_const ‖g‖)
    ((maxwell_continuous.comp continuous_subtypeVal).mul g.continuous).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (maxwell_nonneg _)]
  have := g.norm_coe_le_norm x
  rw [Real.norm_eq_abs] at this
  exact mul_le_mul_of_nonneg_left this (maxwell_nonneg _)

theorem ef_L_lip (ω : ℝ) :
    LipschitzWith 1 (fun g : EFX ω => ∫ x, maxwell 1 x.val * g x ∂positionMeasure (.trap ω)) := by
  refine LipschitzWith.of_dist_le_mul fun g h => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  calc |∫ x, maxwell 1 x.val * g x ∂positionMeasure (.trap ω) - ∫ x, maxwell 1 x.val * h x ∂positionMeasure (.trap ω)|
      = |∫ x, (maxwell 1 x.val * g x - maxwell 1 x.val * h x) ∂positionMeasure (.trap ω)| := by
        rw [integral_sub (ef_int_mul ω g) (ef_int_mul ω h)]
    _ = ‖∫ x, (maxwell 1 x.val * g x - maxwell 1 x.val * h x) ∂positionMeasure (.trap ω)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, ‖maxwell 1 x.val * g x - maxwell 1 x.val * h x‖ ∂positionMeasure (.trap ω) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x, maxwell 1 x.val * dist g h ∂positionMeasure (.trap ω) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => norm_nonneg _)
          (((trap_integrable_iff ω (maxwell 1)).2 (ea_maxwell 1 one_pos).1).mul_const _)
          (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (maxwell_nonneg _)]
        have hd := BoundedContinuousFunction.dist_coe_le_dist (f := g) (g := h) x
        rw [Real.dist_eq] at hd
        exact mul_le_mul_of_nonneg_left hd (maxwell_nonneg _)
    _ = dist g h := by rw [integral_mul_const, trap_m_integral ω, one_mul]

theorem ef_eval_cont (ω : ℝ) (x : Position (.trap ω)) : Continuous (fun g : EFX ω => g x) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun f g => ?_).continuous
  rw [NNReal.coe_one, one_mul]
  exact BoundedContinuousFunction.dist_coe_le_dist (f := f) (g := g) x

theorem ef_K_closed (ω : ℝ) :
    IsClosed {g : EFX ω | (∀ x, 0 ≤ g x ∧ g x ≤ 2) ∧
      ∫ x, maxwell 1 x.val * g x ∂positionMeasure (.trap ω) = 1} := by
  have h1 : IsClosed {g : EFX ω | ∀ x, 0 ≤ g x ∧ g x ≤ 2} := by
    have e : {g : EFX ω | ∀ x, 0 ≤ g x ∧ g x ≤ 2} = ⋂ x, {g : EFX ω | 0 ≤ g x ∧ g x ≤ 2} := by
      ext g; simp
    rw [e]
    refine isClosed_iInter fun x => ?_
    show IsClosed ({g : EFX ω | 0 ≤ g x} ∩ {g : EFX ω | g x ≤ 2})
    exact (isClosed_le continuous_const (ef_eval_cont ω x)).inter
      (isClosed_le (ef_eval_cont ω x) continuous_const)
  have h2 : IsClosed {g : EFX ω | ∫ x, maxwell 1 x.val * g x ∂positionMeasure (.trap ω) = 1} :=
    isClosed_eq (ef_L_lip ω).continuous continuous_const
  exact h1.inter h2

theorem ef_fixed_point (s : Sign) (β ω κ : ℝ) (hβ : 0 < β) (hω : 0 < ω) (hβω : β * ω ^ 2 = 1)
    (hκ : 0 < κ) (hβκ : κ * β ≤ 1 / 2)
    (hT : ∀ ρ : Position (.trap ω) → ℝ, Continuous ρ → (∀ x, 0 ≤ ρ x) → (∀ x, ρ x ≤ 2 * maxwell 1 x.val) →
      (∫ x, ρ x ∂positionMeasure (.trap ω) = 1) →
      Continuous (fun x : Position (.trap ω) => canonicalRho (.trap ω) s β ρ x.val) ∧
      (∀ x : Position (.trap ω), 0 ≤ canonicalRho (.trap ω) s β ρ x.val ∧
        canonicalRho (.trap ω) s β ρ x.val ≤ 2 * maxwell 1 x.val) ∧
      ∫ x, canonicalRho (.trap ω) s β ρ x.val ∂positionMeasure (.trap ω) = 1)
    (hC : ∀ ρ ρ' : Position (.trap ω) → ℝ, Continuous ρ → Continuous ρ' →
      (∀ x, 0 ≤ ρ x ∧ ρ x ≤ 2 * maxwell 1 x.val) → (∀ x, 0 ≤ ρ' x ∧ ρ' x ≤ 2 * maxwell 1 x.val) →
      (∫ x, ρ x ∂positionMeasure (.trap ω) = 1) → (∫ x, ρ' x ∂positionMeasure (.trap ω) = 1) →
      ∀ x : Position (.trap ω), |canonicalRho (.trap ω) s β ρ x.val - canonicalRho (.trap ω) s β ρ' x.val| ≤
        κ * β * maxwell 1 x.val * ⨆ y : Position (.trap ω), |ρ y - ρ' y| / maxwell 1 y.val) :
    ∃ ρ : Position (.trap ω) → ℝ, Equilibrium (.trap ω) s β 2 ρ ∧ ∀ x, ρ x ≤ 2 * maxwell 1 x.val := by
  haveI : Nonempty (Position (.trap ω)) := ⟨⟨0, Set.mem_univ _⟩⟩
  let K : Set (EFX ω) := {g : EFX ω | (∀ x, 0 ≤ g x ∧ g x ≤ 2) ∧
      ∫ x, maxwell 1 x.val * g x ∂positionMeasure (.trap ω) = 1}
  have hKc : IsClosed K := ef_K_closed ω
  haveI : CompleteSpace K := hKc.completeSpace_coe
  have hm_pos : ∀ x : Position (.trap ω), 0 < maxwell 1 x.val := fun x => maxwell_pos x.val
  -- facts about the density `maxwell · g` for `g ∈ K`
  have hrho : ∀ g : EFX ω, g ∈ K →
      Continuous (fun y : Position (.trap ω) => maxwell 1 y.val * g y) ∧
      (∀ y : Position (.trap ω), 0 ≤ maxwell 1 y.val * g y ∧ maxwell 1 y.val * g y ≤ 2 * maxwell 1 y.val) ∧
      (∫ y, maxwell 1 y.val * g y ∂positionMeasure (.trap ω) = 1) := by
    intro g hg
    refine ⟨(maxwell_continuous.comp continuous_subtypeVal).mul g.continuous, fun y => ⟨?_, ?_⟩, hg.2⟩
    · exact mul_nonneg (maxwell_nonneg _) (hg.1 y).1
    · nlinarith [(hg.1 y).2, maxwell_nonneg y.val]
  -- the map on `K`: the canonical density divided by the weight
  have hPhi : ∀ g : EFX ω, g ∈ K → ∃ f : EFX ω, f ∈ K ∧ ∀ x, f x =
      canonicalRho (.trap ω) s β (fun y => maxwell 1 y.val * g y) x.val / maxwell 1 x.val := by
    intro g hg
    obtain ⟨hρc, hρb, hρm⟩ := hrho g hg
    obtain ⟨hcc, hcb, hcm⟩ := hT (fun y => maxwell 1 y.val * g y) hρc (fun y => (hρb y).1)
      (fun y => (hρb y).2) hρm
    have hF : Continuous (fun x : Position (.trap ω) =>
        canonicalRho (.trap ω) s β (fun y => maxwell 1 y.val * g y) x.val / maxwell 1 x.val) :=
      hcc.div (maxwell_continuous.comp continuous_subtypeVal) (fun x => (hm_pos x).ne')
    have hFb : ∀ x : Position (.trap ω), ‖canonicalRho (.trap ω) s β (fun y => maxwell 1 y.val * g y) x.val /
        maxwell 1 x.val‖ ≤ 2 := by
      intro x
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hcb x).1 (hm_pos x).le), div_le_iff₀ (hm_pos x)]
      linarith [(hcb x).2]
    have hfx : ∀ x, (BoundedContinuousFunction.ofNormedAddCommGroup _ hF 2 hFb) x =
        canonicalRho (.trap ω) s β (fun y => maxwell 1 y.val * g y) x.val / maxwell 1 x.val := fun x => rfl
    refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hF 2 hFb, ⟨fun x => ?_, ?_⟩, hfx⟩
    · rw [hfx]
      refine ⟨div_nonneg (hcb x).1 (hm_pos x).le, ?_⟩
      rw [div_le_iff₀ (hm_pos x)]
      linarith [(hcb x).2]
    · have hmul : ∀ x : Position (.trap ω), maxwell 1 x.val *
          (canonicalRho (.trap ω) s β (fun y => maxwell 1 y.val * g y) x.val / maxwell 1 x.val)
          = canonicalRho (.trap ω) s β (fun y => maxwell 1 y.val * g y) x.val := fun x => by
        field_simp [(hm_pos x).ne']
      have : ∫ x, maxwell 1 x.val * (BoundedContinuousFunction.ofNormedAddCommGroup _ hF 2 hFb) x
          ∂positionMeasure (.trap ω)
          = ∫ x, canonicalRho (.trap ω) s β (fun y => maxwell 1 y.val * g y) x.val
            ∂positionMeasure (.trap ω) := by
        congr 1
        funext x
        rw [hfx, hmul]
      rw [this]
      exact hcm
  choose Φ hΦK hΦ using hPhi
  let Φ' : K → K := fun g => ⟨Φ g.1 g.2, hΦK g.1 g.2⟩
  -- contraction with constant `1/2`
  have hcontr : ∀ g g' : K, dist (Φ' g) (Φ' g') ≤ ((1 / 2 : NNReal) : ℝ) * dist g g' := by
    intro g g'
    have hhalf : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
    rw [hhalf, Subtype.dist_eq, Subtype.dist_eq]
    show dist (Φ g.1 g.2) (Φ g'.1 g'.2) ≤ 1 / 2 * dist g.1 g'.1
    obtain ⟨hρc, hρb, hρm⟩ := hrho g.1 g.2
    obtain ⟨hρc', hρb', hρm'⟩ := hrho g'.1 g'.2
    have hS : (⨆ y : Position (.trap ω), |(maxwell 1 y.val * g.1 y) - (maxwell 1 y.val * g'.1 y)| / maxwell 1 y.val)
        ≤ dist g.1 g'.1 := by
      refine ciSup_le fun y => ?_
      rw [div_le_iff₀ (hm_pos y)]
      have hd := BoundedContinuousFunction.dist_coe_le_dist (f := g.1) (g := g'.1) y
      rw [Real.dist_eq] at hd
      calc |(maxwell 1 y.val * g.1 y) - (maxwell 1 y.val * g'.1 y)|
          = maxwell 1 y.val * |g.1 y - g'.1 y| := by
            rw [← mul_sub, abs_mul, abs_of_nonneg (maxwell_nonneg _)]
        _ ≤ maxwell 1 y.val * dist g.1 g'.1 := mul_le_mul_of_nonneg_left hd (maxwell_nonneg _)
        _ = dist g.1 g'.1 * maxwell 1 y.val := by ring
    rw [BoundedContinuousFunction.dist_le (by positivity)]
    intro x
    rw [hΦ g.1 g.2 x, hΦ g'.1 g'.2 x, Real.dist_eq, ← sub_div, abs_div, abs_of_pos (hm_pos x),
      div_le_iff₀ (hm_pos x)]
    have hc := hC (fun y => maxwell 1 y.val * g.1 y) (fun y => maxwell 1 y.val * g'.1 y) hρc hρc'
      hρb hρb' hρm hρm' x
    have hdist : 0 ≤ dist g.1 g'.1 := dist_nonneg
    calc |canonicalRho (.trap ω) s β (fun y => maxwell 1 y.val * g.1 y) x.val
          - canonicalRho (.trap ω) s β (fun y => maxwell 1 y.val * g'.1 y) x.val|
        ≤ κ * β * maxwell 1 x.val * dist g.1 g'.1 :=
          hc.trans (mul_le_mul_of_nonneg_left hS (by have := hm_pos x; positivity))
      _ ≤ 1 / 2 * dist g.1 g'.1 * maxwell 1 x.val := by
          have hm := (hm_pos x).le
          nlinarith [mul_nonneg hm hdist]
  have hLip : LipschitzWith (1 / 2 : NNReal) Φ' := LipschitzWith.of_dist_le_mul hcontr
  have hcon : ContractingWith (1 / 2 : NNReal) Φ' := ⟨by norm_num, hLip⟩
  -- a point of `K`: the constant function `1`
  let x0 : K := ⟨BoundedContinuousFunction.const (Position (.trap ω)) 1, by
    refine ⟨fun x => ?_, ?_⟩
    · simp only [BoundedContinuousFunction.const_apply]; norm_num
    · simp only [BoundedContinuousFunction.const_apply, mul_one]
      exact trap_m_integral ω⟩
  obtain ⟨gs, hgs, _⟩ := ContractingWith.exists_fixedPoint hcon x0 (edist_ne_top _ _)
  have hfix : ∀ x : Position (.trap ω), gs.1 x = canonicalRho (.trap ω) s β (fun y => maxwell 1 y.val * gs.1 y) x.val
      / maxwell 1 x.val := by
    intro x
    have h2 : Φ gs.1 gs.2 x = gs.1 x := congrArg (fun f : K => f.1 x) hgs
    exact h2.symm.trans (hΦ gs.1 gs.2 x)
  obtain ⟨hgb, _⟩ := gs.2
  have hdens := hrho gs.1 gs.2
  refine ⟨fun y => maxwell 1 y.val * gs.1 y, ⟨ef_set_facts ω hω _ hdens.1 (fun y => (hdens.2.1 y).1)
    (fun y => (hdens.2.1 y).2) hdens.2.2, Filter.Eventually.of_forall fun x => ?_⟩, fun x => ?_⟩
  · show maxwell 1 x.val * gs.1 x = _
    rw [hfix x]
    field_simp [(hm_pos x).ne']
  · show maxwell 1 x.val * gs.1 x ≤ 2 * maxwell 1 x.val
    have := mul_le_mul_of_nonneg_left (hgb x).2 (maxwell_nonneg x.val)
    linarith

/-- EF5. The trap equilibrium example, with the continuity of the trap potential (EB block) as the
hypothesis `hpc`. -/
theorem trap_equilibrium_example_of (s : Sign)
    (hpc : ∀ (ω : ℝ) (ρ : Position (.trap ω) → ℝ), probabilityDensity (.trap ω) 2 ρ →
      Continuous (potential (.trap ω) ρ)) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β, 0 < β → β ≤ β₀ →
      ∃ ω : ℝ, 0 < ω ∧ β * ω ^ 2 = 1 ∧
        ∃ ρ : Position (.trap ω) → ℝ, Equilibrium (.trap ω) s β 2 ρ ∧ ∀ x, ρ x ≤ 2 * maxwell 1 x.val := by
  obtain ⟨β₁, hβ₁, hmap⟩ := ef_map_maps_of s hpc
  obtain ⟨β₂, κ, hβ₂, hκ, hcon⟩ := ef_contraction s
  refine ⟨min β₁ (min β₂ (1 / (2 * κ))), lt_min hβ₁ (lt_min hβ₂ (by positivity)), fun β hβ hβle => ?_⟩
  have h1 : β ≤ β₁ := le_trans hβle (min_le_left _ _)
  have h2 : β ≤ β₂ := le_trans hβle (le_trans (min_le_right _ _) (min_le_left _ _))
  have h3 : β ≤ 1 / (2 * κ) := le_trans hβle (le_trans (min_le_right _ _) (min_le_right _ _))
  have hβκ : κ * β ≤ 1 / 2 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * κ)).1 h3
    linarith
  have hωpos : 0 < Real.sqrt (1 / β) := Real.sqrt_pos.2 (by positivity)
  have hω2 : Real.sqrt (1 / β) ^ 2 = 1 / β := Real.sq_sqrt (by positivity)
  have hβω : β * Real.sqrt (1 / β) ^ 2 = 1 := by
    rw [hω2]; field_simp
  refine ⟨Real.sqrt (1 / β), hωpos, hβω, ?_⟩
  exact ef_fixed_point s β (Real.sqrt (1 / β)) κ hβ hωpos hβω hκ hβκ
    (hmap β hβ h1 _ hωpos hβω) (hcon β hβ h2 _ hωpos hβω)

/-! ### Continuity of the trap potential (discharges `hpc`) -/

theorem trap_ae_ne (ω : ℝ) (z : Pos) : ∀ᵐ y ∂positionMeasure (.trap ω), y.val ≠ z := by
  rw [MeasureTheory.ae_iff]
  have hs : {y : Position (.trap ω) | ¬ (y.val ≠ z)} = Subtype.val ⁻¹' {z} := by
    ext y; simp
  rw [hs]
  unfold positionMeasure
  rw [Measure.comap_apply _ Subtype.val_injective
    (fun s hs => ((MeasurableEmbedding.subtypeVal (positionDomain_measurableSet (.trap ω))).measurableSet_image).2 hs)
    _ (measurable_subtypeVal (measurableSet_singleton z))]
  exact measure_mono_null (Set.image_preimage_subset _ _) (measure_singleton z)

theorem trap_potential_eq_ae (ω : ℝ) (ρ : Position (.trap ω) → ℝ) (hmeas : Measurable ρ)
    (hnn : ∀ᵐ y ∂positionMeasure (.trap ω), 0 ≤ ρ y) (z : Pos) :
    potential (.trap ω) ρ z = ∫ y, ρ y * ‖z - y.val‖ ^ (-(1 : ℝ)) ∂positionMeasure (.trap ω) := by
  unfold potential mu
  rw [integral_withDensity_eq_integral_toReal_smul₀ (f := fun y => ENNReal.ofReal (ρ y))
    (ENNReal.measurable_ofReal.comp hmeas).aemeasurable
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hnn] with y hy
  rw [smul_eq_mul, ENNReal.toReal_ofReal hy, trap_green, invRadius, Real.rpow_neg_one, mul_comm]

/-- Truncation error kernel: `0 ≤ ‖w‖⁻¹ - 1/max ‖w‖ r ≤ ‖w‖⁻¹ 1_{‖w‖<r}` for `w ≠ 0`. -/
theorem trap_trunc_bounds (r : ℝ) (hr : 0 < r) (w : Pos) (hw : w ≠ 0) :
    0 ≤ ‖w‖ ^ (-(1 : ℝ)) - 1 / max ‖w‖ r ∧
      ‖w‖ ^ (-(1 : ℝ)) - 1 / max ‖w‖ r ≤ indicator (Metric.ball (0 : Pos) r) (fun v : Pos => ‖v‖ ^ (-(1 : ℝ))) w := by
  have ht : 0 < ‖w‖ := norm_pos_iff.2 hw
  simp only [Real.rpow_neg_one, one_div]
  rcases lt_or_ge ‖w‖ r with h | h
  · rw [max_eq_right h.le, indicator_of_mem (mem_ball_zero_iff.2 h)]
    have h1 : r⁻¹ ≤ ‖w‖⁻¹ := inv_anti₀ ht h.le
    have h2 : 0 ≤ r⁻¹ := by positivity
    constructor <;> linarith
  · rw [max_eq_left h, indicator_of_notMem (fun hm => absurd (mem_ball_zero_iff.1 hm) (not_lt.2 h))]
    constructor <;> simp

noncomputable def efHr (r : ℝ) (z : Pos) : ℝ :=
  indicator (Metric.ball (0 : Pos) r) (fun v : Pos => ‖v‖ ^ (-(1 : ℝ))) z

theorem efHr_integrable (r : ℝ) (hr : 0 < r) : Integrable (efHr r) :=
  (integrable_indicator_iff measurableSet_ball).2
    (CoulombCutoff.integrableOn_rpow_norm_ball (s := 1) (by norm_num) hr)

theorem efHr_integral (r : ℝ) (hr : 0 < r) : ∫ z, efHr r z = 2 * Real.pi * r ^ 2 := by
  unfold efHr
  rw [integral_indicator measurableSet_ball]
  have h := CoulombCutoff.integral_rpow_norm_ball (s := 1) (r := r) (by norm_num) hr
  rw [h]
  have e : (3 : ℝ) - 1 = 2 := by norm_num
  rw [e, Real.rpow_two]
  ring

theorem trap_Hr_integral (ω : ℝ) (r : ℝ) (hr : 0 < r) (z : Pos) :
    ∫ y : Position (.trap ω), efHr r (z - y.val) ∂positionMeasure (.trap ω) = 2 * Real.pi * r ^ 2 := by
  have h := trap_integral_eq ω (fun w => efHr r (z - w))
  rw [show (∫ y : Position (.trap ω), efHr r (z - y.val) ∂positionMeasure (.trap ω))
      = ∫ w : Pos, efHr r (z - w) from h]
  rw [integral_sub_left_eq_self (efHr r) volume z, efHr_integral r hr]

theorem trap_kernel_ae_integrable (ω : ℝ) (ρ : Position (.trap ω) → ℝ) (hmeas : Measurable ρ)
    (hnn : ∀ᵐ y ∂positionMeasure (.trap ω), 0 ≤ ρ y) (hbd : ∀ᵐ y ∂positionMeasure (.trap ω), ρ y ≤ 2)
    (hint : Integrable ρ (positionMeasure (.trap ω))) (z : Pos) :
    Integrable (fun y : Position (.trap ω) => ρ y * ‖z - y.val‖ ^ (-(1 : ℝ))) (positionMeasure (.trap ω)) := by
  have hG : Integrable (fun y : Position (.trap ω) => 2 * efH (z - y.val) + ρ y) (positionMeasure (.trap ω)) :=
    (((trap_integrable_iff ω (fun w => efH (z - w))).2 (efH_integrable.comp_sub_left z)).const_mul 2).add hint
  have hκm : Measurable (fun y : Position (.trap ω) => ‖z - y.val‖ ^ (-(1 : ℝ))) :=
    (measurable_norm.comp (measurable_const.sub measurable_subtypeVal)).pow_const _
  refine Integrable.mono' hG (hmeas.mul hκm).aestronglyMeasurable ?_
  filter_upwards [hnn, hbd] with y h0 h2
  have hκ : 0 ≤ ‖z - y.val‖ ^ (-(1 : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 hκ)]
  have hk := efl_kernel_le z y.val (ρ y / 2) (by linarith) (by linarith)
  have e : ρ y * ‖z - y.val‖ ^ (-(1 : ℝ)) = 2 * ((ρ y / 2) * ‖z - y.val‖ ^ (-(1 : ℝ))) := by ring
  rw [e]
  linarith

theorem trap_Ur_continuous (ω : ℝ) (ρ : Position (.trap ω) → ℝ) (hmeas : Measurable ρ)
    (hnn : ∀ᵐ y ∂positionMeasure (.trap ω), 0 ≤ ρ y) (hint : Integrable ρ (positionMeasure (.trap ω)))
    (r : ℝ) (hr : 0 < r) :
    Continuous (fun z : Pos => ∫ y, ρ y * (1 / max ‖z - y.val‖ r) ∂positionMeasure (.trap ω)) := by
  refine continuous_of_dominated (bound := fun y => ρ y * (1 / r)) (fun z => ?_) (fun z => ?_)
    (hint.mul_const _) ?_
  · exact (hmeas.mul (measurable_const.div
      (((measurable_norm.comp (measurable_const.sub measurable_subtypeVal))).max measurable_const))).aestronglyMeasurable
  · filter_upwards [hnn] with y hy
    have hpos : 0 ≤ 1 / max ‖z - y.val‖ r := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hy hpos)]
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hr (le_max_right _ _)) hy
  · filter_upwards with y
    exact continuous_const.mul (continuous_const.div
      (((continuous_id.sub continuous_const).norm).max continuous_const)
      (fun z => (lt_of_lt_of_le hr (le_max_right _ _)).ne'))

theorem trap_trunc_error (ω : ℝ) (ρ : Position (.trap ω) → ℝ) (hmeas : Measurable ρ)
    (hnn : ∀ᵐ y ∂positionMeasure (.trap ω), 0 ≤ ρ y) (hbd : ∀ᵐ y ∂positionMeasure (.trap ω), ρ y ≤ 2)
    (hint : Integrable ρ (positionMeasure (.trap ω))) (r : ℝ) (hr : 0 < r) (z : Pos) :
    |potential (.trap ω) ρ z - ∫ y, ρ y * (1 / max ‖z - y.val‖ r) ∂positionMeasure (.trap ω)|
      ≤ 4 * Real.pi * r ^ 2 := by
  rw [trap_potential_eq_ae ω ρ hmeas hnn z]
  have hi1 := trap_kernel_ae_integrable ω ρ hmeas hnn hbd hint z
  have hi2 : Integrable (fun y : Position (.trap ω) => ρ y * (1 / max ‖z - y.val‖ r)) (positionMeasure (.trap ω)) := by
    refine Integrable.mono' (hint.mul_const (1 / r)) (hmeas.mul (measurable_const.div
      (((measurable_norm.comp (measurable_const.sub measurable_subtypeVal))).max measurable_const))).aestronglyMeasurable ?_
    filter_upwards [hnn] with y hy
    have hpos : 0 ≤ 1 / max ‖z - y.val‖ r := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hy hpos)]
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hr (le_max_right _ _)) hy
  rw [← integral_sub hi1 hi2]
  have hpt : ∀ᵐ y ∂positionMeasure (.trap ω),
      0 ≤ ρ y * ‖z - y.val‖ ^ (-(1 : ℝ)) - ρ y * (1 / max ‖z - y.val‖ r) ∧
      ρ y * ‖z - y.val‖ ^ (-(1 : ℝ)) - ρ y * (1 / max ‖z - y.val‖ r) ≤ 2 * efHr r (z - y.val) := by
    filter_upwards [hnn, hbd, trap_ae_ne ω z] with y h0 h2 hne
    have hw : z - y.val ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
    obtain ⟨hd0, hd1⟩ := trap_trunc_bounds r hr (z - y.val) hw
    rw [← mul_sub]
    constructor
    · exact mul_nonneg h0 hd0
    · have h3 : ρ y * (‖z - y.val‖ ^ (-(1 : ℝ)) - 1 / max ‖z - y.val‖ r)
          ≤ 2 * (‖z - y.val‖ ^ (-(1 : ℝ)) - 1 / max ‖z - y.val‖ r) :=
        mul_le_mul_of_nonneg_right h2 hd0
      have h4 : 2 * (‖z - y.val‖ ^ (-(1 : ℝ)) - 1 / max ‖z - y.val‖ r) ≤ 2 * efHr r (z - y.val) := by
        unfold efHr; linarith
      linarith
  have hgi : Integrable (fun y : Position (.trap ω) => 2 * efHr r (z - y.val)) (positionMeasure (.trap ω)) :=
    ((trap_integrable_iff ω (fun w => efHr r (z - w))).2 ((efHr_integrable r hr).comp_sub_left z)).const_mul 2
  have hD0 : 0 ≤ ∫ y, (ρ y * ‖z - y.val‖ ^ (-(1 : ℝ)) - ρ y * (1 / max ‖z - y.val‖ r)) ∂positionMeasure (.trap ω) :=
    integral_nonneg_of_ae (hpt.mono fun y hy => hy.1)
  have hD1 : ∫ y, (ρ y * ‖z - y.val‖ ^ (-(1 : ℝ)) - ρ y * (1 / max ‖z - y.val‖ r)) ∂positionMeasure (.trap ω)
      ≤ ∫ y, 2 * efHr r (z - y.val) ∂positionMeasure (.trap ω) :=
    integral_mono_ae (hi1.sub hi2) hgi (hpt.mono fun y hy => hy.2)
  rw [integral_const_mul, trap_Hr_integral ω r hr z] at hD1
  rw [abs_of_nonneg hD0]
  nlinarith [hD1]

/-- The trap potential of a probability density bounded by `2` is continuous. -/
theorem trap_potential_continuous (ω : ℝ) (ρ : Position (.trap ω) → ℝ)
    (hρ : probabilityDensity (.trap ω) 2 ρ) : Continuous (potential (.trap ω) ρ) := by
  obtain ⟨hmeas, hnn2, hint, _⟩ := hρ
  have hnn : ∀ᵐ y ∂positionMeasure (.trap ω), 0 ≤ ρ y := hnn2.mono fun y hy => hy.1
  have hbd : ∀ᵐ y ∂positionMeasure (.trap ω), ρ y ≤ 2 := hnn2.mono fun y hy => hy.2
  refine TendstoUniformly.continuous
    (F := fun (r : ℝ) (z : Pos) => ∫ y, ρ y * (1 / max ‖z - y.val‖ r) ∂positionMeasure (.trap ω))
    (p := nhdsWithin (0 : ℝ) (Set.Ioi 0)) ?_ ?_
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hlim : Filter.Tendsto (fun r : ℝ => 4 * Real.pi * r ^ 2) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (0 : ℝ)) := by
      have hc : Continuous (fun r : ℝ => 4 * Real.pi * r ^ 2) := by fun_prop
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using this
    filter_upwards [hlim.eventually (gt_mem_nhds hε), self_mem_nhdsWithin] with r hr hrpos
    intro z
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (trap_trunc_error ω ρ hmeas hnn hbd hint r hrpos z) hr
  · have hev : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        Continuous (fun z : Pos => ∫ y, ρ y * (1 / max ‖z - y.val‖ r) ∂positionMeasure (.trap ω)) := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact trap_Ur_continuous ω ρ hmeas hnn hint r hr
    exact hev.frequently

/-- EF3 (frozen form), with the potential continuity proved above. -/
theorem ef_map_maps (s : Sign) :
    ∃ β₁ : ℝ, 0 < β₁ ∧ ∀ β : ℝ, 0 < β → β ≤ β₁ → ∀ ω : ℝ, 0 < ω → β * ω ^ 2 = 1 →
    ∀ ρ : Position (.trap ω) → ℝ, Continuous ρ → (∀ x, 0 ≤ ρ x) → (∀ x, ρ x ≤ 2 * maxwell 1 x.val) →
      (∫ x, ρ x ∂positionMeasure (.trap ω) = 1) →
      Continuous (fun x : Position (.trap ω) => canonicalRho (.trap ω) s β ρ x.val) ∧
      (∀ x : Position (.trap ω), 0 ≤ canonicalRho (.trap ω) s β ρ x.val ∧
        canonicalRho (.trap ω) s β ρ x.val ≤ 2 * maxwell 1 x.val) ∧
      ∫ x, canonicalRho (.trap ω) s β ρ x.val ∂positionMeasure (.trap ω) = 1 :=
  ef_map_maps_of s (fun ω ρ hρ => trap_potential_continuous ω ρ hρ)

/-- The frozen `trap_equilibrium_example`, with the potential continuity proved above. -/
theorem trap_equilibrium_example_proof (s : Sign) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β, 0 < β → β ≤ β₀ →
      ∃ ω : ℝ, 0 < ω ∧ β * ω ^ 2 = 1 ∧
        ∃ ρ : Position (.trap ω) → ℝ, Equilibrium (.trap ω) s β 2 ρ ∧ ∀ x, ρ x ≤ 2 * maxwell 1 x.val :=
  trap_equilibrium_example_of s (fun ω ρ hρ => trap_potential_continuous ω ρ hρ)

end ThermalChaos.EquilibriumProofs
