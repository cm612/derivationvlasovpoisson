module

public import ChaosF.Section2.Proofs.ExtNorms
public import RepulsiveChaos.Step.Exterior.Bernstein

/-! # Part F, Section 2: instantaneous rows of the exterior force (nodes F-X3, file ExtRow)

Helper prefix `xt_`.  The centred vector kernel `xt_cen x z = q outForce(x - z.1) - ∫ q outForce(x - w.1) dμ(w)`
(centred in the second argument under the mark law `μ`) is a sum of i.i.d. centred bounded terms; Part D's fibre
Bernstein inequality and the fibre-to-product lemma give the row bound on a set of mass `exp(-a p)`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal

/-- Centred vector kernel: `q outForce(x - z) - ∫ q outForce(x - w) dμ(w)`, centred in `z`. -/
noncomputable def xt_cen (χ ζ : ℝ → ℝ) (ε d q : ℝ) (μ : Measure Phase) (x : Pos) (z : Phase) : Pos :=
  q • outForce χ ζ ε d (x - z.1) - ∫ w : Phase, q • outForce χ ζ ε d (x - w.1) ∂μ

/-- Vector-valued mass bound for a probability measure. -/
lemma xt_vec_mass {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Phase}
    [IsProbabilityMeasure μ] {g : Phase → E} {B : ℝ} (h : ∀ w, ‖g w‖ ≤ B) :
    ‖∫ w, g w ∂μ‖ ≤ B := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall h)
  simpa using this

/-- The vector kernel `w ↦ q outForce(x - w.1)` is integrable. -/
lemma xt_int_vec {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d q : ℝ} (hε : 0 < ε)
    (hd : 0 < d) (μ : Measure Phase) [IsProbabilityMeasure μ] (x : Pos) :
    Integrable (fun w : Phase => q • outForce χ ζ ε d (x - w.1)) μ := by
  have hm : Measurable (fun w : Phase => q • outForce χ ζ ε d (x - w.1)) :=
    ((xt_out_meas hχ hζ hε d).comp (measurable_const.sub measurable_fst)).const_smul q
  refine Integrable.mono' (integrable_const (‖q‖ * (16 / d ^ 2))) hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (xt_out_le hχ hζ hε hd _).2 (norm_nonneg _)

/-- Measurability of the centred kernel in `z`. -/
lemma xt_cen_meas {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d q : ℝ} (hε : 0 < ε)
    (μ : Measure Phase) (x : Pos) : Measurable (fun z : Phase => xt_cen χ ζ ε d q μ x z) := by
  unfold xt_cen
  exact (((xt_out_meas hχ hζ hε d).comp (measurable_const.sub measurable_fst)).const_smul q).sub
    measurable_const

/-- The centred kernel has zero mean under `μ`. -/
lemma xt_cen_integral {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d q : ℝ}
    (hε : 0 < ε) (hd : 0 < d) (μ : Measure Phase) [IsProbabilityMeasure μ] (x : Pos) :
    ∫ z : Phase, xt_cen χ ζ ε d q μ x z ∂μ = 0 := by
  unfold xt_cen
  rw [integral_sub (xt_int_vec hχ hζ hε hd μ x) (integrable_const _), integral_const,
    probReal_univ, one_smul, sub_self]

/-- Each coordinate of the centred kernel has zero mean. -/
lemma xt_cen_coord {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d q : ℝ}
    (hε : 0 < ε) (hd : 0 < d) (μ : Measure Phase) [IsProbabilityMeasure μ] (x : Pos) (j : Fin 3) :
    ∫ z : Phase, (xt_cen χ ζ ε d q μ x z).ofLp j ∂μ = 0 := by
  have hG : Integrable (fun z : Phase => xt_cen χ ζ ε d q μ x z) μ := by
    unfold xt_cen
    exact (xt_int_vec hχ hζ hε hd μ x).sub (integrable_const _)
  have hc := ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj j) hG
  have h0 : ∫ z : Phase, xt_cen χ ζ ε d q μ x z ∂μ = 0 := xt_cen_integral hχ hζ hε hd μ x
  rw [h0, map_zero] at hc
  simpa using hc

/-- Pointwise bound `‖xt_cen‖ ≤ 32 q / d²`. -/
lemma xt_cen_bound {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d q : ℝ} (hε : 0 < ε)
    (hd : 0 < d) (hq : 0 ≤ q) (μ : Measure Phase) [IsProbabilityMeasure μ] (x : Pos) (z : Phase) :
    ‖xt_cen χ ζ ε d q μ x z‖ ≤ 32 * q / d ^ 2 := by
  have hA : ‖q • outForce χ ζ ε d (x - z.1)‖ ≤ q * (16 / d ^ 2) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hq]
    exact mul_le_mul_of_nonneg_left (xt_out_le hχ hζ hε hd _).2 hq
  have hB : ‖∫ w : Phase, q • outForce χ ζ ε d (x - w.1) ∂μ‖ ≤ q * (16 / d ^ 2) := by
    refine xt_vec_mass (μ := μ) (g := fun w : Phase => q • outForce χ ζ ε d (x - w.1))
      (fun w => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hq]
    exact mul_le_mul_of_nonneg_left (xt_out_le hχ hζ hε hd _).2 hq
  unfold xt_cen
  have := norm_sub_le (q • outForce χ ζ ε d (x - z.1))
    (∫ w : Phase, q • outForce χ ζ ε d (x - w.1) ∂μ)
  have h3 : q * (16 / d ^ 2) + q * (16 / d ^ 2) = 32 * q / d ^ 2 := by ring
  linarith

/-- The position marginal of `‖outForce‖` under `μ` (at most `rb·3|B₁| + 1`). -/
lemma xt_abs_mass {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d : ℝ}
    (hε : 0 < ε) (hd : 0 < d) (x : Pos) :
    ∫ w : Phase, ‖outForce χ ζ ε d (x - w.1)‖ ∂(RepulsiveChaos.markLaw f t) ≤
      RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1 := by
  have hnO : Measurable (fun v : Pos => ‖outForce χ ζ ε d v‖) := (xt_out_meas hχ hζ hε d).norm
  have hOB : ∀ v : Pos, ‖‖outForce χ ζ ε d v‖‖ ≤ 16 / d ^ 2 := by
    intro v
    rw [norm_norm]
    exact (xt_out_le hχ hζ hε hd v).2
  have hρnn := fun y : Pos => RepulsiveChaos.spatial_nonneg hf.toRepulsive ht y
  have hρle := fun y : Pos => RepulsiveChaos.spatial_le hf.toRepulsive ht y
  have hρint := RepulsiveChaos.spatial_integrable hf.toRepulsive ht
  have hρ1 := RepulsiveChaos.spatial_integral hf.toRepulsive ht
  have hrb : 0 ≤ RepulsiveChaos.rhoBound Cf cf := RepulsiveChaos.rhoBound_nonneg hf.C_pos.le
  have h := xt_marg hf ht x hnO hOB
  beta_reduce at h
  rw [h]
  have hint1 : Integrable (fun y : Pos => (if ‖x - y‖ ≤ 1 then (‖x - y‖ ^ 2)⁻¹ else 0)) :=
    (RepulsiveChaos.integrable_inv_sq_ball 1).comp_sub_left x
  have hψint : ∫ y : Pos, (if ‖x - y‖ ≤ 1 then (‖x - y‖ ^ 2)⁻¹ else 0) =
      3 * RepulsiveChaos.ballVol := by
    have hs : ∫ y : Pos, (if ‖x - y‖ ≤ 1 then (‖x - y‖ ^ 2)⁻¹ else 0) =
        ∫ y : Pos, (if ‖y‖ ≤ 1 then (‖y‖ ^ 2)⁻¹ else 0) :=
      integral_sub_left_eq_self (μ := volume)
        (fun y : Pos => if ‖y‖ ≤ 1 then (‖y‖ ^ 2)⁻¹ else 0) x
    rw [hs, RepulsiveChaos.integral_inv_sq_ball zero_le_one]
    ring
  have hint2 : Integrable (fun y : Pos =>
      RepulsiveChaos.rhoBound Cf cf * (if ‖x - y‖ ≤ 1 then (‖x - y‖ ^ 2)⁻¹ else 0) +
        CoulombCutoff.spatialDensity f t y) :=
    (hint1.const_mul _).add hρint
  have hval : ∫ y : Pos, (RepulsiveChaos.rhoBound Cf cf *
      (if ‖x - y‖ ≤ 1 then (‖x - y‖ ^ 2)⁻¹ else 0) + CoulombCutoff.spatialDensity f t y) =
      RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1 := by
    rw [integral_add (hint1.const_mul _) hρint, integral_const_mul, hψint, hρ1]
  rw [← hval]
  refine integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun y => mul_nonneg (hρnn y) (norm_nonneg _)) hint2
    (Filter.Eventually.of_forall fun y => ?_)
  have hψ0 : 0 ≤ (if ‖x - y‖ ≤ 1 then (‖x - y‖ ^ 2)⁻¹ else 0) := by
    split_ifs <;> positivity
  calc CoulombCutoff.spatialDensity f t y * ‖outForce χ ζ ε d (x - y)‖
      ≤ CoulombCutoff.spatialDensity f t y *
          ((if ‖x - y‖ ≤ 1 then (‖x - y‖ ^ 2)⁻¹ else 0) + 1) :=
        mul_le_mul_of_nonneg_left (xt_out_norm_psi hχ hζ hε hd (x - y)) (hρnn y)
    _ = CoulombCutoff.spatialDensity f t y * (if ‖x - y‖ ≤ 1 then (‖x - y‖ ^ 2)⁻¹ else 0) +
          CoulombCutoff.spatialDensity f t y := by ring
    _ ≤ RepulsiveChaos.rhoBound Cf cf * (if ‖x - y‖ ≤ 1 then (‖x - y‖ ^ 2)⁻¹ else 0) +
          CoulombCutoff.spatialDensity f t y := by
        have := mul_le_mul_of_nonneg_right (hρle y) hψ0
        linarith

/-- The second moment of the position marginal: `∫ ‖outForce(x - w)‖² dμ ≤ rb·3|B₁|·4/d`. -/
lemma xt_sq_mass {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d : ℝ}
    (hε : 0 < ε) (hd : 0 < d) (x : Pos) :
    ∫ w : Phase, ‖outForce χ ζ ε d (x - w.1)‖ ^ 2 ∂(RepulsiveChaos.markLaw f t) ≤
      RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol * (d / 4)⁻¹) := by
  have hgm2 : Measurable (fun v : Pos => ‖outForce χ ζ ε d v‖ ^ 2) :=
    ((xt_out_meas hχ hζ hε d).norm).pow_const 2
  have hgB2 : ∀ v : Pos, ‖‖outForce χ ζ ε d v‖ ^ 2‖ ≤ (16 / d ^ 2) ^ 2 := by
    intro v
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (xt_out_le hχ hζ hε hd v).2 2
  have hρnn := fun y : Pos => RepulsiveChaos.spatial_nonneg hf.toRepulsive ht y
  have hρle := fun y : Pos => RepulsiveChaos.spatial_le hf.toRepulsive ht y
  have hrb : 0 ≤ RepulsiveChaos.rhoBound Cf cf := RepulsiveChaos.rhoBound_nonneg hf.C_pos.le
  have h := xt_marg hf ht x hgm2 hgB2
  beta_reduce at h
  rw [h]
  have hint4 : Integrable (fun y : Pos =>
      RepulsiveChaos.rhoBound Cf cf * (if d / 4 < ‖x - y‖ then (‖x - y‖ ^ 4)⁻¹ else 0)) :=
    ((RepulsiveChaos.integrable_inv_fourth_tail (r := d / 4) (by positivity)).comp_sub_left
      x).const_mul _
  have hs4 : ∫ y : Pos, (if d / 4 < ‖x - y‖ then (‖x - y‖ ^ 4)⁻¹ else 0) =
      ∫ z : Pos, (if d / 4 < ‖z‖ then (‖z‖ ^ 4)⁻¹ else 0) :=
    integral_sub_left_eq_self (μ := volume)
      (fun z : Pos => if d / 4 < ‖z‖ then (‖z‖ ^ 4)⁻¹ else 0) x
  have hval : ∫ y : Pos, RepulsiveChaos.rhoBound Cf cf *
      (if d / 4 < ‖x - y‖ then (‖x - y‖ ^ 4)⁻¹ else 0) =
      RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol * (d / 4)⁻¹) := by
    rw [integral_const_mul, hs4, RepulsiveChaos.integral_inv_fourth_tail (by positivity)]
  have hpt : ∀ y : Pos, CoulombCutoff.spatialDensity f t y * ‖outForce χ ζ ε d (x - y)‖ ^ 2 ≤
      RepulsiveChaos.rhoBound Cf cf * (if d / 4 < ‖x - y‖ then (‖x - y‖ ^ 4)⁻¹ else 0) := by
    intro y
    exact mul_le_mul (hρle y) (xt_out_norm_sq_psi hχ hζ hε hd (x - y)) (sq_nonneg _) hrb
  rw [← hval]
  exact integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun y => mul_nonneg (hρnn y) (sq_nonneg _)) hint4
    (Filter.Eventually.of_forall hpt)

/-- Integrability of `w ↦ ‖outForce(x - w)‖²` under a probability measure. -/
lemma xt_int_sq {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d : ℝ} (hε : 0 < ε)
    (hd : 0 < d) (μ : Measure Phase) [IsProbabilityMeasure μ] (x : Pos) :
    Integrable (fun w : Phase => ‖outForce χ ζ ε d (x - w.1)‖ ^ 2) μ := by
  refine Integrable.mono' (integrable_const ((16 / d ^ 2) ^ 2)) ?_
    (Filter.Eventually.of_forall fun w => ?_)
  · have hm : Measurable (fun w : Phase => ‖outForce χ ζ ε d (x - w.1)‖ ^ 2) :=
      ((xt_out_meas hχ hζ hε d).comp (measurable_const.sub measurable_fst)).norm.pow_const 2
    exact hm.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (xt_out_le hχ hζ hε hd _).2 2

/-- Variance of the centred kernel: `∫ ‖xt_cen‖² dμ ≤ (24 rb|B₁| + 2 C1²) q²/d`. -/
lemma xt_cen_var {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d q : ℝ}
    (hε : 0 < ε) (hd : 0 < d) (hd1 : d ≤ 1) (hq : 0 ≤ q) (x : Pos) :
    ∫ z : Phase, ‖xt_cen χ ζ ε d q (RepulsiveChaos.markLaw f t) x z‖ ^ 2
        ∂(RepulsiveChaos.markLaw f t) ≤
      (24 * RepulsiveChaos.rhoBound Cf cf * RepulsiveChaos.ballVol +
        2 * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1) ^ 2) * q ^ 2 / d := by
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw f t) :=
    (RepulsiveChaos.markLaw_facts hf.toRepulsive t ht).1
  have hrb : 0 ≤ RepulsiveChaos.rhoBound Cf cf := RepulsiveChaos.rhoBound_nonneg hf.C_pos.le
  have hBv : 0 ≤ RepulsiveChaos.ballVol := by
    unfold RepulsiveChaos.ballVol
    exact measureReal_nonneg
  set C1 := RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1 with hC1def
  -- the mean term `M` satisfies `‖M‖ ≤ q C1`
  have hM : ‖∫ w : Phase, q • outForce χ ζ ε d (x - w.1) ∂(RepulsiveChaos.markLaw f t)‖ ≤ q * C1 := by
    have h1 : ‖∫ w : Phase, q • outForce χ ζ ε d (x - w.1) ∂(RepulsiveChaos.markLaw f t)‖ ≤
        ∫ w : Phase, ‖q • outForce χ ζ ε d (x - w.1)‖ ∂(RepulsiveChaos.markLaw f t) :=
      norm_integral_le_integral_norm _
    have h2 : ∫ w : Phase, ‖q • outForce χ ζ ε d (x - w.1)‖ ∂(RepulsiveChaos.markLaw f t) =
        q * ∫ w : Phase, ‖outForce χ ζ ε d (x - w.1)‖ ∂(RepulsiveChaos.markLaw f t) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      simp only
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hq]
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (xt_abs_mass hf ht hχ hζ hε hd x) hq)
  -- pointwise `‖xt_cen‖² ≤ 2 q² ‖outForce‖² + 2 ‖M‖²`
  have hpt : ∀ z : Phase, ‖xt_cen χ ζ ε d q (RepulsiveChaos.markLaw f t) x z‖ ^ 2 ≤
      2 * (q ^ 2 * ‖outForce χ ζ ε d (x - z.1)‖ ^ 2) +
        2 * ‖∫ w : Phase, q • outForce χ ζ ε d (x - w.1) ∂(RepulsiveChaos.markLaw f t)‖ ^ 2 := by
    intro z
    unfold xt_cen
    generalize (∫ w : Phase, q • outForce χ ζ ε d (x - w.1) ∂(RepulsiveChaos.markLaw f t)) = M
    have h1 := norm_sub_le (q • outForce χ ζ ε d (x - z.1)) M
    have h2 : ‖q • outForce χ ζ ε d (x - z.1) - M‖ ^ 2 ≤
        (‖q • outForce χ ζ ε d (x - z.1)‖ + ‖M‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : ‖q • outForce χ ζ ε d (x - z.1)‖ ^ 2 = q ^ 2 * ‖outForce χ ζ ε d (x - z.1)‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hq, mul_pow]
    nlinarith [h2, h3, sq_nonneg (‖q • outForce χ ζ ε d (x - z.1)‖ - ‖M‖)]
  have hint3 : Integrable (fun z : Phase =>
      2 * (q ^ 2 * ‖outForce χ ζ ε d (x - z.1)‖ ^ 2) +
        2 * ‖∫ w : Phase, q • outForce χ ζ ε d (x - w.1) ∂(RepulsiveChaos.markLaw f t)‖ ^ 2)
      (RepulsiveChaos.markLaw f t) :=
    ((xt_int_sq hχ hζ hε hd (RepulsiveChaos.markLaw f t) x).const_mul (q ^ 2)).const_mul 2 |>.add
      (integrable_const _)
  have hA1 : ∫ z : Phase, ‖xt_cen χ ζ ε d q (RepulsiveChaos.markLaw f t) x z‖ ^ 2
      ∂(RepulsiveChaos.markLaw f t) ≤
      ∫ z : Phase, (2 * (q ^ 2 * ‖outForce χ ζ ε d (x - z.1)‖ ^ 2) +
        2 * ‖∫ w : Phase, q • outForce χ ζ ε d (x - w.1) ∂(RepulsiveChaos.markLaw f t)‖ ^ 2)
        ∂(RepulsiveChaos.markLaw f t) :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) hint3
      (Filter.Eventually.of_forall hpt)
  have hA2 : ∫ z : Phase, (2 * (q ^ 2 * ‖outForce χ ζ ε d (x - z.1)‖ ^ 2) +
        2 * ‖∫ w : Phase, q • outForce χ ζ ε d (x - w.1) ∂(RepulsiveChaos.markLaw f t)‖ ^ 2)
      ∂(RepulsiveChaos.markLaw f t) =
      2 * q ^ 2 * ∫ z : Phase, ‖outForce χ ζ ε d (x - z.1)‖ ^ 2 ∂(RepulsiveChaos.markLaw f t) +
        2 * ‖∫ w : Phase, q • outForce χ ζ ε d (x - w.1) ∂(RepulsiveChaos.markLaw f t)‖ ^ 2 := by
    rw [integral_add ((xt_int_sq hχ hζ hε hd (RepulsiveChaos.markLaw f t) x).const_mul (q ^ 2) |>.const_mul 2)
      (integrable_const _), integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_const_mul]
    ring
  have hI2 := xt_sq_mass hf ht hχ hζ hε hd x
  have hMsq : ‖∫ w : Phase, q • outForce χ ζ ε d (x - w.1) ∂(RepulsiveChaos.markLaw f t)‖ ^ 2 ≤
      (q * C1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hM 2
  have hmain : 2 * q ^ 2 * ∫ z : Phase, ‖outForce χ ζ ε d (x - z.1)‖ ^ 2
      ∂(RepulsiveChaos.markLaw f t) ≤
      2 * q ^ 2 * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol * (d / 4)⁻¹)) :=
    mul_le_mul_of_nonneg_left hI2 (by positivity)
  have hm2' : 2 * ‖∫ w : Phase, q • outForce χ ζ ε d (x - w.1) ∂(RepulsiveChaos.markLaw f t)‖ ^ 2 ≤
      2 * (q * C1) ^ 2 := mul_le_mul_of_nonneg_left hMsq (by norm_num)
  have hval2 : 2 * q ^ 2 * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol * (d / 4)⁻¹)) =
      24 * RepulsiveChaos.rhoBound Cf cf * RepulsiveChaos.ballVol * q ^ 2 / d := by
    rw [inv_div]
    ring
  have hbd : 2 * (q * C1) ^ 2 ≤ 2 * C1 ^ 2 * q ^ 2 / d := by
    rw [le_div_iff₀ hd]
    nlinarith [mul_nonneg (sq_nonneg (q * C1)) (sub_nonneg.mpr hd1)]
  have hval3 : (24 * RepulsiveChaos.rhoBound Cf cf * RepulsiveChaos.ballVol +
      2 * C1 ^ 2) * q ^ 2 / d =
      24 * RepulsiveChaos.rhoBound Cf cf * RepulsiveChaos.ballVol * q ^ 2 / d +
      2 * C1 ^ 2 * q ^ 2 / d := by
    ring
  linarith

/-- The row threshold of the Bernstein inequality for `n` fibre labels, variance `V`, bound `b`. -/
noncomputable def xt_thr (n : ℕ) (V b t : ℝ) : ℝ :=
  Real.sqrt 3 * (Real.sqrt (2 * ((n : ℝ) * V) * t) + 2 / 3 * b * t)

/-- Fibre event of one row: the centred sum over the other labels of `S` exceeds the threshold
with probability at most `6 exp(-t)`. -/
lemma xt_row_fibre {n : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ] (Y : Pos → Phase → Pos)
    (hYm : ∀ x, Measurable (Y x)) (hYi : ∀ x, Integrable (Y x) μ) (hYc : ∀ x, ∫ z, Y x z ∂μ = 0)
    {b V : ℝ} (hb : 0 < b) (hV : 0 ≤ V) (hYb : ∀ x z, ‖Y x z‖ ≤ b)
    (hYv : ∀ x, ∫ z, ‖Y x z‖ ^ 2 ∂μ ≤ V) {t : ℝ} (ht : 0 ≤ t)
    (S : Finset (Fin n)) (x : Pos) :
    Measure.pi (fun _ : Fin n => μ)
        {ω | xt_thr n V b t ≤ ‖∑ k ∈ S, Y x (ω k)‖} ≤ ENNReal.ofReal (6 * Real.exp (-t)) := by
  have hcent : ∀ j : Fin 3, ∫ z, (Y x z).ofLp j ∂μ = 0 := by
    intro j
    have hc := ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj j) (hYi x)
    rw [hYc x, map_zero] at hc
    simpa using hc
  have hbd : ∀ (z : Phase) (j : Fin 3), |(Y x z).ofLp j| ≤ b := by
    intro z j
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ _).trans (hYb x z)
  unfold xt_thr
  exact RepulsiveChaos.fibre_signed_vector μ (Y x) (hYm x) S hb hV hcent hbd (hYv x) t ht

/-- Good event for the generic centred row kernel `Y`: outside a set of mass
`∑_i 6 exp(-t)`, every centred row sum over `S` is below the Bernstein threshold. -/
theorem xt_row_generic {n : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ]
    (Y : Pos → Phase → Pos) (hYj : Measurable (fun p : Pos × Phase => Y p.1 p.2))
    (hYm : ∀ x, Measurable (Y x)) (hYi : ∀ x, Integrable (Y x) μ)
    (hYc : ∀ x, ∫ z, Y x z ∂μ = 0) {b V : ℝ} (hb : 0 < b) (hV : 0 ≤ V)
    (hYb : ∀ x z, ‖Y x z‖ ≤ b) (hYv : ∀ x, ∫ z, ‖Y x z‖ ^ 2 ∂μ ≤ V) {t : ℝ} (ht : 0 ≤ t)
    (S : Finset (Fin (n + 1))) :
    ∃ G : Set (Fin (n + 1) → Phase), MeasurableSet G ∧
      Measure.pi (fun _ : Fin (n + 1) => μ) Gᶜ ≤
        ∑ _i : Fin (n + 1), ENNReal.ofReal (6 * Real.exp (-t)) ∧
      ∀ Z ∈ G, ∀ i, ‖∑ j ∈ S.filter (fun j => j ≠ i), Y (Z i).1 (Z j)‖ < xt_thr n V b t := by
  set rowSet : Fin (n + 1) → Set (Phase × (Fin n → Phase)) := fun i =>
    {p | xt_thr n V b t ≤ ‖∑ k ∈ Finset.univ.filter (fun k => i.succAbove k ∈ S), Y p.1.1 (p.2 k)‖}
    with hrowSet
  have hrowm : ∀ i, MeasurableSet (rowSet i) := by
    intro i
    show MeasurableSet {p : Phase × (Fin n → Phase) |
      xt_thr n V b t ≤ ‖∑ k ∈ Finset.univ.filter (fun k => i.succAbove k ∈ S), Y p.1.1 (p.2 k)‖}
    apply measurableSet_le measurable_const
    apply Measurable.norm
    apply Finset.measurable_sum
    intro k _
    exact hYj.comp ((((measurable_fst.comp measurable_fst)).prodMk
      ((measurable_pi_apply k).comp measurable_snd)))
  have hfib : ∀ i : Fin (n + 1), ∀ x : Phase,
      Measure.pi (fun _ : Fin n => μ) (Prod.mk x ⁻¹' rowSet i) ≤
        ENNReal.ofReal (6 * Real.exp (-t)) := by
    intro i x
    exact xt_row_fibre μ Y hYm hYi hYc hb hV hYb hYv ht _ x.1
  have hB : ∀ i : Fin (n + 1), Measure.pi (fun _ : Fin (n + 1) => μ)
      {Z : Fin (n + 1) → Phase | xt_thr n V b t ≤ ‖∑ j ∈ S.filter (fun j => j ≠ i), Y (Z i).1 (Z j)‖}
      ≤ ENNReal.ofReal (6 * Real.exp (-t)) := by
    intro i
    have key := RepulsiveChaos.pi_fibre_le μ i (rowSet i) (hrowm i) _ (hfib i)
    have hset : {Z : Fin (n + 1) → Phase |
        xt_thr n V b t ≤ ‖∑ j ∈ S.filter (fun j => j ≠ i), Y (Z i).1 (Z j)‖} =
        {Z | (Z i, fun k => Z (i.succAbove k)) ∈ rowSet i} := by
      ext Z
      simp only [Set.mem_setOf_eq, hrowSet]
      rw [RepulsiveChaos.sum_filter_ne_eq, Finset.sum_filter]
    rw [hset]
    exact key
  have hBm : ∀ i : Fin (n + 1), MeasurableSet
      {Z : Fin (n + 1) → Phase |
        xt_thr n V b t ≤ ‖∑ j ∈ S.filter (fun j => j ≠ i), Y (Z i).1 (Z j)‖} := by
    intro i
    apply measurableSet_le measurable_const
    apply Measurable.norm
    apply Finset.measurable_sum
    intro j _
    exact hYj.comp (((measurable_fst.comp (measurable_pi_apply i))).prodMk (measurable_pi_apply j))
  refine ⟨⋂ i, {Z : Fin (n + 1) → Phase |
      xt_thr n V b t ≤ ‖∑ j ∈ S.filter (fun j => j ≠ i), Y (Z i).1 (Z j)‖}ᶜ,
    MeasurableSet.iInter fun i => (hBm i).compl, ?_, ?_⟩
  · rw [Set.compl_iInter]
    simp only [compl_compl]
    calc Measure.pi (fun _ : Fin (n + 1) => μ)
          (⋃ i, {Z : Fin (n + 1) → Phase |
            xt_thr n V b t ≤ ‖∑ j ∈ S.filter (fun j => j ≠ i), Y (Z i).1 (Z j)‖})
        ≤ ∑ i, Measure.pi (fun _ : Fin (n + 1) => μ)
            {Z : Fin (n + 1) → Phase |
              xt_thr n V b t ≤ ‖∑ j ∈ S.filter (fun j => j ≠ i), Y (Z i).1 (Z j)‖} :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ _i : Fin (n + 1), ENNReal.ofReal (6 * Real.exp (-t)) :=
          Finset.sum_le_sum fun i _ => hB i
  · intro Z hZ i
    have h := Set.mem_iInter.1 hZ i
    exact not_le.mp h

/-- Measurability of `x ↦ ∫ F(x, w) dμ(w)` for jointly measurable `F`. -/
lemma xt_meas_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (μ : Measure Phase)
    [SFinite μ] {F : Pos × Phase → E} (hF : Measurable F) :
    Measurable (fun x : Pos => ∫ w : Phase, F (x, w) ∂μ) :=
  ((show StronglyMeasurable (Function.uncurry (fun (x : Pos) (w : Phase) => F (x, w))) from
    hF.stronglyMeasurable).integral_prod_right (ν := μ)).measurable

/-- Joint measurability of the centred kernel. -/
lemma xt_cen_joint {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d q : ℝ} (hε : 0 < ε)
    (μ : Measure Phase) [SFinite μ] :
    Measurable (fun p : Pos × Phase => xt_cen χ ζ ε d q μ p.1 p.2) := by
  have hF : Measurable (fun p : Pos × Phase => q • outForce χ ζ ε d (p.1 - p.2.1)) :=
    ((xt_out_meas hχ hζ hε d).comp (measurable_fst.sub (measurable_fst.comp measurable_snd))).const_smul q
  have hM : Measurable (fun x : Pos => ∫ w : Phase, q • outForce χ ζ ε d (x - w.1) ∂μ) :=
    xt_meas_integral μ (F := fun p : Pos × Phase => q • outForce χ ζ ε d (p.1 - p.2.1)) hF
  unfold xt_cen
  exact hF.sub (hM.comp measurable_fst)

/-- The absolute-row kernel: `(q ‖outForce(x - z)‖ - mean) • u`, a centred `Pos`-valued kernel
whose coordinates carry the centred scalar `q ‖outForce‖`. -/
noncomputable def xt_abs (χ ζ : ℝ → ℝ) (ε d q : ℝ) (μ : Measure Phase) (u : Pos) (x : Pos)
    (z : Phase) : Pos :=
  (q * ‖outForce χ ζ ε d (x - z.1)‖ - ∫ w : Phase, q * ‖outForce χ ζ ε d (x - w.1)‖ ∂μ) • u

/-- Joint measurability of the absolute-row kernel. -/
lemma xt_abs_joint {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d q : ℝ} (hε : 0 < ε)
    (μ : Measure Phase) [SFinite μ] (u : Pos) :
    Measurable (fun p : Pos × Phase => xt_abs χ ζ ε d q μ u p.1 p.2) := by
  have hF : Measurable (fun p : Pos × Phase => q * ‖outForce χ ζ ε d (p.1 - p.2.1)‖) :=
    (((xt_out_meas hχ hζ hε d).comp (measurable_fst.sub (measurable_fst.comp measurable_snd))).norm).const_mul q
  have hM : Measurable (fun x : Pos => ∫ w : Phase, q * ‖outForce χ ζ ε d (x - w.1)‖ ∂μ) :=
    xt_meas_integral μ (F := fun p : Pos × Phase => q * ‖outForce χ ζ ε d (p.1 - p.2.1)‖) hF
  unfold xt_abs
  exact (hF.sub (hM.comp measurable_fst)).smul_const u

/-- The unit vector `u = e₀` of `Pos`. -/
noncomputable def xt_unit : Pos := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

lemma xt_unit_norm : ‖xt_unit‖ = 1 := by
  unfold xt_unit
  rw [PiLp.norm_single, norm_one]

/-- The absolute-row kernel is integrable. -/
lemma xt_abs_int {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d q : ℝ} (hε : 0 < ε)
    (hd : 0 < d) (μ : Measure Phase) [IsProbabilityMeasure μ] (x : Pos) :
    Integrable (fun z : Phase => xt_abs χ ζ ε d q μ xt_unit x z) μ := by
  unfold xt_abs
  have h1 : Integrable (fun w : Phase => q * ‖outForce χ ζ ε d (x - w.1)‖) μ :=
    (xt_int_out_norm hχ hζ hε hd μ x).const_mul q
  exact ((h1.sub (integrable_const _))).smul_const xt_unit

/-- The absolute-row kernel is centred. -/
lemma xt_abs_centred {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d q : ℝ} (hε : 0 < ε)
    (hd : 0 < d) (μ : Measure Phase) [IsProbabilityMeasure μ] (x : Pos) :
    ∫ z : Phase, xt_abs χ ζ ε d q μ xt_unit x z ∂μ = 0 := by
  unfold xt_abs
  have h1 : Integrable (fun w : Phase => q * ‖outForce χ ζ ε d (x - w.1)‖) μ :=
    (xt_int_out_norm hχ hζ hε hd μ x).const_mul q
  rw [integral_smul_const, integral_sub h1 (integrable_const _), integral_const, probReal_univ,
    one_smul, sub_self, zero_smul]

/-- Pointwise bound of the absolute-row kernel, with the bound `(16 + C1) q/d²`. -/
lemma xt_abs_bound {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d q : ℝ}
    (hε : 0 < ε) (hd : 0 < d) (hd1 : d ≤ 1) (hq : 0 ≤ q) (x : Pos) (z : Phase) :
    ‖xt_abs χ ζ ε d q (RepulsiveChaos.markLaw f t) xt_unit x z‖ ≤
      (16 + (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1)) * q / d ^ 2 := by
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw f t) :=
    (RepulsiveChaos.markLaw_facts hf.toRepulsive t ht).1
  set μ := RepulsiveChaos.markLaw f t with hμ
  set C1 := RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1 with hC1def
  have hrb : 0 ≤ RepulsiveChaos.rhoBound Cf cf := RepulsiveChaos.rhoBound_nonneg hf.C_pos.le
  have hBv : 0 ≤ RepulsiveChaos.ballVol := by
    unfold RepulsiveChaos.ballVol
    exact measureReal_nonneg
  have hC1nn : 0 ≤ C1 := by
    have := mul_nonneg hrb (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hBv)
    rw [hC1def]
    linarith
  have hd2 : d ^ 2 ≤ 1 := by nlinarith
  have hA0 : 0 ≤ q * ‖outForce χ ζ ε d (x - z.1)‖ := mul_nonneg hq (norm_nonneg _)
  have hA1 : q * ‖outForce χ ζ ε d (x - z.1)‖ ≤ q * (16 / d ^ 2) :=
    mul_le_mul_of_nonneg_left (xt_out_le hχ hζ hε hd _).2 hq
  have hM0 : 0 ≤ ∫ w : Phase, q * ‖outForce χ ζ ε d (x - w.1)‖ ∂μ :=
    integral_nonneg fun w => mul_nonneg hq (norm_nonneg _)
  have hM1 : ∫ w : Phase, q * ‖outForce χ ζ ε d (x - w.1)‖ ∂μ ≤ q * C1 := by
    have h2 : ∫ w : Phase, q * ‖outForce χ ζ ε d (x - w.1)‖ ∂μ =
        q * ∫ w : Phase, ‖outForce χ ζ ε d (x - w.1)‖ ∂μ := integral_const_mul _ _
    rw [h2]
    exact mul_le_mul_of_nonneg_left (xt_abs_mass hf ht hχ hζ hε hd x) hq
  unfold xt_abs
  rw [norm_smul, xt_unit_norm, mul_one, Real.norm_eq_abs, abs_le]
  have hq1 : q * C1 ≤ q * C1 / d ^ 2 := by
    rw [le_div_iff₀ (pow_pos hd 2)]
    nlinarith [mul_nonneg (mul_nonneg hq hC1nn) (sub_nonneg.mpr hd2)]
  have hq2 : q * (16 / d ^ 2) = 16 * q / d ^ 2 := by ring
  have hq3 : (16 + C1) * q / d ^ 2 = 16 * q / d ^ 2 + C1 * q / d ^ 2 := by ring
  have hq4 : C1 * q / d ^ 2 = q * C1 / d ^ 2 := by ring
  constructor <;> linarith

/-- Variance of the absolute-row kernel: `∫ ‖xt_abs‖² dμ ≤ (24 rb|B₁| + 2 C1²) q²/d`. -/
lemma xt_abs_var {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d q : ℝ}
    (hε : 0 < ε) (hd : 0 < d) (hd1 : d ≤ 1) (hq : 0 ≤ q) (x : Pos) :
    ∫ z : Phase, ‖xt_abs χ ζ ε d q (RepulsiveChaos.markLaw f t) xt_unit x z‖ ^ 2
        ∂(RepulsiveChaos.markLaw f t) ≤
      (24 * RepulsiveChaos.rhoBound Cf cf * RepulsiveChaos.ballVol +
        2 * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1) ^ 2) * q ^ 2 / d := by
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw f t) :=
    (RepulsiveChaos.markLaw_facts hf.toRepulsive t ht).1
  set μ := RepulsiveChaos.markLaw f t with hμ
  set C1 := RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1 with hC1def
  have hM1 : ∫ w : Phase, q * ‖outForce χ ζ ε d (x - w.1)‖ ∂μ ≤ q * C1 := by
    have h2 : ∫ w : Phase, q * ‖outForce χ ζ ε d (x - w.1)‖ ∂μ =
        q * ∫ w : Phase, ‖outForce χ ζ ε d (x - w.1)‖ ∂μ := integral_const_mul _ _
    rw [h2]
    exact mul_le_mul_of_nonneg_left (xt_abs_mass hf ht hχ hζ hε hd x) hq
  have hpt : ∀ z : Phase, ‖xt_abs χ ζ ε d q μ xt_unit x z‖ ^ 2 ≤
      2 * ((q * ‖outForce χ ζ ε d (x - z.1)‖) ^ 2) +
        2 * (∫ w : Phase, q * ‖outForce χ ζ ε d (x - w.1)‖ ∂μ) ^ 2 := by
    intro z
    unfold xt_abs
    generalize (∫ w : Phase, q * ‖outForce χ ζ ε d (x - w.1)‖ ∂μ) = M
    rw [norm_smul, xt_unit_norm, mul_one, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (q * ‖outForce χ ζ ε d (x - z.1)‖ + M)]
  have hint3 : Integrable (fun z : Phase =>
      2 * ((q * ‖outForce χ ζ ε d (x - z.1)‖) ^ 2) +
        2 * (∫ w : Phase, q * ‖outForce χ ζ ε d (x - w.1)‖ ∂μ) ^ 2) μ := by
    have hsq : Integrable (fun w : Phase => (q * ‖outForce χ ζ ε d (x - w.1)‖) ^ 2) μ := by
      have := (xt_int_sq hχ hζ hε hd μ x).const_mul (q ^ 2)
      refine this.congr (Filter.Eventually.of_forall fun w => ?_)
      simp only
      ring
    exact (hsq.const_mul 2).add (integrable_const _)
  have hA1 : ∫ z : Phase, ‖xt_abs χ ζ ε d q μ xt_unit x z‖ ^ 2 ∂μ ≤
      ∫ z : Phase, (2 * ((q * ‖outForce χ ζ ε d (x - z.1)‖) ^ 2) +
        2 * (∫ w : Phase, q * ‖outForce χ ζ ε d (x - w.1)‖ ∂μ) ^ 2) ∂μ :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) hint3
      (Filter.Eventually.of_forall hpt)
  have hsq2 : Integrable (fun w : Phase => (q * ‖outForce χ ζ ε d (x - w.1)‖) ^ 2) μ := by
    have := (xt_int_sq hχ hζ hε hd μ x).const_mul (q ^ 2)
    refine this.congr (Filter.Eventually.of_forall fun w => ?_)
    simp only
    ring
  have hA2 : ∫ z : Phase, (2 * ((q * ‖outForce χ ζ ε d (x - z.1)‖) ^ 2) +
        2 * (∫ w : Phase, q * ‖outForce χ ζ ε d (x - w.1)‖ ∂μ) ^ 2) ∂μ =
      2 * q ^ 2 * ∫ z : Phase, ‖outForce χ ζ ε d (x - z.1)‖ ^ 2 ∂μ +
        2 * (∫ w : Phase, q * ‖outForce χ ζ ε d (x - w.1)‖ ∂μ) ^ 2 := by
    rw [integral_add (hsq2.const_mul 2) (integrable_const _), integral_const, probReal_univ,
      one_smul, integral_const_mul]
    have : ∫ z : Phase, (q * ‖outForce χ ζ ε d (x - z.1)‖) ^ 2 ∂μ =
        q ^ 2 * ∫ z : Phase, ‖outForce χ ζ ε d (x - z.1)‖ ^ 2 ∂μ := by
      rw [← integral_const_mul]
      congr 1
      funext z
      ring
    rw [this]
    ring
  have hI2 := xt_sq_mass hf ht hχ hζ hε hd x
  have hMsq : (∫ w : Phase, q * ‖outForce χ ζ ε d (x - w.1)‖ ∂μ) ^ 2 ≤ (q * C1) ^ 2 := by
    have hM0 : 0 ≤ ∫ w : Phase, q * ‖outForce χ ζ ε d (x - w.1)‖ ∂μ :=
      integral_nonneg fun w => mul_nonneg hq (norm_nonneg _)
    exact pow_le_pow_left₀ hM0 hM1 2
  have hmain : 2 * q ^ 2 * ∫ z : Phase, ‖outForce χ ζ ε d (x - z.1)‖ ^ 2 ∂μ ≤
      2 * q ^ 2 * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol * (d / 4)⁻¹)) :=
    mul_le_mul_of_nonneg_left hI2 (by positivity)
  have hm2' : 2 * (∫ w : Phase, q * ‖outForce χ ζ ε d (x - w.1)‖ ∂μ) ^ 2 ≤ 2 * (q * C1) ^ 2 :=
    mul_le_mul_of_nonneg_left hMsq (by norm_num)
  have hval2 : 2 * q ^ 2 * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol * (d / 4)⁻¹)) =
      24 * RepulsiveChaos.rhoBound Cf cf * RepulsiveChaos.ballVol * q ^ 2 / d := by
    rw [inv_div]
    ring
  have hbd : 2 * (q * C1) ^ 2 ≤ 2 * C1 ^ 2 * q ^ 2 / d := by
    rw [le_div_iff₀ hd]
    nlinarith [mul_nonneg (sq_nonneg (q * C1)) (sub_nonneg.mpr hd1)]
  have hval3 : (24 * RepulsiveChaos.rhoBound Cf cf * RepulsiveChaos.ballVol +
      2 * C1 ^ 2) * q ^ 2 / d =
      24 * RepulsiveChaos.rhoBound Cf cf * RepulsiveChaos.ballVol * q ^ 2 / d +
      2 * C1 ^ 2 * q ^ 2 / d := by
    ring
  linarith

/-- Real-number form of the threshold bound: with `V = K q²/d`, `b = (32 + C1) q/d²`, `T ≤ T₁ p`,
`N q = 1` and `d³ ≤ p q`, the threshold is at most `(√(2K T₁) + 2/3 (32+C1) T₁) · p q/d²`
(times `√3`). -/
lemma xt_thr_le_real {n N : ℕ} (hnN : (n : ℝ) ≤ N) {K C1 T₁ p q d T : ℝ} (hK : 0 ≤ K)
    (hC1 : 0 ≤ C1) (hT₁ : 0 ≤ T₁) (hp : 0 ≤ p) (hq : 0 ≤ q) (hNq : (N : ℝ) * q = 1) (hd : 0 < d)
    (hdpq : d ^ 3 ≤ p * q) (hT0 : 0 ≤ T) (hT : T ≤ T₁ * p) :
    xt_thr n (K * q ^ 2 / d) ((32 + C1) * q / d ^ 2) T ≤
      Real.sqrt 3 * (Real.sqrt (2 * K * T₁) + 2 / 3 * (32 + C1) * T₁) * (p * q / d ^ 2) := by
  set y := p * q / d ^ 2 with hy
  have hy0 : 0 ≤ y := div_nonneg (mul_nonneg hp hq) (sq_nonneg d)
  have hdy : d ≤ y := by
    rw [hy, le_div_iff₀ (pow_pos hd 2)]
    nlinarith [hdpq]
  have hKT : 0 ≤ 2 * K * T₁ := mul_nonneg (mul_nonneg (by norm_num) hK) hT₁
  have hNV : 2 * ((n : ℝ) * (K * q ^ 2 / d)) * T ≤ 2 * K * q * T / d := by
    have ha : 0 ≤ K * q ^ 2 / d := div_nonneg (mul_nonneg hK (sq_nonneg q)) hd.le
    have h1 : (n : ℝ) * (K * q ^ 2 / d) ≤ (N : ℝ) * (K * q ^ 2 / d) :=
      mul_le_mul_of_nonneg_right hnN ha
    have h2 : (N : ℝ) * (K * q ^ 2 / d) = K * q / d := by
      rw [show (N : ℝ) * (K * q ^ 2 / d) = K * q * ((N : ℝ) * q) / d by ring, hNq]
      ring
    have h3 : 2 * ((n : ℝ) * (K * q ^ 2 / d)) * T ≤ 2 * ((N : ℝ) * (K * q ^ 2 / d)) * T := by
      have := mul_le_mul_of_nonneg_right h1 hT0
      nlinarith [this]
    rw [h2] at h3
    calc _ ≤ _ := h3
      _ = 2 * K * q * T / d := by ring
  have hA : 2 * ((n : ℝ) * (K * q ^ 2 / d)) * T ≤ (Real.sqrt (2 * K * T₁) * y) ^ 2 := by
    have h5a : 2 * K * q * T ≤ 2 * K * T₁ * (p * q) := by
      have := mul_le_mul_of_nonneg_left hT (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hK) hq)
      nlinarith [this]
    have h6 : 2 * K * q * T / d ≤ 2 * K * T₁ * (p * q) / d :=
      div_le_div_of_nonneg_right h5a hd.le
    have h7 : 2 * K * T₁ * (p * q) / d = 2 * K * T₁ * y * d := by
      rw [hy]
      field_simp <;> ring
    have h8 : 2 * K * T₁ * y * d ≤ 2 * K * T₁ * y * y := by
      have hc : 0 ≤ 2 * K * T₁ * y := mul_nonneg hKT hy0
      nlinarith [mul_le_mul_of_nonneg_left hdy hc]
    have h9 : (Real.sqrt (2 * K * T₁) * y) ^ 2 = 2 * K * T₁ * y * y := by
      rw [mul_pow, Real.sq_sqrt hKT]
      ring
    linarith [hNV, h6, h7, h8, h9]
  have hsq : Real.sqrt (2 * ((n : ℝ) * (K * q ^ 2 / d)) * T) ≤ Real.sqrt (2 * K * T₁) * y := by
    have hnn : 0 ≤ Real.sqrt (2 * K * T₁) * y := mul_nonneg (Real.sqrt_nonneg _) hy0
    calc Real.sqrt (2 * ((n : ℝ) * (K * q ^ 2 / d)) * T)
        ≤ Real.sqrt ((Real.sqrt (2 * K * T₁) * y) ^ 2) := Real.sqrt_le_sqrt hA
      _ = Real.sqrt (2 * K * T₁) * y := Real.sqrt_sq hnn
  have hc0 : 0 ≤ (32 + C1) * q / d ^ 2 := div_nonneg (mul_nonneg (by linarith) hq) (sq_nonneg d)
  have hb : 2 / 3 * ((32 + C1) * q / d ^ 2) * T ≤ 2 / 3 * (32 + C1) * T₁ * y := by
    have h1 : (32 + C1) * q / d ^ 2 * T ≤ (32 + C1) * q / d ^ 2 * (T₁ * p) :=
      mul_le_mul_of_nonneg_left hT hc0
    have h2 : (32 + C1) * q / d ^ 2 * (T₁ * p) = (32 + C1) * T₁ * y := by
      rw [hy]
      ring
    nlinarith [h1, h2]
  have hsum : Real.sqrt (2 * ((n : ℝ) * (K * q ^ 2 / d)) * T) +
      2 / 3 * ((32 + C1) * q / d ^ 2) * T ≤
      (Real.sqrt (2 * K * T₁) + 2 / 3 * (32 + C1) * T₁) * y := by
    nlinarith [hsq, hb]
  unfold xt_thr
  calc _ ≤ Real.sqrt 3 * ((Real.sqrt (2 * K * T₁) + 2 / 3 * (32 + C1) * T₁) * y) :=
        mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg 3)
    _ = _ := by ring

/-- The vector marginal identity `∫ g(z - w.1) dμ(w) = ∫ ρ(x) g(z - x) dx` for `Pos`-valued `g`. -/
lemma xt_marg_vec {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (z : Pos) {g : Pos → Pos} (hgm : Measurable g) {B : ℝ}
    (hgB : ∀ v, ‖g v‖ ≤ B) :
    ∫ w : Phase, g (z - w.1) ∂(RepulsiveChaos.markLaw f t) =
      ∫ x : Pos, CoulombCutoff.spatialDensity f t x • g (z - x) := by
  show ∫ w : Phase, g (z - w.1) ∂(RepulsiveChaos.phaseLaw f t) = _
  exact RepulsiveChaos.phaseLaw_mean hf.toRepulsive ht z hgm hgB

end ChaosF.Proofs
