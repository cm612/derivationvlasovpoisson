module

public import ChaosF.Section2.Proofs.ExtKernel

/-! # Part F, Section 2: norms of the centred pair kernel (nodes F-X2, file ExtNorms)

Helper prefix `xt_`.  For a scalar coordinate `e` of the force `outForce`, the centred pair kernel at
time `t` under the mark law `μ = markLaw f t` is
`U(z,z') = q·outForce_e(z.1 - z'.1) - ∫ q·outForce_e(z.1 - w.1) dμ(w)`, centred in the second argument.
Instantaneous estimates `(l,V) = (1, 1/d)`:
* `sup |U| ≤ 32 q / d²`,
* `sup_z ∫ |U(z,·)| dμ ≤ 2 (rb·3|B₁| + 1) q`,
* `sup_z ∫ U(z,·)² dμ ≤ C q² / d`, with `rb` the uniform bound on the spatial density.
-/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal

/-- Scalar coordinate `e` of the centred pair kernel `U(z,z')`, centred in `z'` under `μ`. -/
noncomputable def xt_pairU (χ ζ : ℝ → ℝ) (ε d q : ℝ) (e : Fin 3) (μ : Measure Phase)
    (z z' : Phase) : ℝ :=
  q * outForce χ ζ ε d (z.1 - z'.1) e - ∫ w, q * outForce χ ζ ε d (z.1 - w.1) e ∂μ

/-- A coordinate of a vector is bounded by its norm. -/
lemma xt_coord_le (v : Pos) (e : Fin 3) : |v e| ≤ ‖v‖ := by
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le v e

/-- A probability average of a function bounded by `B` is bounded by `B`. -/
lemma xt_mass_bound {μ : Measure Phase} [IsProbabilityMeasure μ] {g : Phase → ℝ} {B : ℝ}
    (h : ∀ w, ‖g w‖ ≤ B) : ‖∫ w, g w ∂μ‖ ≤ B := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall h)
  simpa using this

/-- Position marginal of the mark law: `∫ g(z - w.1) dμ(w) = ∫ ρ(x) g(z - x) dx`. -/
lemma xt_marg {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (z : Pos) {g : Pos → ℝ} (hgm : Measurable g) {B : ℝ}
    (hgB : ∀ v, ‖g v‖ ≤ B) :
    ∫ w : Phase, g (z - w.1) ∂(RepulsiveChaos.markLaw f t) =
      ∫ x : Pos, CoulombCutoff.spatialDensity f t x * g (z - x) := by
  show ∫ w : Phase, g (z - w.1) ∂(RepulsiveChaos.phaseLaw f t) = _
  have h := RepulsiveChaos.phaseLaw_mean hf.toRepulsive ht z hgm hgB
  simpa only [smul_eq_mul] using h

/-- `‖outForce w‖ ≤ 1_{‖w‖ ≤ 1} ‖w‖⁻² + 1`. -/
lemma xt_out_norm_psi {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d : ℝ}
    (hε : 0 < ε) (hd : 0 < d) (w : Pos) :
    ‖outForce χ ζ ε d w‖ ≤ (if ‖w‖ ≤ 1 then (‖w‖ ^ 2)⁻¹ else 0) + 1 := by
  have h1 := (xt_out_le hχ hζ hε hd w).1
  by_cases hw : ‖w‖ ≤ 1
  · rw [if_pos hw]
    linarith
  · rw [if_neg hw, zero_add]
    have h2 : 1 ≤ ‖w‖ ^ 2 := by nlinarith [not_le.mp hw]
    have h3 : (‖w‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2
    linarith

/-- `‖outForce w‖² ≤ 1_{d/4 < ‖w‖} ‖w‖⁻⁴`. -/
lemma xt_out_norm_sq_psi {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d : ℝ}
    (hε : 0 < ε) (hd : 0 < d) (w : Pos) :
    ‖outForce χ ζ ε d w‖ ^ 2 ≤ (if d / 4 < ‖w‖ then (‖w‖ ^ 4)⁻¹ else 0) := by
  by_cases hw : d / 4 < ‖w‖
  · rw [if_pos hw]
    have h1 := (xt_out_le hχ hζ hε hd w).1
    have hn0 : 0 ≤ ‖outForce χ ζ ε d w‖ := norm_nonneg _
    calc ‖outForce χ ζ ε d w‖ ^ 2 ≤ ((‖w‖ ^ 2)⁻¹) ^ 2 := pow_le_pow_left₀ hn0 h1 2
      _ = (‖w‖ ^ 4)⁻¹ := by rw [inv_pow]; congr 1; ring
  · rw [if_neg hw]
    have h0 : outForce χ ζ ε d w = 0 := xt_out_zero hχ hd (not_lt.mp hw)
    rw [h0, norm_zero]
    norm_num

/-- Integrability of `μ`-averages of `‖outForce(z - w)‖` for a probability `μ`. -/
lemma xt_int_out_norm {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d : ℝ}
    (hε : 0 < ε) (hd : 0 < d) (μ : Measure Phase) [IsProbabilityMeasure μ] (z : Pos) :
    Integrable (fun w : Phase => ‖outForce χ ζ ε d (z - w.1)‖) μ := by
  refine Integrable.mono' (integrable_const (16 / d ^ 2)) ?_ (Filter.Eventually.of_forall fun w => ?_)
  · have hm : Measurable (fun w : Phase => ‖outForce χ ζ ε d (z - w.1)‖) :=
      ((xt_out_meas hχ hζ hε d).comp (measurable_const.sub measurable_fst)).norm
    exact hm.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact (xt_out_le hχ hζ hε hd _).2

/-- **(ext:norms), instantaneous.** For a scalar coordinate `e`, `(l,V) = (1,1/d)`:
the sup bound, the row `L¹` bound, and the row `L²` bound of the centred pair kernel. -/
theorem xt_norms_inst {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {T pad Cf cf : ℝ}
    {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    {ε d q : ℝ} (hε : 0 < ε) (hd : 0 < d) (hd1 : d ≤ 1) (hq : 0 ≤ q) (e : Fin 3) :
    (∀ z z' : Phase, |xt_pairU χ ζ ε d q e (RepulsiveChaos.markLaw f t) z z'| ≤ 32 * q / d ^ 2) ∧
    (∀ z : Phase, ∫ z', |xt_pairU χ ζ ε d q e (RepulsiveChaos.markLaw f t) z z'|
        ∂(RepulsiveChaos.markLaw f t) ≤
      2 * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1) * q) ∧
    (∀ z : Phase, ∫ z', (xt_pairU χ ζ ε d q e (RepulsiveChaos.markLaw f t) z z') ^ 2
        ∂(RepulsiveChaos.markLaw f t) ≤
      (24 * RepulsiveChaos.rhoBound Cf cf * RepulsiveChaos.ballVol +
        2 * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1) ^ 2) * q ^ 2 / d) := by
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw f t) :=
    (RepulsiveChaos.markLaw_facts hf.toRepulsive t ht).1
  have hrb : 0 ≤ RepulsiveChaos.rhoBound Cf cf := RepulsiveChaos.rhoBound_nonneg hf.C_pos.le
  have hBv : 0 ≤ RepulsiveChaos.ballVol := by
    unfold RepulsiveChaos.ballVol
    exact measureReal_nonneg
  have hρnn := fun x : Pos => RepulsiveChaos.spatial_nonneg hf.toRepulsive ht x
  have hρle := fun x : Pos => RepulsiveChaos.spatial_le hf.toRepulsive ht x
  have hρint := RepulsiveChaos.spatial_integrable hf.toRepulsive ht
  have hρ1 := RepulsiveChaos.spatial_integral hf.toRepulsive ht
  have hnO : Measurable (fun v : Pos => ‖outForce χ ζ ε d v‖) :=
    (xt_out_meas hχ hζ hε d).norm
  have hOB : ∀ v : Pos, ‖‖outForce χ ζ ε d v‖‖ ≤ 16 / d ^ 2 := by
    intro v
    rw [norm_norm]
    exact (xt_out_le hχ hζ hε hd v).2
  -- position marginal of `‖outForce‖`: at most `C1 = rb·3|B₁| + 1`
  have hψint : ∫ x : Pos, (if ‖x‖ ≤ 1 then (‖x‖ ^ 2)⁻¹ else 0) = 3 * RepulsiveChaos.ballVol := by
    rw [RepulsiveChaos.integral_inv_sq_ball zero_le_one]
    ring
  have hC1 : ∀ z : Pos, ∫ w : Phase, ‖outForce χ ζ ε d (z - w.1)‖ ∂(RepulsiveChaos.markLaw f t) ≤
      RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1 := by
    intro z
    have h := xt_marg hf ht z hnO hOB
    beta_reduce at h
    rw [h]
    have hint1 : Integrable (fun x : Pos => (if ‖z - x‖ ≤ 1 then (‖z - x‖ ^ 2)⁻¹ else 0)) := by
      have := (RepulsiveChaos.integrable_inv_sq_ball 1).comp_sub_left z
      exact this
    have hψint' : ∫ x : Pos, (if ‖z - x‖ ≤ 1 then (‖z - x‖ ^ 2)⁻¹ else 0) =
        3 * RepulsiveChaos.ballVol := by
      have hs : ∫ x : Pos, (if ‖z - x‖ ≤ 1 then (‖z - x‖ ^ 2)⁻¹ else 0) =
          ∫ y : Pos, (if ‖y‖ ≤ 1 then (‖y‖ ^ 2)⁻¹ else 0) :=
        integral_sub_left_eq_self (μ := volume)
          (fun y : Pos => if ‖y‖ ≤ 1 then (‖y‖ ^ 2)⁻¹ else 0) z
      rw [hs, hψint]
    have hint2 : Integrable (fun x : Pos =>
        RepulsiveChaos.rhoBound Cf cf * (if ‖z - x‖ ≤ 1 then (‖z - x‖ ^ 2)⁻¹ else 0) +
          CoulombCutoff.spatialDensity f t x) :=
      (hint1.const_mul _).add hρint
    have hval : ∫ x : Pos, (RepulsiveChaos.rhoBound Cf cf *
        (if ‖z - x‖ ≤ 1 then (‖z - x‖ ^ 2)⁻¹ else 0) + CoulombCutoff.spatialDensity f t x) =
        RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1 := by
      rw [integral_add (hint1.const_mul _) hρint, integral_const_mul, hψint', hρ1]
    rw [← hval]
    refine integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun x => mul_nonneg (hρnn x) (norm_nonneg _)) hint2
      (Filter.Eventually.of_forall fun x => ?_)
    have hψ0 : 0 ≤ (if ‖z - x‖ ≤ 1 then (‖z - x‖ ^ 2)⁻¹ else 0) := by
      split_ifs <;> positivity
    calc CoulombCutoff.spatialDensity f t x * ‖outForce χ ζ ε d (z - x)‖
        ≤ CoulombCutoff.spatialDensity f t x *
            ((if ‖z - x‖ ≤ 1 then (‖z - x‖ ^ 2)⁻¹ else 0) + 1) :=
          mul_le_mul_of_nonneg_left (xt_out_norm_psi hχ hζ hε hd (z - x)) (hρnn x)
      _ = CoulombCutoff.spatialDensity f t x * (if ‖z - x‖ ≤ 1 then (‖z - x‖ ^ 2)⁻¹ else 0) +
            CoulombCutoff.spatialDensity f t x := by ring
      _ ≤ RepulsiveChaos.rhoBound Cf cf * (if ‖z - x‖ ≤ 1 then (‖z - x‖ ^ 2)⁻¹ else 0) +
            CoulombCutoff.spatialDensity f t x := by
          have := mul_le_mul_of_nonneg_right (hρle x) hψ0
          linarith
  have hoB : ∀ v : Pos, |outForce χ ζ ε d v e| ≤ 16 / d ^ 2 :=
    fun v => (xt_coord_le _ e).trans (xt_out_le hχ hζ hε hd v).2
  have hmean : ∀ z : Pos, |∫ w : Phase, q * outForce χ ζ ε d (z - w.1) e ∂(RepulsiveChaos.markLaw f t)| ≤
      q * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1) := by
    intro z
    have hi := (xt_int_out_norm hχ hζ hε hd (RepulsiveChaos.markLaw f t) z).const_mul q
    have h1 : ‖∫ w : Phase, q * outForce χ ζ ε d (z - w.1) e ∂(RepulsiveChaos.markLaw f t)‖ ≤
        ∫ w : Phase, q * ‖outForce χ ζ ε d (z - w.1)‖ ∂(RepulsiveChaos.markLaw f t) :=
      norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall fun w => by
        beta_reduce
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hq]
        exact mul_le_mul_of_nonneg_left (xt_coord_le _ e) hq)
    have h2 : ∫ w : Phase, q * ‖outForce χ ζ ε d (z - w.1)‖ ∂(RepulsiveChaos.markLaw f t) =
        q * ∫ w : Phase, ‖outForce χ ζ ε d (z - w.1)‖ ∂(RepulsiveChaos.markLaw f t) :=
      integral_const_mul _ _
    rw [Real.norm_eq_abs, h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hC1 z) hq)
  refine ⟨fun z z' => ?_, fun z => ?_, fun z => ?_⟩
  · unfold xt_pairU
    have hA : |q * outForce χ ζ ε d (z.1 - z'.1) e| ≤ q * (16 / d ^ 2) := by
      rw [abs_mul, abs_of_nonneg hq]
      exact mul_le_mul_of_nonneg_left (hoB _) hq
    have hB : |∫ w, q * outForce χ ζ ε d (z.1 - w.1) e ∂(RepulsiveChaos.markLaw f t)| ≤
        q * (16 / d ^ 2) := by
      have := xt_mass_bound (μ := RepulsiveChaos.markLaw f t)
        (g := fun w : Phase => q * outForce χ ζ ε d (z.1 - w.1) e) (B := q * (16 / d ^ 2))
        (fun w => by
          beta_reduce
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hq]
          exact mul_le_mul_of_nonneg_left (hoB _) hq)
      rwa [Real.norm_eq_abs] at this
    have hsum := abs_sub (q * outForce χ ζ ε d (z.1 - z'.1) e)
      (∫ w, q * outForce χ ζ ε d (z.1 - w.1) e ∂(RepulsiveChaos.markLaw f t))
    have h3 : q * (16 / d ^ 2) + q * (16 / d ^ 2) = 32 * q / d ^ 2 := by ring
    linarith
  · -- row L¹
    have hint : Integrable (fun z' : Phase => q * ‖outForce χ ζ ε d (z.1 - z'.1)‖ +
        q * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1))
        (RepulsiveChaos.markLaw f t) :=
      ((xt_int_out_norm hχ hζ hε hd (RepulsiveChaos.markLaw f t) z.1).const_mul q).add
        (integrable_const _)
    have hpt1 : ∀ z' : Phase, |xt_pairU χ ζ ε d q e (RepulsiveChaos.markLaw f t) z z'| ≤
        q * ‖outForce χ ζ ε d (z.1 - z'.1)‖ +
          q * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1) := by
      intro z'
      unfold xt_pairU
      have ha : |q * outForce χ ζ ε d (z.1 - z'.1) e| ≤ q * ‖outForce χ ζ ε d (z.1 - z'.1)‖ := by
        rw [abs_mul, abs_of_nonneg hq]
        exact mul_le_mul_of_nonneg_left (xt_coord_le _ e) hq
      exact (abs_sub _ _).trans (add_le_add ha (hmean z.1))
    have hA1 : ∫ z', |xt_pairU χ ζ ε d q e (RepulsiveChaos.markLaw f t) z z'|
        ∂(RepulsiveChaos.markLaw f t) ≤
        ∫ z', (q * ‖outForce χ ζ ε d (z.1 - z'.1)‖ +
          q * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1))
          ∂(RepulsiveChaos.markLaw f t) :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _) hint
        (Filter.Eventually.of_forall hpt1)
    have hA2 : ∫ z', (q * ‖outForce χ ζ ε d (z.1 - z'.1)‖ +
        q * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1))
        ∂(RepulsiveChaos.markLaw f t) =
        q * ∫ z', ‖outForce χ ζ ε d (z.1 - z'.1)‖ ∂(RepulsiveChaos.markLaw f t) +
          q * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1) := by
      rw [integral_add ((xt_int_out_norm hχ hζ hε hd (RepulsiveChaos.markLaw f t) z.1).const_mul q)
        (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul]
    have hA3 := mul_le_mul_of_nonneg_left (hC1 z.1) hq
    have h4 : q * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1) +
        q * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1) =
        2 * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1) * q := by ring
    linarith
  · -- row L²
    have hgm2 : Measurable (fun v : Pos => ‖outForce χ ζ ε d v‖ ^ 2) := hnO.pow_const 2
    have hgB2 : ∀ v : Pos, ‖‖outForce χ ζ ε d v‖ ^ 2‖ ≤ (16 / d ^ 2) ^ 2 := by
      intro v
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (xt_out_le hχ hζ hε hd v).2 2
    have hint_sq : Integrable (fun w : Phase => ‖outForce χ ζ ε d (z.1 - w.1)‖ ^ 2)
        (RepulsiveChaos.markLaw f t) := by
      refine Integrable.mono' (integrable_const ((16 / d ^ 2) ^ 2)) ?_
        (Filter.Eventually.of_forall fun w => ?_)
      · have hm : Measurable (fun w : Phase => ‖outForce χ ζ ε d (z.1 - w.1)‖ ^ 2) :=
          ((xt_out_meas hχ hζ hε d).comp (measurable_const.sub measurable_fst)).norm.pow_const 2
        exact hm.aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (xt_out_le hχ hζ hε hd _).2 2
    -- second moment of the position marginal
    have hI2 : ∫ w : Phase, ‖outForce χ ζ ε d (z.1 - w.1)‖ ^ 2 ∂(RepulsiveChaos.markLaw f t) ≤
        RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol * (d / 4)⁻¹) := by
      have h := xt_marg hf ht z.1 hgm2 hgB2
      beta_reduce at h
      rw [h]
      have hint4 : Integrable (fun x : Pos =>
          RepulsiveChaos.rhoBound Cf cf * (if d / 4 < ‖z.1 - x‖ then (‖z.1 - x‖ ^ 4)⁻¹ else 0)) :=
        ((RepulsiveChaos.integrable_inv_fourth_tail (r := d / 4) (by positivity)).comp_sub_left
          z.1).const_mul _
      have hs4 : ∫ x : Pos, (if d / 4 < ‖z.1 - x‖ then (‖z.1 - x‖ ^ 4)⁻¹ else 0) =
          ∫ y : Pos, (if d / 4 < ‖y‖ then (‖y‖ ^ 4)⁻¹ else 0) :=
        integral_sub_left_eq_self (μ := volume)
          (fun y : Pos => if d / 4 < ‖y‖ then (‖y‖ ^ 4)⁻¹ else 0) z.1
      have hval : ∫ x : Pos, RepulsiveChaos.rhoBound Cf cf *
          (if d / 4 < ‖z.1 - x‖ then (‖z.1 - x‖ ^ 4)⁻¹ else 0) =
          RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol * (d / 4)⁻¹) := by
        rw [integral_const_mul, hs4, RepulsiveChaos.integral_inv_fourth_tail (by positivity)]
      have hpt : ∀ x : Pos, CoulombCutoff.spatialDensity f t x * ‖outForce χ ζ ε d (z.1 - x)‖ ^ 2 ≤
          RepulsiveChaos.rhoBound Cf cf * (if d / 4 < ‖z.1 - x‖ then (‖z.1 - x‖ ^ 4)⁻¹ else 0) := by
        intro x
        exact mul_le_mul (hρle x) (xt_out_norm_sq_psi hχ hζ hε hd (z.1 - x)) (sq_nonneg _) hrb
      rw [← hval]
      exact integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun x => mul_nonneg (hρnn x) (sq_nonneg _)) hint4
        (Filter.Eventually.of_forall hpt)
    -- the mean term
    have hm2 : (∫ w : Phase, q * outForce χ ζ ε d (z.1 - w.1) e ∂(RepulsiveChaos.markLaw f t)) ^ 2 ≤
        (q * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1)) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (hmean z.1) 2
      rwa [sq_abs] at this
    -- pointwise square bound
    have hpt2 : ∀ z' : Phase, (xt_pairU χ ζ ε d q e (RepulsiveChaos.markLaw f t) z z') ^ 2 ≤
        2 * (q ^ 2 * ‖outForce χ ζ ε d (z.1 - z'.1)‖ ^ 2) +
          2 * (∫ w : Phase, q * outForce χ ζ ε d (z.1 - w.1) e ∂(RepulsiveChaos.markLaw f t)) ^ 2 := by
      intro z'
      unfold xt_pairU
      have hsq : (outForce χ ζ ε d (z.1 - z'.1) e) ^ 2 ≤ ‖outForce χ ζ ε d (z.1 - z'.1)‖ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (xt_coord_le _ e) 2
      have ha : (q * outForce χ ζ ε d (z.1 - z'.1) e) ^ 2 ≤
          q ^ 2 * ‖outForce χ ζ ε d (z.1 - z'.1)‖ ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left hsq (sq_nonneg q)
      generalize (∫ w : Phase, q * outForce χ ζ ε d (z.1 - w.1) e ∂(RepulsiveChaos.markLaw f t)) = M
      nlinarith [sq_nonneg (q * outForce χ ζ ε d (z.1 - z'.1) e + M)]
    have hint3 : Integrable (fun z' : Phase =>
        2 * (q ^ 2 * ‖outForce χ ζ ε d (z.1 - z'.1)‖ ^ 2) +
          2 * (∫ w : Phase, q * outForce χ ζ ε d (z.1 - w.1) e ∂(RepulsiveChaos.markLaw f t)) ^ 2)
        (RepulsiveChaos.markLaw f t) :=
      ((hint_sq.const_mul (q ^ 2)).const_mul 2).add (integrable_const _)
    have hA1 : ∫ z', (xt_pairU χ ζ ε d q e (RepulsiveChaos.markLaw f t) z z') ^ 2
        ∂(RepulsiveChaos.markLaw f t) ≤
        ∫ z', (2 * (q ^ 2 * ‖outForce χ ζ ε d (z.1 - z'.1)‖ ^ 2) +
          2 * (∫ w : Phase, q * outForce χ ζ ε d (z.1 - w.1) e ∂(RepulsiveChaos.markLaw f t)) ^ 2)
          ∂(RepulsiveChaos.markLaw f t) :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) hint3
        (Filter.Eventually.of_forall hpt2)
    have hA2 : ∫ z', (2 * (q ^ 2 * ‖outForce χ ζ ε d (z.1 - z'.1)‖ ^ 2) +
          2 * (∫ w : Phase, q * outForce χ ζ ε d (z.1 - w.1) e ∂(RepulsiveChaos.markLaw f t)) ^ 2)
        ∂(RepulsiveChaos.markLaw f t) =
        2 * q ^ 2 * ∫ z', ‖outForce χ ζ ε d (z.1 - z'.1)‖ ^ 2 ∂(RepulsiveChaos.markLaw f t) +
          2 * (∫ w : Phase, q * outForce χ ζ ε d (z.1 - w.1) e ∂(RepulsiveChaos.markLaw f t)) ^ 2 := by
      rw [integral_add ((hint_sq.const_mul (q ^ 2)).const_mul 2) (integrable_const _),
        integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
      ring
    have hbd : 2 * (q * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1)) ^ 2 ≤
        2 * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1) ^ 2 * q ^ 2 / d := by
      rw [le_div_iff₀ hd]
      nlinarith [mul_nonneg (sq_nonneg (q * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1)))
        (sub_nonneg.mpr hd1)]
    have hmain : 2 * q ^ 2 * ∫ z', ‖outForce χ ζ ε d (z.1 - z'.1)‖ ^ 2 ∂(RepulsiveChaos.markLaw f t) ≤
        2 * q ^ 2 * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol * (d / 4)⁻¹)) :=
      mul_le_mul_of_nonneg_left hI2 (by positivity)
    have hm2' : 2 * (∫ w : Phase, q * outForce χ ζ ε d (z.1 - w.1) e ∂(RepulsiveChaos.markLaw f t)) ^ 2 ≤
        2 * (q * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1)) ^ 2 :=
      mul_le_mul_of_nonneg_left hm2 (by norm_num)
    have hval2 : 2 * q ^ 2 * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol * (d / 4)⁻¹)) =
        24 * RepulsiveChaos.rhoBound Cf cf * RepulsiveChaos.ballVol * q ^ 2 / d := by
      rw [inv_div]
      ring
    have hval3 : (24 * RepulsiveChaos.rhoBound Cf cf * RepulsiveChaos.ballVol +
        2 * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1) ^ 2) * q ^ 2 / d =
        24 * RepulsiveChaos.rhoBound Cf cf * RepulsiveChaos.ballVol * q ^ 2 / d +
        2 * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1) ^ 2 * q ^ 2 / d := by
      ring
    linarith

end ChaosF.Proofs
