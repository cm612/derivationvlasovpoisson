module

public import ChaosF.Section2.ExteriorDefs
public import RepulsiveChaos.Step.Exterior.Mean

/-! # Part F, Section 2: kernel facts for `outForce` (nodes F-X1, file ExtKernel)

Helper prefix `xt_`.  Facts about `outForce χ ζ ε d = coreForce ζ ε - radialForce χ (coreForce ζ ε) (d/4)`:
vanishing for `‖x‖ ≤ d/4`, size bounds, equality with the Coulomb force beyond `d/2`, oddness. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal

/-- `y ^ (-2) = (y ^ 2)⁻¹` for `y > 0`. -/
lemma xt_rpow_neg_two {y : ℝ} (hy : 0 < y) : y ^ (-2 : ℝ) = (y ^ 2)⁻¹ := by
  rw [Real.rpow_neg hy.le, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]

/-- The profile satisfies `0 ≤ g(r) ≤ r^(-2)` for `r > 0`. -/
lemma xt_profile_bounds {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {r : ℝ} (hr : 0 < r) :
    0 ≤ coreProfile ζ r ∧ coreProfile ζ r ≤ r ^ (-2 : ℝ) := by
  have hm := hζ.mem_Icc r hr.le
  have h1 : 0 ≤ r ^ (1 - sigmaStar) := Real.rpow_nonneg hr.le _
  have h2 : 0 ≤ r ^ (-2 : ℝ) := Real.rpow_nonneg hr.le _
  unfold coreProfile
  rcases le_total r 1 with hr1 | hr1
  · have hle : r ^ (1 - sigmaStar) ≤ r ^ (-2 : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_ge hr hr1
      unfold sigmaStar eta; norm_num
    constructor
    · nlinarith [hm.1, hm.2]
    · nlinarith [hm.1, hm.2]
  · have hz : ζ r = 0 := hζ.zero_of_ge r hr1
    rw [hz]
    constructor <;> simp <;> positivity

/-- `‖coreForce x‖ ≤ ‖x‖⁻²`, for every `x`. -/
lemma xt_coreForce_norm {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) (x : Pos) :
    ‖coreForce ζ ε x‖ ≤ (‖x‖ ^ 2)⁻¹ := by
  by_cases hx : x = 0
  · simp [coreForce, hx]
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hs : 0 < ‖x‖ / ε := div_pos hn hε
  obtain ⟨hg0, hg1⟩ := xt_profile_bounds hζ hs
  have hc : 0 ≤ ε ^ (-2 : ℝ) * coreProfile ζ (‖x‖ / ε) :=
    mul_nonneg (Real.rpow_nonneg hε.le _) hg0
  have key : ‖coreForce ζ ε x‖ = ε ^ (-2 : ℝ) * coreProfile ζ (‖x‖ / ε) := by
    unfold coreForce
    rw [if_neg hx, norm_smul, norm_smul, norm_inv, norm_norm, Real.norm_of_nonneg hc,
      inv_mul_cancel₀ hn.ne', mul_one]
  rw [key]
  calc ε ^ (-2 : ℝ) * coreProfile ζ (‖x‖ / ε)
      ≤ ε ^ (-2 : ℝ) * (‖x‖ / ε) ^ (-2 : ℝ) :=
        mul_le_mul_of_nonneg_left hg1 (Real.rpow_nonneg hε.le _)
    _ = (‖x‖ ^ 2)⁻¹ := by
        rw [xt_rpow_neg_two hε, xt_rpow_neg_two hs]
        have hε0 : ε ≠ 0 := hε.ne'
        have hn0 : ‖x‖ ≠ 0 := hn.ne'
        field_simp

/-- **(a)** `outForce` vanishes for `‖x‖ ≤ d/4`. -/
lemma xt_out_zero {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) {ε d : ℝ} (hd : 0 < d) {x : Pos}
    (hx : ‖x‖ ≤ d / 4) : outForce χ ζ ε d x = 0 := by
  have h1 : χ (‖x‖ / (d / 4)) = 1 := hχ.inner _ (by
    rw [div_le_one (by positivity)]; exact hx)
  unfold outForce radialForce
  rw [h1, one_smul, sub_self]

/-- The outer factor is `1 - χ`, so `outForce = (1 - χ(‖x‖/(d/4))) • coreForce`. -/
lemma xt_out_factor (χ ζ : ℝ → ℝ) (ε d : ℝ) (x : Pos) :
    outForce χ ζ ε d x = (1 - χ (‖x‖ / (d / 4))) • coreForce ζ ε x := by
  unfold outForce radialForce
  rw [sub_smul, one_smul]

/-- **(b)** `|outForce x| ≤ ‖x‖⁻²` and `|outForce x| ≤ 16/d²`. -/
lemma xt_out_le {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d : ℝ} (hε : 0 < ε)
    (hd : 0 < d) (x : Pos) :
    ‖outForce χ ζ ε d x‖ ≤ (‖x‖ ^ 2)⁻¹ ∧ ‖outForce χ ζ ε d x‖ ≤ 16 / d ^ 2 := by
  have hr := hχ.range (‖x‖ / (d / 4))
  have hb : ‖outForce χ ζ ε d x‖ ≤ ‖coreForce ζ ε x‖ := by
    rw [xt_out_factor, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hr.2])]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hr.1])
  refine ⟨hb.trans (xt_coreForce_norm hζ hε x), ?_⟩
  by_cases hx : ‖x‖ ≤ d / 4
  · rw [xt_out_zero hχ hd hx, norm_zero]; positivity
  · have hlt : d / 4 ≤ ‖x‖ := (not_le.mp hx).le
    have hsq : d ^ 2 / 16 ≤ ‖x‖ ^ 2 := by nlinarith
    have hpos : 0 < d ^ 2 / 16 := by positivity
    calc ‖outForce χ ζ ε d x‖ ≤ (‖x‖ ^ 2)⁻¹ := hb.trans (xt_coreForce_norm hζ hε x)
      _ ≤ (d ^ 2 / 16)⁻¹ := inv_anti₀ hpos hsq
      _ = 16 / d ^ 2 := by rw [inv_div]

/-- Pointwise `coreForce` identity beyond `ε`: `coreForce x = ‖x‖⁻³ • x` when `ε ≤ ‖x‖`. -/
lemma xt_coreForce_far {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {x : Pos}
    (hx : ε ≤ ‖x‖) : coreForce ζ ε x = (‖x‖ ^ 3)⁻¹ • x := by
  have hn : 0 < ‖x‖ := hε.trans_le hx
  have hx0 : x ≠ 0 := norm_pos_iff.mp hn
  have hs1 : 1 ≤ ‖x‖ / ε := (le_div_iff₀ hε).2 (by linarith)
  have hs : 0 < ‖x‖ / ε := div_pos hn hε
  have hg : coreProfile ζ (‖x‖ / ε) = (‖x‖ / ε) ^ (-2 : ℝ) := by
    unfold coreProfile
    rw [hζ.zero_of_ge _ hs1]
    simp
  unfold coreForce
  rw [if_neg hx0, hg, xt_rpow_neg_two hs, xt_rpow_neg_two hε, smul_smul]
  congr 1
  have hε0 : ε ≠ 0 := hε.ne'
  have hn0 : ‖x‖ ≠ 0 := hn.ne'
  field_simp

/-- **(c)** `outForce x = ‖x‖⁻³ • x` when `d/2 ≤ ‖x‖` and `ε ≤ d/16`. -/
lemma xt_out_eq {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d : ℝ} (hε : 0 < ε)
    (hεd : ε ≤ d / 16) (hd : 0 < d) {x : Pos} (hx : d / 2 ≤ ‖x‖) :
    outForce χ ζ ε d x = (‖x‖ ^ 3)⁻¹ • x := by
  have h2 : (2 : ℝ) ≤ ‖x‖ / (d / 4) := (le_div_iff₀ (by positivity)).2 (by linarith)
  have h0 : χ (‖x‖ / (d / 4)) = 0 := hχ.outer _ h2
  have hfar : ε ≤ ‖x‖ := by linarith
  rw [xt_out_factor, h0, sub_zero, one_smul, xt_coreForce_far hζ hε hfar]

/-- `coreForce` is odd. -/
lemma xt_coreForce_neg (ζ : ℝ → ℝ) (ε : ℝ) (x : Pos) :
    coreForce ζ ε (-x) = -coreForce ζ ε x := by
  by_cases hx : x = 0
  · simp [coreForce, hx]
  · simp only [coreForce, neg_eq_zero, hx, if_false, norm_neg, smul_neg]

/-- **(d)** `outForce` is odd in `x`. -/
lemma xt_out_odd (χ ζ : ℝ → ℝ) (ε d : ℝ) (x : Pos) :
    outForce χ ζ ε d (-x) = -outForce χ ζ ε d x := by
  unfold outForce radialForce
  rw [xt_coreForce_neg, norm_neg, smul_neg]
  abel

/-- `coreForce` is measurable. -/
lemma xt_coreForce_meas {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) :
    Measurable (fun x : Pos => coreForce ζ ε x) := by
  have hcont : Continuous (fun x : Pos => ζ (‖x‖ / ε)) :=
    ContinuousOn.comp_continuous hζ.smooth.continuousOn (continuous_norm.div_const ε)
      (fun x => div_nonneg (norm_nonneg x) hε.le)
  have hm1 : Measurable (fun x : Pos => ζ (‖x‖ / ε)) := hcont.measurable
  have hpow1 : Measurable (fun x : Pos => (‖x‖ / ε) ^ (1 - sigmaStar)) :=
    (measurable_norm.div_const ε).pow_const _
  have hpow2 : Measurable (fun x : Pos => (‖x‖ / ε) ^ (-2 : ℝ)) :=
    (measurable_norm.div_const ε).pow_const _
  have hprof : Measurable (fun x : Pos => coreProfile ζ (‖x‖ / ε)) := by
    unfold coreProfile
    exact (hm1.mul hpow1).add ((measurable_const.sub hm1).mul hpow2)
  have hF : Measurable (fun x : Pos => (ε ^ (-2 : ℝ) * coreProfile ζ (‖x‖ / ε)) • (‖x‖⁻¹ • x)) :=
    (measurable_const.mul hprof).smul (measurable_norm.inv.smul measurable_id)
  unfold coreForce
  exact Measurable.ite (measurableSet_singleton (0 : Pos)) measurable_const hF

/-- **(e)** `outForce` is measurable. -/
lemma xt_out_meas {χ : ℝ → ℝ} (hχ : RadialCutoff χ) {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ}
    (hε : 0 < ε) (d : ℝ) : Measurable (fun x : Pos => outForce χ ζ ε d x) := by
  have hc := xt_coreForce_meas hζ hε
  have hχm : Measurable (fun x : Pos => χ (‖x‖ / (d / 4))) :=
    hχ.smooth.continuous.measurable.comp (measurable_norm.div_const _)
  have heq : (fun x : Pos => outForce χ ζ ε d x) =
      fun x : Pos => coreForce ζ ε x - χ (‖x‖ / (d / 4)) • coreForce ζ ε x := by
    funext x
    rfl
  rw [heq]
  exact hc.sub (hχm.smul hc)

/-- **(f)** near part: `∫ |coreForce - outForce| ρ ≤ M · 3 |B₁| (d/2)` for a density `0 ≤ ρ ≤ M`. -/
lemma xt_near_mean {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d : ℝ} (hε : 0 < ε)
    (hd : 0 < d) (ρ : Pos → ℝ) {M : ℝ} (hM : 0 ≤ M) (hρ : ∀ x, 0 ≤ ρ x ∧ ρ x ≤ M) :
    ∫ x : Pos, ‖coreForce ζ ε x - outForce χ ζ ε d x‖ * ρ x ≤
      M * (3 * RepulsiveChaos.ballVol * (d / 2)) := by
  have hbound : ∀ x : Pos, ‖coreForce ζ ε x - outForce χ ζ ε d x‖ ≤
      (if ‖x‖ ≤ d / 2 then (‖x‖ ^ 2)⁻¹ else 0) := by
    intro x
    have hdiff : coreForce ζ ε x - outForce χ ζ ε d x =
        χ (‖x‖ / (d / 4)) • coreForce ζ ε x := by
      unfold outForce radialForce
      abel
    rw [hdiff]
    by_cases hx : ‖x‖ ≤ d / 2
    · rw [if_pos hx, norm_smul, Real.norm_eq_abs]
      have hr := hχ.range (‖x‖ / (d / 4))
      have h1 : |χ (‖x‖ / (d / 4))| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
      exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans (xt_coreForce_norm hζ hε x)
    · have h2 : (2 : ℝ) ≤ ‖x‖ / (d / 4) :=
        (le_div_iff₀ (by positivity)).2 (by linarith [not_le.mp hx])
      rw [hχ.outer _ h2, zero_smul, norm_zero, if_neg hx]
  have hint : Integrable (fun x : Pos => M * (if ‖x‖ ≤ d / 2 then (‖x‖ ^ 2)⁻¹ else 0)) :=
    (RepulsiveChaos.integrable_inv_sq_ball (d / 2)).const_mul M
  calc ∫ x : Pos, ‖coreForce ζ ε x - outForce χ ζ ε d x‖ * ρ x
      ≤ ∫ x : Pos, M * (if ‖x‖ ≤ d / 2 then (‖x‖ ^ 2)⁻¹ else 0) := by
        refine integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun x => mul_nonneg (norm_nonneg _) (hρ x).1) hint
          (Filter.Eventually.of_forall fun x => ?_)
        calc ‖coreForce ζ ε x - outForce χ ζ ε d x‖ * ρ x
            ≤ ‖coreForce ζ ε x - outForce χ ζ ε d x‖ * M :=
              mul_le_mul_of_nonneg_left (hρ x).2 (norm_nonneg _)
          _ ≤ (if ‖x‖ ≤ d / 2 then (‖x‖ ^ 2)⁻¹ else 0) * M :=
              mul_le_mul_of_nonneg_right (hbound x) hM
          _ = M * (if ‖x‖ ≤ d / 2 then (‖x‖ ^ 2)⁻¹ else 0) := mul_comm _ _
      _ = M * (3 * RepulsiveChaos.ballVol * (d / 2)) := by
        rw [integral_const_mul, RepulsiveChaos.integral_inv_sq_ball (by positivity)]

/-- `coulombKernel 1 x = ‖x‖⁻³ • x`. -/
lemma xt_K_eq (x : Pos) : CoulombCutoff.coulombKernel 1 x = (‖x‖ ^ 3)⁻¹ • x := by
  simp [CoulombCutoff.coulombKernel]

/-- The centred difference `outForce - K` is bounded by `2‖z‖⁻²` on `‖z‖ ≤ d/2` and vanishes beyond. -/
lemma xt_out_sub_K {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d : ℝ} (hε : 0 < ε)
    (hεd : ε ≤ d / 16) (hd : 0 < d) (z : Pos) :
    ‖outForce χ ζ ε d z - CoulombCutoff.coulombKernel 1 z‖ ≤
      2 * (if ‖z‖ ≤ d / 2 then (‖z‖ ^ 2)⁻¹ else 0) := by
  by_cases hz : ‖z‖ ≤ d / 2
  · rw [if_pos hz, xt_out_factor]
    have hK : ‖CoulombCutoff.coulombKernel 1 z‖ = (‖z‖ ^ 2)⁻¹ := RepulsiveChaos.norm_coulomb z
    have hr := hχ.range (‖z‖ / (d / 4))
    have h1 : ‖(1 - χ (‖z‖ / (d / 4))) • coreForce ζ ε z‖ ≤ (‖z‖ ^ 2)⁻¹ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hr.2])]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hr.1])).trans
        (xt_coreForce_norm hζ hε z)
    calc ‖(1 - χ (‖z‖ / (d / 4))) • coreForce ζ ε z - CoulombCutoff.coulombKernel 1 z‖
        ≤ ‖(1 - χ (‖z‖ / (d / 4))) • coreForce ζ ε z‖ + ‖CoulombCutoff.coulombKernel 1 z‖ :=
          norm_sub_le _ _
      _ ≤ (‖z‖ ^ 2)⁻¹ + (‖z‖ ^ 2)⁻¹ := add_le_add h1 hK.le
      _ = 2 * (‖z‖ ^ 2)⁻¹ := by ring
  · have hz' : d / 2 ≤ ‖z‖ := (not_le.mp hz).le
    rw [if_neg hz]
    simp [xt_out_eq hχ hζ hε hεd hd hz', xt_K_eq]

/-- Measurability of `x ↦ outForce χ ζ ε d (x - y)` in `y`, used with translations. -/
lemma xt_out_sub_meas {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε)
    (d : ℝ) (x : Pos) : Measurable (fun y : Pos => outForce χ ζ ε d (x - y)) :=
  (xt_out_meas hχ hζ hε d).comp (measurable_const.sub measurable_id)

/-- **(g)** mean field: `‖q ∫ ρ(y) outForce(x-y) dy - E(x)/(N-1)‖ ≤ C q (d + q)` with `q = 1/N`
and `ρ` the spatial density of the datum at time `t`. -/
theorem xt_mean_field {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {T pad Cf cf : ℝ}
    {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    {ε d : ℝ} (hε : 0 < ε) (hεd : ε ≤ d / 16) (hd : 0 < d) (N : ℕ) (hN : 2 ≤ N) (x : Pos) :
    ‖(N : ℝ)⁻¹ • (∫ y : Pos, CoulombCutoff.spatialDensity f t y • outForce χ ζ ε d (x - y)) -
        ((N : ℝ) - 1)⁻¹ • E f t x‖ ≤
      (3 * RepulsiveChaos.ballVol * RepulsiveChaos.rhoBound Cf cf + 2 * Cf) *
        (N : ℝ)⁻¹ * (d + (N : ℝ)⁻¹) := by
  have hr := hf.toRepulsive
  have hrb : 0 ≤ RepulsiveChaos.rhoBound Cf cf := RepulsiveChaos.rhoBound_nonneg hf.C_pos.le
  have hBv : 0 ≤ RepulsiveChaos.ballVol := by
    unfold RepulsiveChaos.ballVol
    exact measureReal_nonneg
  have hmeas := RepulsiveChaos.spatial_measurable hr ht
  have hρint := RepulsiveChaos.spatial_integrable hr ht
  have hρnn := fun y : Pos => RepulsiveChaos.spatial_nonneg hr ht y
  have hρle := fun y : Pos => RepulsiveChaos.spatial_le hr ht y
  have hAint : Integrable (fun y : Pos =>
      CoulombCutoff.spatialDensity f t y • outForce χ ζ ε d (x - y)) := by
    refine Integrable.mono' (hρint.mul_const (16 / d ^ 2)) ?_ (Filter.Eventually.of_forall fun y => ?_)
    · exact (hmeas.smul (xt_out_sub_meas hχ hζ hε d x)).aestronglyMeasurable
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρnn y)]
      exact mul_le_mul_of_nonneg_left (xt_out_le hχ hζ hε hd (x - y)).2 (hρnn y)
  have hEint : Integrable (fun y : Pos =>
      CoulombCutoff.spatialDensity f t y • CoulombCutoff.coulombKernel 1 (x - y)) :=
    RepulsiveChaos.integrable_rho_coul hr ht x
  have hEdef : E f t x = ∫ y : Pos, CoulombCutoff.spatialDensity f t y • CoulombCutoff.coulombKernel 1 (x - y) :=
    rfl
  have hdiff : (∫ y : Pos, CoulombCutoff.spatialDensity f t y • outForce χ ζ ε d (x - y)) -
      E f t x = ∫ y : Pos, CoulombCutoff.spatialDensity f t y •
        (outForce χ ζ ε d (x - y) - CoulombCutoff.coulombKernel 1 (x - y)) := by
    rw [hEdef, ← integral_sub hAint hEint]
    congr 1
    funext y
    rw [smul_sub]
  have hpt : ∀ y : Pos, ‖CoulombCutoff.spatialDensity f t y •
      (outForce χ ζ ε d (x - y) - CoulombCutoff.coulombKernel 1 (x - y))‖ ≤
      (2 * RepulsiveChaos.rhoBound Cf cf) *
        (if ‖x - y‖ ≤ d / 2 then (‖x - y‖ ^ 2)⁻¹ else 0) := by
    intro y
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρnn y)]
    calc CoulombCutoff.spatialDensity f t y *
          ‖outForce χ ζ ε d (x - y) - CoulombCutoff.coulombKernel 1 (x - y)‖
        ≤ RepulsiveChaos.rhoBound Cf cf * (2 * (if ‖x - y‖ ≤ d / 2 then (‖x - y‖ ^ 2)⁻¹ else 0)) :=
          mul_le_mul (hρle y) (xt_out_sub_K hχ hζ hε hεd hd (x - y)) (norm_nonneg _) hrb
      _ = (2 * RepulsiveChaos.rhoBound Cf cf) *
          (if ‖x - y‖ ≤ d / 2 then (‖x - y‖ ^ 2)⁻¹ else 0) := by ring
  have hGint : Integrable (fun y : Pos =>
      (2 * RepulsiveChaos.rhoBound Cf cf) *
        (if ‖x - y‖ ≤ d / 2 then (‖x - y‖ ^ 2)⁻¹ else 0)) :=
    ((RepulsiveChaos.integrable_inv_sq_ball (d / 2)).comp_sub_left x).const_mul _
  have hψ : ∫ y : Pos, (2 * RepulsiveChaos.rhoBound Cf cf) *
      (if ‖x - y‖ ≤ d / 2 then (‖x - y‖ ^ 2)⁻¹ else 0) =
      (2 * RepulsiveChaos.rhoBound Cf cf) * (3 * RepulsiveChaos.ballVol * (d / 2)) := by
    have hs : ∫ y : Pos, (if ‖x - y‖ ≤ d / 2 then (‖x - y‖ ^ 2)⁻¹ else 0) =
        ∫ z : Pos, (if ‖z‖ ≤ d / 2 then (‖z‖ ^ 2)⁻¹ else 0) :=
      integral_sub_left_eq_self (μ := volume) (fun z : Pos => if ‖z‖ ≤ d / 2 then (‖z‖ ^ 2)⁻¹ else 0) x
    rw [integral_const_mul, hs, RepulsiveChaos.integral_inv_sq_ball (by positivity)]
  have hAE : ‖(∫ y : Pos, CoulombCutoff.spatialDensity f t y • outForce χ ζ ε d (x - y)) -
      E f t x‖ ≤ 3 * RepulsiveChaos.ballVol * RepulsiveChaos.rhoBound Cf cf * d := by
    rw [hdiff]
    have hb := norm_integral_le_of_norm_le hGint (Filter.Eventually.of_forall hpt)
    rw [hψ] at hb
    have he : (2 * RepulsiveChaos.rhoBound Cf cf) * (3 * RepulsiveChaos.ballVol * (d / 2)) =
        3 * RepulsiveChaos.ballVol * RepulsiveChaos.rhoBound Cf cf * d := by ring
    linarith
  have hEb : ‖E f t x‖ ≤ Cf := by
    have h := hf.field_score_derivatives t ht (x, 0) 0 (by norm_num)
    simp only [norm_iteratedFDeriv_zero] at h
    exact le_trans (le_add_of_nonneg_right (norm_nonneg _)) h
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (N : ℝ) ≠ 0 := by linarith
  have hn1 : (N : ℝ) - 1 ≠ 0 := by linarith
  have hn1pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hq : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (by linarith)
  have hqle : (N : ℝ)⁻¹ ≤ ((N : ℝ) - 1)⁻¹ := inv_anti₀ hn1pos (by linarith)
  have hqp : |(N : ℝ)⁻¹ - ((N : ℝ) - 1)⁻¹| ≤ 2 * ((N : ℝ)⁻¹) ^ 2 := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hqle)]
    have key : ((N : ℝ) - 1)⁻¹ - (N : ℝ)⁻¹ - 2 * ((N : ℝ)⁻¹) ^ 2 =
        (2 - (N : ℝ)) / ((N : ℝ) ^ 2 * ((N : ℝ) - 1)) := by
      field_simp
      ring
    have hle : (2 - (N : ℝ)) / ((N : ℝ) ^ 2 * ((N : ℝ) - 1)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (mul_nonneg (sq_nonneg _) hn1pos.le)
    linarith
  have hB1 : 0 ≤ 3 * RepulsiveChaos.ballVol * RepulsiveChaos.rhoBound Cf cf :=
    mul_nonneg (mul_nonneg (by norm_num) hBv) hrb
  have hCf : 0 ≤ Cf := hf.C_pos.le
  have hd0 : 0 ≤ d := hd.le
  calc ‖(N : ℝ)⁻¹ • (∫ y : Pos, CoulombCutoff.spatialDensity f t y • outForce χ ζ ε d (x - y)) -
        ((N : ℝ) - 1)⁻¹ • E f t x‖
      = ‖(N : ℝ)⁻¹ • ((∫ y : Pos, CoulombCutoff.spatialDensity f t y • outForce χ ζ ε d (x - y)) -
          E f t x) + ((N : ℝ)⁻¹ - ((N : ℝ) - 1)⁻¹) • E f t x‖ := by
        congr 1
        rw [smul_sub, sub_smul]
        abel
    _ ≤ ‖(N : ℝ)⁻¹ • ((∫ y : Pos, CoulombCutoff.spatialDensity f t y • outForce χ ζ ε d (x - y)) -
          E f t x)‖ + ‖((N : ℝ)⁻¹ - ((N : ℝ) - 1)⁻¹) • E f t x‖ := norm_add_le _ _
    _ = (N : ℝ)⁻¹ * ‖(∫ y : Pos, CoulombCutoff.spatialDensity f t y • outForce χ ζ ε d (x - y)) -
          E f t x‖ + |(N : ℝ)⁻¹ - ((N : ℝ) - 1)⁻¹| * ‖E f t x‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hq]
    _ ≤ (N : ℝ)⁻¹ * (3 * RepulsiveChaos.ballVol * RepulsiveChaos.rhoBound Cf cf * d) +
          (2 * ((N : ℝ)⁻¹) ^ 2) * Cf :=
        add_le_add (mul_le_mul_of_nonneg_left hAE hq)
          (mul_le_mul hqp hEb (norm_nonneg _) (by positivity))
    _ ≤ (3 * RepulsiveChaos.ballVol * RepulsiveChaos.rhoBound Cf cf + 2 * Cf) *
          (N : ℝ)⁻¹ * (d + (N : ℝ)⁻¹) := by
        have hq2 : 0 ≤ (N : ℝ)⁻¹ * (N : ℝ)⁻¹ := mul_nonneg hq hq
        nlinarith [mul_nonneg (mul_nonneg hq hd0) hCf, mul_nonneg (mul_nonneg hB1 hq) hq,
          mul_nonneg (mul_nonneg hCf hq) hq, mul_nonneg (mul_nonneg hCf hq) hd0]

end ChaosF.Proofs
