module

public import RieszChaos.ProofsB.S11.Weighted.WeightedAux

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set S11
open scoped ENNReal

set_option maxHeartbeats 600000 in
/-- Force-weighted fibre integral from mixed ball volumes. The good event
and the sampling measure are parameters, so the dyadic argument applies
to the one-row event. -/
theorem cut_swc_dyadic_force {μ : Measure Phase} {G : Set Phase} (hG : MeasurableSet G)
    {Y : Phase → ℝ} (hY : Measurable Y) (hY₀ : ∀ z, 0 ≤ Y z)
    (ζ : Pos) {a L β α d u C : ℝ} (ha : 0 < a) (hL : 0 < L) (hL1 : L < 1)
    (hβ : 0 < β) (hα : 0 < α) (hαd : α ≤ 2-d) (hd : 0 ≤ d) (hd1 : d < 1/2)
    (hu : 0 < u) (hu1 : u < 1) (hC : 0 ≤ C)
    (hB : ∀ r c : ℝ, 0 ≤ r → 0 ≤ c →
      μ ((G ∩ {z | ‖position z - ζ‖ ≤ c}) ∩ {z | Y z ≤ r}) ≤
        ENNReal.ofReal (C * min (r^3) (min (c^3) (r^3*c^3/u^3)))) :
    let g := (G ∩ {z | Y z ≤ L}).indicator (fun z => ENNReal.ofReal ((a+Y z)^(-β)))
    (∫⁻ z, g z * ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖ ∂μ) ≤
      (∫⁻ z, g z ∂μ) + ENNReal.ofReal (C *
        ∑' m : ℕ, (a + L * (1/2 : ℝ)^(m+1))^(-β) *
          ∑' q : ℕ, spatialSummand d (L * (1/2 : ℝ)^m) u q) := by
  classical
  intro g
  let r (m : ℕ) := L * (1/2 : ℝ)^m
  let c (q : ℕ) := (1/2 : ℝ)^q
  let B (q : ℕ) := {z : Phase | ‖position z-ζ‖ ≤ c q}
  let T (q : ℕ) (z : Phase) := (B q).indicator (fun _ => (1 : ℝ≥0∞)) z
  let K (q : ℕ) := ENNReal.ofReal ((c (q+1))^(-(2-d)))
  let w (m : ℕ) := (a+r (m+1))^(-β)
  let M (m q : ℕ) := min ((r m)^3) (min ((c q)^3) ((r m)^3*(c q)^3/u^3))
  have hr (m) : 0 < r m := by dsimp [r]; positivity
  have hc (q) : 0 < c q := by dsimp [c]; positivity
  have hBm (q) : MeasurableSet (B q) :=
    measurableSet_le (measurable_fst.sub measurable_const).norm measurable_const
  have hg : Measurable g :=
    ((measurable_const.add hY).pow_const _).ennreal_ofReal.indicator
      (hG.inter (measurableSet_le hY measurable_const))
  have hTm (q) : Measurable (T q) := measurable_const.indicator (hBm q)
  have hball (q) : (∫⁻ z, g z * T q z ∂μ) ≤
      ∑' m : ℕ, ENNReal.ofReal (w m) * ENNReal.ofReal (C*M m q) := by
    have hzero : μ ((G ∩ B q) ∩ {z | Y z ≤ 0}) = 0 := by
      have h := hB 0 (c q) le_rfl (hc q).le
      simp [min_eq_right (pow_nonneg (hc q).le 3)] at h
      exact h
    have hident : ∀ z : Phase, g z * T q z =
        ENNReal.ofReal ((a+Y z)^(-β)) *
          ((G ∩ B q) ∩ {z | Y z ≤ L}).indicator (fun _ => (1 : ℝ≥0∞)) z := by
      intro z
      by_cases h1 : z ∈ G <;> by_cases h2 : z ∈ B q <;> by_cases h3 : Y z ≤ L <;>
        simp [g, T, h1, h2, h3]
    simp_rw [hident]
    refine (lintegral_ofReal_rpow_indicator_le_tsum
      (μ := μ) (G := G ∩ B q) (hG.inter (hBm q)) hY hY₀ ha hL hβ hzero).trans ?_
    apply tsum_le_tsum
    intro m
    exact mul_le_mul' le_rfl (hB (r m) (c q) (hr m).le (hc q).le)
  have hkernel (z : Phase) : ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖ ≤
      1 + ∑' q : ℕ, K q * T q z := by
    refine (kernel_shell_pointwise_one hα hαd hd1 (position z - ζ)).trans_eq ?_
    rw [ENNReal.ofReal_one]
    congr 1
    apply tsum_congr
    intro q
    by_cases hz : z ∈ B q
    · have hm : position z-ζ ∈ {y : Pos | ‖y‖ ≤ c q} := hz
      rw [indicator_of_mem hm]
      simp [T, hz, K, c]
    · have hm : position z-ζ ∉ {y : Pos | ‖y‖ ≤ c q} := hz
      rw [indicator_of_notMem hm]
      simp [T, hz]
  have hpoint (z : Phase) : g z * ENNReal.ofReal ‖rieszKernel α (position z-ζ)‖ ≤
      g z + ∑' q : ℕ, K q * (g z * T q z) := by
    refine (mul_le_mul' le_rfl (hkernel z)).trans_eq ?_
    rw [mul_add, mul_one, ← ENNReal.tsum_mul_left]
    congr 1
    exact tsum_congr fun q => by ac_rfl
  have hsum :
      (∑' q : ℕ, K q * ∫⁻ z, g z * T q z ∂μ) ≤
        ENNReal.ofReal (C *
          ∑' m : ℕ, w m * ∑' q : ℕ, spatialSummand d (r m) u q) := by
    refine (tsum_le_tsum (fun q => mul_le_mul' le_rfl (hball q))).trans_eq ?_
    simp_rw [← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    have hterm (m q : ℕ) :
        K q * (ENNReal.ofReal (w m) * ENNReal.ofReal (C * M m q)) =
          ENNReal.ofReal C * (ENNReal.ofReal (w m) * ENNReal.ofReal (spatialSummand d (r m) u q)) := by
      rw [ENNReal.ofReal_mul hC, spatialSummand, ENNReal.ofReal_mul (by positivity)]
      dsimp [K, c, M]
      ac_rfl
    simp_rw [hterm, ENNReal.tsum_mul_left]
    have hsp (m) : (∑' q : ℕ, ENNReal.ofReal (spatialSummand d (r m) u q)) =
        ENNReal.ofReal (∑' q : ℕ, spatialSummand d (r m) u q) :=
      (ENNReal.ofReal_tsum_of_nonneg (spatialSummand_nonneg (hr m).le hu)
        (summable_spatialSummand hd hd1 (hr m) hu)).symm
    simp_rw [hsp]
    have hw (m) : 0 ≤ w m := by dsimp [w]; positivity
    simp_rw [← ENNReal.ofReal_mul (hw _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun m => mul_nonneg (hw m) (tsum_nonneg (spatialSummand_nonneg (hr m).le hu)))
      (summable_weighted_double_sum hd hd1 ha hL hL1 hu hu1 hβ), ← ENNReal.ofReal_mul hC]
  refine (lintegral_mono hpoint).trans ?_
  have hgm (q : ℕ) : Measurable (fun z => g z * T q z) := hg.mul (hTm q)
  have hkm (q : ℕ) : AEMeasurable (fun z => K q * (g z * T q z)) μ :=
    (measurable_const.mul (hgm q)).aemeasurable
  rw [lintegral_add_left hg, lintegral_tsum hkm]
  have he (q : ℕ) : (∫⁻ z, K q * (g z * T q z) ∂μ) = K q * ∫⁻ z, g z * T q z ∂μ :=
    lintegral_const_mul _ (hgm q)
  simp_rw [he]
  exact add_le_add le_rfl hsum

end RieszChaos.ProofsB
