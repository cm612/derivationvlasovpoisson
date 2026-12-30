module

public import RieszChaos.ProofsB.SoftBetaContinuity
public import RieszChaos.Soft.Trajectory
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Deterministic estimates for `sof_process_limit`

Elementary bounds on the weight `t (1 + |log t|)` appearing in the forward
input, and the uniform linearisation of `β` at `0` which gives the uniform
convergence of the initial-layer mean `ℓ_N β(u/ℓ_N) → κ u` on `[0,M]`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal

namespace RieszChaos.ProofsB

/-- `t (1 + |log t|) = t + |t log t|` for `t ≥ 0`. -/
lemma sof_tlog_eq {t : ℝ} (ht : 0 ≤ t) :
    t * (1 + |Real.log t|) = t + |t * Real.log t| := by
  rw [abs_mul, abs_of_nonneg ht]
  ring

/-- The weight `t (1 + |log t|)` is bounded on `[0,T]` by `2 + T + T²`. -/
lemma sof_tlog_bound {T t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    t * (1 + |Real.log t|) ≤ 2 + T + T ^ 2 := by
  have hT : 0 ≤ T := ht0.trans htT
  rcases eq_or_lt_of_le ht0 with h0 | hpos
  · rw [← h0, zero_mul]
    nlinarith [sq_nonneg T]
  · rcases le_or_gt t 1 with h1 | h1
    · have hl : |Real.log t * t| < 1 := Real.abs_log_mul_self_lt t hpos h1
      have hl' : |t * Real.log t| < 1 := by rw [mul_comm]; exact hl
      rw [sof_tlog_eq ht0]
      linarith [sq_nonneg T]
    · have hlog : Real.log t ≤ t := by
        linarith [Real.log_le_sub_one_of_pos hpos]
      have hlog0 : 0 ≤ Real.log t := Real.log_nonneg h1.le
      rw [abs_of_nonneg hlog0]
      have h2 : t * Real.log t ≤ t * t := mul_le_mul_of_nonneg_left hlog hpos.le
      have h3 : t * t ≤ T * T := mul_le_mul htT htT hpos.le hT
      have e2 : t * (1 + Real.log t) = t + t * Real.log t := by ring
      rw [e2]
      nlinarith [sq_nonneg T]

/-- Smallness of `t (1 + |log t|)` near `0`. -/
lemma sof_tlog_small {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 ≤ s → s < δ → s * (1 + |Real.log s|) < η := by
  have hc : Continuous (fun s : ℝ => s + |s * Real.log s|) :=
    continuous_id.add (continuous_abs.comp Real.continuous_mul_log)
  have h0 : Tendsto (fun s : ℝ => s + |s * Real.log s|) (𝓝 0) (𝓝 (0 + |0 * Real.log 0|)) :=
    hc.tendsto 0
  simp only [zero_mul, abs_zero, zero_add] at h0
  have hev : ∀ᶠ s : ℝ in 𝓝 0, s + |s * Real.log s| < η := h0.eventually (gt_mem_nhds hη)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨δ, hδ, fun s hs0 hsδ => ?_⟩
  have hd : dist s 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs0]
    exact hsδ
  rw [sof_tlog_eq hs0]
  exact hball hd

/-- Linearisation of `β` at `0`, uniform in `s`: `|β(s) − κ s| ≤ ε s` for
small `s ≥ 0`. -/
lemma sof_beta_lin {T0 : ℝ} {f : ℝ → Phase → ℝ} (hf : SoftProfileCoulomb T0 f)
    (hT0 : 0 < T0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ T0 ∧ ∀ s : ℝ, 0 ≤ s → s < δ →
      |softBeta f s - softKappa f * s| ≤ ε * s := by
  have hcI : ContinuousOn (landauCoefficient f) (softTimeInterval T0) :=
    continuousOn_landauCoefficientAux hf hT0
  have h0 : (0:ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, hT0.le⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.1 (hcI 0 h0) (ε / Real.pi)
    (by positivity)
  refine ⟨min δ T0, lt_min hδ hT0, min_le_right _ _, fun s hs0 hsδ => ?_⟩
  have hsT : s ≤ T0 := (lt_of_lt_of_le hsδ (min_le_right _ _)).le
  have hsδ' : s < δ := lt_of_lt_of_le hsδ (min_le_left _ _)
  have hsub : Set.uIcc (0:ℝ) s ⊆ softTimeInterval T0 := by
    rw [Set.uIcc_of_le hs0]
    exact Icc_subset_Icc le_rfl hsT
  have hI : IntervalIntegrable (landauCoefficient f) volume 0 s :=
    (hcI.mono hsub).intervalIntegrable
  have hsI : ∀ r ∈ Set.uIoc (0:ℝ) s, ‖landauCoefficient f r - landauCoefficient f 0‖ ≤ ε / Real.pi := by
    intro r hr
    rw [Set.uIoc_of_le hs0] at hr
    have hr' : r ∈ softTimeInterval T0 := ⟨hr.1.le, hr.2.trans hsT⟩
    have hd : dist r 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1.le]
      exact lt_of_le_of_lt hr.2 hsδ'
    have := hball hr' hd
    rw [← dist_eq_norm]
    exact this.le
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hsI
  have heq : softBeta f s - softKappa f * s
      = Real.pi * ∫ r in (0)..s, (landauCoefficient f r - landauCoefficient f 0) := by
    unfold softBeta softKappa
    rw [intervalIntegral.integral_sub hI intervalIntegrable_const]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [heq, abs_mul, abs_of_pos hpi]
  rw [Real.norm_eq_abs] at hint
  calc Real.pi * |∫ r in (0)..s, (landauCoefficient f r - landauCoefficient f 0)|
      ≤ Real.pi * (ε / Real.pi * |s - 0|) := mul_le_mul_of_nonneg_left hint hpi.le
    _ = ε * s := by
      rw [sub_zero, abs_of_nonneg hs0]
      field_simp

/-- Uniform convergence of the initial-layer leading mean: for `M > 0`,
`ℓ_N β(u/ℓ_N) → κ u` uniformly in `u ∈ [0,M]`. -/
lemma sof_layer_beta_unif {σ T0 : ℝ} {f : ℝ → Phase → ℝ} (hf : SoftProfileCoulomb T0 f)
    (hT0 : 0 < T0) (hσ : 0 < σ) {M : ℝ} (hM : 0 < M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ u ∈ Icc (0:ℝ) M,
      |softLogScale σ N * softBeta f (u / softLogScale σ N) - softKappa f * u| ≤ ε := by
  obtain ⟨δ, hδ, hδT, hlin⟩ := sof_beta_lin hf hT0 (ε := ε / (2 * M)) (by positivity)
  have hℓ := tendsto_softLogScale_atTop hσ
  filter_upwards [hℓ.eventually_ge_atTop (M / δ + 1)] with N hN u hu
  set ℓ := softLogScale σ N with hℓdef
  have hℓpos : 0 < ℓ := by
    have : 0 ≤ M / δ := by positivity
    linarith
  have hMδ : M / δ < ℓ := by linarith
  have hMlt : M < ℓ * δ := (div_lt_iff₀ hδ).1 hMδ
  have hs : u / ℓ < δ := by
    rw [div_lt_iff₀ hℓpos]
    nlinarith [hu.2]
  have hs0 : 0 ≤ u / ℓ := div_nonneg hu.1 hℓpos.le
  have hlinu := hlin (u / ℓ) hs0 hs
  have e : softKappa f * u = ℓ * (softKappa f * (u / ℓ)) := by
    field_simp
  rw [e, ← mul_sub, abs_mul, abs_of_pos hℓpos]
  calc ℓ * |softBeta f (u / ℓ) - softKappa f * (u / ℓ)|
      ≤ ℓ * (ε / (2 * M) * (u / ℓ)) := mul_le_mul_of_nonneg_left hlinu hℓpos.le
    _ = ε * u / (2 * M) := by field_simp
    _ ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hu.2, hε]

end RieszChaos.ProofsB
