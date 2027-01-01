module

public import VPFPChaos.Tracking.A4.A4StartContinuity

/-!
# A4 support: continuity of the endpoint in the starting time

Using the cocycle identity and the short-time integral equations, the endpoint
`trkA4_end Φ w s t z` is continuous in `s ∈ [0,t]` for every fixed noise path `w`,
phase `z` and terminal time `t ∈ [0,T]`.  Together with the Carathéodory joint
measurability lemma this yields joint measurability in `(s,z,w)` without assuming
joint measurability in `s` in the frozen `trkA4_Flow` structure.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.S2

/-- The noise path `r ↦ noiseAt w r` is continuous. -/
lemma trkA4_noiseAt_continuous (w : C(ℝ≥0, Pos)) :
    Continuous (fun r : ℝ => noiseAt w r) := by
  unfold noiseAt
  exact w.continuous.comp continuous_real_toNNReal

/-- Uniform velocity bound along any reference path on `[s,t]`. -/
lemma trkA4_velocity_bound_on
    {T C₀ ν : ℝ} (_hT : 0 ≤ T) (hC₀ : 0 ≤ C₀)
    {E : ℝ → Pos → Pos}
    (hE_bdd : ∀ r ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E r x‖ ≤ C₀)
    {s t : ℝ} {z : Phase} {p : C(ℝ≥0, Pos)} {γ : ℝ → Phase}
    (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (hγ : trkA4_IsRefFrom ν E s t z p γ)
    {B : ℝ} (hB : ∀ r ∈ Icc (0 : ℝ) T, ‖noiseAt p r‖ ≤ B) :
    ∀ u ∈ Icc s t,
      ‖(γ u).2‖ ≤ ‖z.2‖ + C₀ * T + 2 * Real.sqrt (2 * ν) * B := by
  intro u hu
  have hsT : s ≤ T := hst.trans htT
  have huT : u ∈ Icc (0 : ℝ) T := ⟨hs.trans hu.1, hu.2.trans htT⟩
  have hint : IntervalIntegrable (fun r => E r (γ r).1) volume s u :=
    hγ.integrable.mono_set (by
      rw [uIcc_of_le hu.1, uIcc_of_le hst]
      exact Icc_subset_Icc le_rfl hu.2)
  have hnorm_int : ‖∫ r in s..u, E r (γ r).1‖ ≤
      ∫ r in s..u, ‖E r (γ r).1‖ :=
    intervalIntegral.norm_integral_le_integral_norm hu.1
  have hEint : (∫ r in s..u, ‖E r (γ r).1‖) ≤ C₀ * (u - s) := by
    have hconst : IntervalIntegrable (fun _ : ℝ => C₀) volume s u :=
      intervalIntegrable_const
    have hmono : ∀ r ∈ Icc s u, ‖E r (γ r).1‖ ≤ C₀ := by
      intro r hr
      have hrT : r ∈ Icc (0 : ℝ) T := ⟨hs.trans hr.1, (hr.2.trans hu.2).trans htT⟩
      exact hE_bdd r hrT (γ r).1
    have := intervalIntegral.integral_mono_on hu.1 hint.norm hconst hmono
    calc (∫ r in s..u, ‖E r (γ r).1‖) ≤ ∫ _r in s..u, C₀ := this
      _ = C₀ * (u - s) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
  have hdrift : ‖∫ r in s..u, E r (γ r).1‖ ≤ C₀ * T := by
    have h1 : ‖∫ r in s..u, E r (γ r).1‖ ≤ C₀ * (u - s) := hnorm_int.trans hEint
    have h2 : C₀ * (u - s) ≤ C₀ * T :=
      mul_le_mul_of_nonneg_left (by linarith [hu.2, htT, hs.trans hu.1]) hC₀
    exact h1.trans h2
  have hnoise : ‖Real.sqrt (2 * ν) • (noiseAt p u - noiseAt p s)‖ ≤
      2 * Real.sqrt (2 * ν) * B := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h1 : ‖noiseAt p u - noiseAt p s‖ ≤ ‖noiseAt p u‖ + ‖noiseAt p s‖ :=
      norm_sub_le _ _
    have huB := hB u huT
    have hsB := hB s ⟨hs, hsT⟩
    have h2 : ‖noiseAt p u - noiseAt p s‖ ≤ 2 * B := by linarith
    calc Real.sqrt (2 * ν) * ‖noiseAt p u - noiseAt p s‖
        ≤ Real.sqrt (2 * ν) * (2 * B) :=
          mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
      _ = 2 * Real.sqrt (2 * ν) * B := by ring
  calc ‖(γ u).2‖
      = ‖z.2 + (∫ r in s..u, E r (γ r).1) +
          Real.sqrt (2 * ν) • (noiseAt p u - noiseAt p s)‖ := by
        rw [hγ.velocity u hu]
    _ ≤ ‖z.2‖ + ‖∫ r in s..u, E r (γ r).1‖ +
          ‖Real.sqrt (2 * ν) • (noiseAt p u - noiseAt p s)‖ := by
        have h1 : ‖z.2 + (∫ r in s..u, E r (γ r).1)‖ ≤
            ‖z.2‖ + ‖∫ r in s..u, E r (γ r).1‖ := norm_add_le _ _
        have h2 : ‖z.2 + (∫ r in s..u, E r (γ r).1) +
            Real.sqrt (2 * ν) • (noiseAt p u - noiseAt p s)‖ ≤
            ‖z.2 + (∫ r in s..u, E r (γ r).1)‖ +
              ‖Real.sqrt (2 * ν) • (noiseAt p u - noiseAt p s)‖ := norm_add_le _ _
        linarith
    _ ≤ ‖z.2‖ + C₀ * T + 2 * Real.sqrt (2 * ν) * B := by linarith

/-- Explicit short-time bound for the endpoint starting at time `s` and ending at
`s₀`, in terms of `s₀ - s` and the noise increment. -/
lemma trkA4_end_short_bound
    {T C₀ ν : ℝ} (hT : 0 ≤ T) (hC₀ : 0 ≤ C₀)
    {E : ℝ → Pos → Pos}
    (_hE_meas : Measurable (fun p : ℝ × Pos => E p.1 p.2))
    (hE_bdd : ∀ r ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E r x‖ ≤ C₀)
    (_hE_lip : ∀ r ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E r x - E r y‖ ≤ C₀ * ‖x - y‖)
    {W : Measure C(ℝ≥0, Pos)}
    {Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase}
    (hΦ : trkA4_Flow ν T E W Φ)
    (w : C(ℝ≥0, Pos)) (z : Phase)
    {s s₀ : ℝ} (hs : 0 ≤ s) (hss₀ : s ≤ s₀) (hs₀T : s₀ ≤ T)
    {B : ℝ} (hB : ∀ r ∈ Icc (0 : ℝ) T, ‖noiseAt w r‖ ≤ B) :
    ‖trkA4_end Φ w s s₀ z - z‖ ≤
      max ((‖z.2‖ + C₀ * T + 2 * Real.sqrt (2 * ν) * B) * (s₀ - s))
        (C₀ * (s₀ - s) + Real.sqrt (2 * ν) * ‖noiseAt w s₀ - noiseAt w s‖) := by
  classical
  let γ : ℝ → Phase := Φ s s₀ z w
  have hγ : trkA4_IsRefFrom ν E s s₀ z w γ :=
    hΦ.isRefFrom s s₀ hs hss₀ hs₀T z w
  have hend : trkA4_end Φ w s s₀ z = γ s₀ := rfl
  rw [hend]
  have hcontr : ContinuousOn γ (Icc s s₀) := hγ.continuousOn
  have hγ2_int : IntervalIntegrable (fun r : ℝ => (γ r).2) volume s s₀ :=
    ((continuous_snd.comp_continuousOn hcontr).intervalIntegrable_of_Icc hss₀)
  have hvel_bound : ∀ r ∈ Icc s s₀,
      ‖(γ r).2‖ ≤ ‖z.2‖ + C₀ * T + 2 * Real.sqrt (2 * ν) * B :=
    trkA4_velocity_bound_on hT hC₀ hE_bdd hs hss₀ hs₀T hγ hB
  -- position difference
  have hpos_bound : ‖(γ s₀).1 - z.1‖ ≤
      (‖z.2‖ + C₀ * T + 2 * Real.sqrt (2 * ν) * B) * (s₀ - s) := by
    have hpeq : (γ s₀).1 - z.1 = ∫ r in s..s₀, (γ r).2 := by
      rw [hγ.position s₀ ⟨hss₀, le_rfl⟩]
      abel
    rw [hpeq]
    calc ‖∫ r in s..s₀, (γ r).2‖
        ≤ ∫ r in s..s₀, ‖(γ r).2‖ :=
          intervalIntegral.norm_integral_le_integral_norm hss₀
      _ ≤ ∫ _r in s..s₀, (‖z.2‖ + C₀ * T + 2 * Real.sqrt (2 * ν) * B) :=
          intervalIntegral.integral_mono_on hss₀ hγ2_int.norm
            intervalIntegrable_const hvel_bound
      _ = (‖z.2‖ + C₀ * T + 2 * Real.sqrt (2 * ν) * B) * (s₀ - s) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
  -- velocity difference
  have hvel_bound_end : ‖(γ s₀).2 - z.2‖ ≤
      C₀ * (s₀ - s) + Real.sqrt (2 * ν) * ‖noiseAt w s₀ - noiseAt w s‖ := by
    have hv := hγ.velocity s₀ ⟨hss₀, le_rfl⟩
    have hEq : (γ s₀).2 - z.2 = (∫ r in s..s₀, E r (γ r).1) +
        Real.sqrt (2 * ν) • (noiseAt w s₀ - noiseAt w s) := by
      rw [hv]
      abel
    rw [hEq]
    have hint : IntervalIntegrable (fun r => E r (γ r).1) volume s s₀ := hγ.integrable
    have hnorm_int : ‖∫ r in s..s₀, E r (γ r).1‖ ≤
        ∫ r in s..s₀, ‖E r (γ r).1‖ :=
      intervalIntegral.norm_integral_le_integral_norm hss₀
    have hEint : (∫ r in s..s₀, ‖E r (γ r).1‖) ≤ C₀ * (s₀ - s) := by
      have hconst : IntervalIntegrable (fun _ : ℝ => C₀) volume s s₀ :=
        intervalIntegrable_const
      have hmono : ∀ r ∈ Icc s s₀, ‖E r (γ r).1‖ ≤ C₀ := by
        intro r hr
        have hrT : r ∈ Icc (0 : ℝ) T := ⟨hs.trans hr.1, hr.2.trans hs₀T⟩
        exact hE_bdd r hrT (γ r).1
      have := intervalIntegral.integral_mono_on hss₀ hint.norm hconst hmono
      calc (∫ r in s..s₀, ‖E r (γ r).1‖) ≤ ∫ _r in s..s₀, C₀ := this
        _ = C₀ * (s₀ - s) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
            ring
    have hnoise : ‖Real.sqrt (2 * ν) • (noiseAt w s₀ - noiseAt w s)‖ =
        Real.sqrt (2 * ν) * ‖noiseAt w s₀ - noiseAt w s‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc ‖(∫ r in s..s₀, E r (γ r).1) +
          Real.sqrt (2 * ν) • (noiseAt w s₀ - noiseAt w s)‖
        ≤ ‖∫ r in s..s₀, E r (γ r).1‖ +
            ‖Real.sqrt (2 * ν) • (noiseAt w s₀ - noiseAt w s)‖ := norm_add_le _ _
      _ ≤ C₀ * (s₀ - s) + Real.sqrt (2 * ν) * ‖noiseAt w s₀ - noiseAt w s‖ := by
          rw [hnoise]
          have h1 : ‖∫ r in s..s₀, E r (γ r).1‖ ≤ C₀ * (s₀ - s) :=
            hnorm_int.trans hEint
          linarith
  have hnorm : ‖γ s₀ - z‖ =
      max ‖(γ s₀).1 - z.1‖ ‖(γ s₀).2 - z.2‖ := by
    rw [Prod.norm_def]
    rfl
  rw [hnorm]
  have hpos_le : ‖(γ s₀).1 - z.1‖ ≤
      max ((‖z.2‖ + C₀ * T + 2 * Real.sqrt (2 * ν) * B) * (s₀ - s))
        (C₀ * (s₀ - s) + Real.sqrt (2 * ν) * ‖noiseAt w s₀ - noiseAt w s‖) :=
    hpos_bound.trans (le_max_left _ _)
  have hvel_le : ‖(γ s₀).2 - z.2‖ ≤
      max ((‖z.2‖ + C₀ * T + 2 * Real.sqrt (2 * ν) * B) * (s₀ - s))
        (C₀ * (s₀ - s) + Real.sqrt (2 * ν) * ‖noiseAt w s₀ - noiseAt w s‖) :=
    hvel_bound_end.trans (le_max_right _ _)
  exact max_le hpos_le hvel_le

/-- Continuity in the starting time `s ∈ [0,t]` of the A4 endpoint, for fixed noise
path `w`, phase `z` and terminal time `t ≤ T`. -/
lemma trkA4_end_continuous_start
    {T C₀ ν : ℝ} (hT : 0 ≤ T) (hν : 0 ≤ ν) (hC₀ : 0 ≤ C₀)
    {E : ℝ → Pos → Pos}
    (hE_meas : Measurable (fun p : ℝ × Pos => E p.1 p.2))
    (hE_bdd : ∀ r ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E r x‖ ≤ C₀)
    (hE_lip : ∀ r ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E r x - E r y‖ ≤ C₀ * ‖x - y‖)
    {W : Measure C(ℝ≥0, Pos)}
    {Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase}
    (hΦ : trkA4_Flow ν T E W Φ)
    (w : C(ℝ≥0, Pos)) (z : Phase) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    ContinuousOn (fun s : ℝ => trkA4_end Φ w s t z) (Icc (0 : ℝ) t) := by
  classical
  rw [Metric.continuousOn_iff]
  intro s₀ hs₀ ε hε
  have hs₀0 : 0 ≤ s₀ := hs₀.1
  have hs₀t : s₀ ≤ t := hs₀.2
  have hS_nn : 0 ≤ Real.sqrt (2 * ν) := Real.sqrt_nonneg _
  obtain ⟨B, hB0, hB⟩ := trkA4_noise_bound w (T := T)
  let K : ℝ := Real.exp ((max 1 C₀) * T)
  have hKpos : 0 < K := Real.exp_pos _
  have hKnn : 0 ≤ K := hKpos.le
  let Vmax : ℝ := ‖z.2‖ + C₀ * T + 2 * Real.sqrt (2 * ν) * B
  have hVmax_nn : 0 ≤ Vmax := by
    dsimp [Vmax]
    have hdrift : 0 ≤ C₀ * T := mul_nonneg hC₀ hT
    have hnoise : 0 ≤ 2 * Real.sqrt (2 * ν) * B := by positivity
    linarith [norm_nonneg z.2]
  let η : ℝ := ε / (2 * K)
  have hηpos : 0 < η := by
    dsimp [η]
    positivity
  -- right-hand bound from cocycle and phase Lipschitz
  let γ₀ : ℝ → Phase := Φ s₀ t z w
  have hγ₀ : trkA4_IsRefFrom ν E s₀ t z w γ₀ :=
    hΦ.isRefFrom s₀ t hs₀0 hs₀t htT z w
  have hγ₀_s₀ : γ₀ s₀ = z := hγ₀.start
  have hγ₀_cont : ContinuousOn γ₀ (Icc s₀ t) := hγ₀.continuousOn
  have hcont_at : ContinuousWithinAt γ₀ (Icc s₀ t) s₀ :=
    hγ₀_cont.continuousWithinAt ⟨le_rfl, hs₀t⟩
  rw [Metric.continuousWithinAt_iff] at hcont_at
  obtain ⟨δR, hδRpos, hδR⟩ := hcont_at η hηpos
  -- left-hand bound from short-time estimate and noise continuity
  let A : ℝ := Vmax + C₀ + 1
  have hApos : 0 < A := by
    dsimp [A]
    linarith [hVmax_nn, hC₀]
  let δLin : ℝ := η / (2 * A)
  have hδLinpos : 0 < δLin := by
    dsimp [δLin]
    positivity
  have hnoise_cont : ContinuousAt (fun s : ℝ => noiseAt w s) s₀ :=
    (trkA4_noiseAt_continuous w).continuousAt
  rw [Metric.continuousAt_iff] at hnoise_cont
  obtain ⟨δN, hδNpos, hδN⟩ := hnoise_cont (η / (2 * (Real.sqrt (2 * ν) + 1)))
    (by positivity)
  let δL : ℝ := min δLin δN
  have hδLpos : 0 < δL := lt_min hδLinpos hδNpos
  let δ : ℝ := min δL δR
  have hδpos : 0 < δ := lt_min hδLpos hδRpos
  refine ⟨δ, hδpos, ?_⟩
  intro s hsI hdist
  have hs : 0 ≤ s := hsI.1
  have hst : s ≤ t := hsI.2
  have hsT : s ≤ T := hst.trans htT
  have hdistL : dist s s₀ < δL := (hdist.trans_le (min_le_left _ _))
  have hdistR : dist s s₀ < δR := (hdist.trans_le (min_le_right _ _))
  have hdistLin : dist s s₀ < δLin := hdistL.trans_le (min_le_left _ _)
  have hdistN : dist s s₀ < δN := hdistL.trans_le (min_le_right _ _)
  -- final norm bound
  rw [dist_eq_norm]
  by_cases hss₀ : s ≤ s₀
  · -- left side: first the short endpoint is close to `z`
    have hshort := trkA4_end_short_bound (E := E) (Φ := Φ) hT hC₀
      hE_meas hE_bdd hE_lip hΦ w z hs hss₀ (hs₀t.trans htT) hB
    have hnoise_close : Real.sqrt (2 * ν) * ‖noiseAt w s₀ - noiseAt w s‖ ≤ η / 2 := by
      have h1 := hδN hdistN
      rw [dist_eq_norm] at h1
      have h1' : ‖noiseAt w s₀ - noiseAt w s‖ <
          η / (2 * (Real.sqrt (2 * ν) + 1)) := by
        simpa [norm_sub_rev] using h1
      have hS1pos : 0 < Real.sqrt (2 * ν) + 1 := by linarith
      have h2 : (Real.sqrt (2 * ν) + 1) * ‖noiseAt w s₀ - noiseAt w s‖ < η / 2 := by
        calc (Real.sqrt (2 * ν) + 1) * ‖noiseAt w s₀ - noiseAt w s‖
            < (Real.sqrt (2 * ν) + 1) * (η / (2 * (Real.sqrt (2 * ν) + 1))) :=
              mul_lt_mul_of_pos_left h1' hS1pos
          _ = η / 2 := by field_simp [hS1pos.ne']
      have hmul : Real.sqrt (2 * ν) * ‖noiseAt w s₀ - noiseAt w s‖ ≤
          (Real.sqrt (2 * ν) + 1) * ‖noiseAt w s₀ - noiseAt w s‖ := by
        gcongr
        linarith
      exact hmul.trans h2.le
    have hlin_close : (s₀ - s) * A < η / 2 := by
      rw [Real.dist_eq] at hdistLin
      have hnonpos : s - s₀ ≤ 0 := sub_nonpos.mpr hss₀
      have habs : |s - s₀| = s₀ - s := by
        rw [abs_of_nonpos hnonpos]
        ring
      rw [habs] at hdistLin
      have hA : (s₀ - s) * A < δLin * A :=
        mul_lt_mul_of_pos_right hdistLin hApos
      have hcalc : δLin * A = η / 2 := by
        dsimp [δLin]
        field_simp [hApos.ne']
      exact hA.trans_eq hcalc
    have hshort_lt : ‖trkA4_end Φ w s s₀ z - z‖ < η := by
      refine hshort.trans_lt (max_lt ?_ ?_)
      · have hle : Vmax * (s₀ - s) ≤ (s₀ - s) * A := by
          dsimp [A]
          nlinarith [hVmax_nn, hC₀, sub_nonneg.mpr hss₀]
        have h1 : Vmax * (s₀ - s) ≤ (s₀ - s) * A := by
          simpa [mul_comm] using hle
        have h2 : Vmax * (s₀ - s) < η / 2 := lt_of_le_of_lt h1 hlin_close
        linarith
      · have hle : C₀ * (s₀ - s) ≤ (s₀ - s) * A := by
          dsimp [A]
          nlinarith [hVmax_nn, hC₀, sub_nonneg.mpr hss₀]
        have h1 : C₀ * (s₀ - s) < η / 2 := lt_of_le_of_lt hle hlin_close
        linarith
    -- use cocycle at `s₀` and phase Lipschitz at time `s₀`
    have hcocy := trkA4_end_cocycle hT hν hE_meas hE_bdd hE_lip hΦ w
      hs hss₀ hs₀t htT z
    have hlip := trkA4_path_lip_start hT hν hC₀ hE_meas hE_bdd hE_lip
      hs₀0 hs₀t htT
      (hΦ.isRefFrom s₀ t hs₀0 hs₀t htT
        (trkA4_end Φ w s s₀ z) w)
      (hΦ.isRefFrom s₀ t hs₀0 hs₀t htT z w)
    have hKbound : ‖trkA4_end Φ w s t z - trkA4_end Φ w s₀ t z‖ ≤
        K * ‖trkA4_end Φ w s s₀ z - z‖ := by
      calc ‖trkA4_end Φ w s t z - trkA4_end Φ w s₀ t z‖
          = ‖trkA4_end Φ w s₀ t (trkA4_end Φ w s s₀ z) -
              trkA4_end Φ w s₀ t z‖ := by rw [hcocy]
        _ ≤ K * ‖trkA4_end Φ w s s₀ z - z‖ := hlip
    have hlt : K * ‖trkA4_end Φ w s s₀ z - z‖ < K * η :=
      mul_lt_mul_of_pos_left hshort_lt hKpos
    have hηK : K * η = ε / 2 := by
      dsimp [η]
      field_simp [hKpos.ne']
    calc ‖trkA4_end Φ w s t z - trkA4_end Φ w s₀ t z‖
        ≤ K * ‖trkA4_end Φ w s s₀ z - z‖ := hKbound
      _ < K * η := hlt
      _ = ε / 2 := hηK
      _ < ε := by linarith
  · -- right side: use cocycle at `s` and the path value at time `s`
    have hs₀s : s₀ ≤ s := le_of_not_ge hss₀
    have hcocy := trkA4_end_cocycle hT hν hE_meas hE_bdd hE_lip hΦ w
      hs₀0 hs₀s hst htT z
    have hlip := trkA4_path_lip_start hT hν hC₀ hE_meas hE_bdd hE_lip
      hs hst htT
      (hΦ.isRefFrom s t hs hst htT z w)
      (hΦ.isRefFrom s t hs hst htT
        (trkA4_end Φ w s₀ s z) w)
    have hshort_eq : trkA4_end Φ w s₀ s z = (Φ s₀ t z w) s :=
      trkA4_end_eq_path_time hT hν hE_meas hE_bdd hE_lip hΦ w
        hs₀0 hs₀s hst htT z
    have hclose : ‖z - trkA4_end Φ w s₀ s z‖ < η := by
      have hsI' : s ∈ Icc s₀ t := ⟨hs₀s, hst⟩
      have hdist' := hδR hsI' hdistR
      rw [dist_eq_norm, hγ₀_s₀] at hdist'
      rw [hshort_eq]
      have hsym : ‖z - (Φ s₀ t z w) s‖ = ‖(Φ s₀ t z w) s - z‖ :=
        norm_sub_rev _ _
      rw [hsym]
      exact hdist'
    have hKbound : ‖trkA4_end Φ w s t z - trkA4_end Φ w s₀ t z‖ ≤
        K * ‖z - trkA4_end Φ w s₀ s z‖ := by
      calc ‖trkA4_end Φ w s t z - trkA4_end Φ w s₀ t z‖
          = ‖trkA4_end Φ w s t z -
              trkA4_end Φ w s t (trkA4_end Φ w s₀ s z)‖ := by rw [hcocy]
        _ ≤ K * ‖z - trkA4_end Φ w s₀ s z‖ := by
            simpa only [trkA4_end] using hlip
    have hlt : K * ‖z - trkA4_end Φ w s₀ s z‖ < K * η :=
      mul_lt_mul_of_pos_left hclose hKpos
    have hηK : K * η = ε / 2 := by
      dsimp [η]
      field_simp [hKpos.ne']
    calc ‖trkA4_end Φ w s t z - trkA4_end Φ w s₀ t z‖
        ≤ K * ‖z - trkA4_end Φ w s₀ s z‖ := hKbound
      _ < K * η := hlt
      _ = ε / 2 := hηK
      _ < ε := by linarith

end VPFPChaos.Tracking.A4
