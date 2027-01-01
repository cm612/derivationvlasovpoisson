module

public import VPFPChaos.Tracking.A4.FlowAdapter

/-!
# A4 support: the velocity-Lipschitz bound `‖D_v X_{s,t}‖ ≲ h`

This is the first fixed-noise estimate used in `eq:back`.  For two reference
trajectories with the same initial position, the same noise and initial velocities
`v, v'`, the difference of positions at time `t` is at most `C (t-s) ‖v - v'‖` with
`C = exp(C₀ T²)`, uniformly in the noise, the endpoint times and the flow.  The proof
only uses the integral equation and the integral Grönwall inequality
`trkS2_gronwall_integral`; it does not differentiate the flow or the field.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.S2

/-- Integral Grönwall estimate for the position difference of two trajectories with the
same initial position and noise, and velocities differing by `v - v'`. -/
theorem trkA4_end_velocity_lipschitz {T C₀ ν : ℝ} (hT : 0 ≤ T) (_hν : 0 ≤ ν)
    {E : ℝ → Pos → Pos}
    (_hE_meas : Measurable (fun p : ℝ × Pos => E p.1 p.2))
    (hE_bdd : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀)
    (hE_lip : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖)
    {W : Measure C(ℝ≥0, Pos)}
    {Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase}
    (hΦ : trkA4_Flow ν T E W Φ)
    (p : C(ℝ≥0, Pos)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (x v v' : Pos) :
    ‖(trkA4_end Φ p s t (x, v)).1 - (trkA4_end Φ p s t (x, v')).1‖ ≤
      Real.exp (C₀ * T ^ 2) * (t - s) * ‖v - v'‖ := by
  classical
  have hC₀ : 0 ≤ C₀ := (norm_nonneg (E 0 0)).trans (hE_bdd 0 ⟨le_rfl, hT⟩ 0)
  have hh : 0 ≤ t - s := sub_nonneg.mpr hst
  have hhT : t - s ≤ T := by linarith
  let z : Phase := (x, v)
  let z' : Phase := (x, v')
  let γ : ℝ → Phase := Φ s t z p
  let γ' : ℝ → Phase := Φ s t z' p
  have hγ : trkA4_IsRefFrom ν E s t z p γ := hΦ.isRefFrom s t hs hst htT z p
  have hγ' : trkA4_IsRefFrom ν E s t z' p γ' := hΦ.isRefFrom s t hs hst htT z' p
  let η : ℝ → Pos := fun r => (γ r).2 - (γ' r).2
  let f : ℝ → ℝ := fun r => ‖(γ r).1 - (γ' r).1‖
  have hA : ‖v - v'‖ = ‖z.2 - z'.2‖ := rfl
  -- continuity and interval integrability on `[s,t]`
  have hcont_γ : ContinuousOn γ (Icc s t) := hγ.continuousOn
  have hcont_γ' : ContinuousOn γ' (Icc s t) := hγ'.continuousOn
  have hcont_η : ContinuousOn η (Icc s t) :=
    (continuous_snd.comp_continuousOn hcont_γ).sub
      (continuous_snd.comp_continuousOn hcont_γ')
  have hcont_f : ContinuousOn f (Icc s t) :=
    continuous_norm.comp_continuousOn ((continuous_fst.comp_continuousOn hcont_γ).sub
      (continuous_fst.comp_continuousOn hcont_γ'))
  have hcont_pos_sub : ∀ u ∈ Icc s t,
      ContinuousOn (fun r : ℝ => (γ r).1 - (γ' r).1) (Icc s u) := by
    intro u hu
    have hsub : Icc s u ⊆ Icc s t := Icc_subset_Icc le_rfl hu.2
    exact ((continuous_fst.comp_continuousOn hcont_γ).sub
      (continuous_fst.comp_continuousOn hcont_γ')).mono hsub
  -- difference equations
  have hpos_diff : ∀ u ∈ Icc s t,
      (γ u).1 - (γ' u).1 = ∫ r in s..u, η r := by
    intro u hu
    have huI : u ∈ Icc s t := hu
    have hintγ2 : IntervalIntegrable (fun r : ℝ => (γ r).2) volume s u := by
      have hc : ContinuousOn (fun r : ℝ => (γ r).2) (Icc s u) :=
        (continuous_snd.comp_continuousOn hcont_γ).mono
          (Icc_subset_Icc le_rfl hu.2)
      exact hc.intervalIntegrable_of_Icc hu.1
    have hintγ'2 : IntervalIntegrable (fun r : ℝ => (γ' r).2) volume s u := by
      have hc : ContinuousOn (fun r : ℝ => (γ' r).2) (Icc s u) :=
        (continuous_snd.comp_continuousOn hcont_γ').mono
          (Icc_subset_Icc le_rfl hu.2)
      exact hc.intervalIntegrable_of_Icc hu.1
    have h1 := hγ.position u huI
    have h2 := hγ'.position u huI
    calc (γ u).1 - (γ' u).1
        = (z.1 + ∫ r in s..u, (γ r).2) - (z'.1 + ∫ r in s..u, (γ' r).2) := by rw [h1, h2]
      _ = ∫ r in s..u, η r := by
          rw [intervalIntegral.integral_sub hintγ2 hintγ'2]
          abel
  have heta_diff : ∀ u ∈ Icc s t,
      η u = (v - v') + ∫ r in s..u, (E r (γ r).1 - E r (γ' r).1) := by
    intro u hu
    have h1 := hγ.velocity u hu
    have h2 := hγ'.velocity u hu
    have hintγ : IntervalIntegrable (fun r => E r (γ r).1) volume s u :=
      hγ.integrable.mono_set (by
        rw [uIcc_of_le hu.1, uIcc_of_le hst]
        exact Icc_subset_Icc le_rfl hu.2)
    have hintγ' : IntervalIntegrable (fun r => E r (γ' r).1) volume s u :=
      hγ'.integrable.mono_set (by
        rw [uIcc_of_le hu.1, uIcc_of_le hst]
        exact Icc_subset_Icc le_rfl hu.2)
    have hnoise : Real.sqrt (2 * ν) • (noiseAt p u - noiseAt p s) -
        Real.sqrt (2 * ν) • (noiseAt p u - noiseAt p s) = 0 := by abel
    calc η u = (γ u).2 - (γ' u).2 := rfl
      _ = (z.2 + (∫ r in s..u, E r (γ r).1) +
            Real.sqrt (2 * ν) • (noiseAt p u - noiseAt p s)) -
          (z'.2 + (∫ r in s..u, E r (γ' r).1) +
            Real.sqrt (2 * ν) • (noiseAt p u - noiseAt p s)) := by rw [h1, h2]
      _ = (z.2 - z'.2) + ((∫ r in s..u, E r (γ r).1) -
            (∫ r in s..u, E r (γ' r).1)) := by
          rw [sub_eq_add_neg]
          have := hnoise
          abel
      _ = (v - v') + ∫ r in s..u, (E r (γ r).1 - E r (γ' r).1) := by
          rw [intervalIntegral.integral_sub hintγ hintγ']
  -- pointwise velocity difference bound
  have heta_bound : ∀ u ∈ Icc s t,
      ‖η u‖ ≤ ‖v - v'‖ + C₀ * ∫ r in s..u, f r := by
    intro u hu
    have hEint : IntervalIntegrable (fun r : ℝ => E r (γ r).1 - E r (γ' r).1) volume s u := by
      have h1 : IntervalIntegrable (fun r => E r (γ r).1) volume s u :=
        hγ.integrable.mono_set (by
          rw [uIcc_of_le hu.1, uIcc_of_le hst]
          exact Icc_subset_Icc le_rfl hu.2)
      have h2 : IntervalIntegrable (fun r => E r (γ' r).1) volume s u :=
        hγ'.integrable.mono_set (by
          rw [uIcc_of_le hu.1, uIcc_of_le hst]
          exact Icc_subset_Icc le_rfl hu.2)
      exact h1.sub h2
    have hnorm_int : ‖∫ r in s..u, (E r (γ r).1 - E r (γ' r).1)‖ ≤
        ∫ r in s..u, ‖E r (γ r).1 - E r (γ' r).1‖ :=
      intervalIntegral.norm_integral_le_integral_norm hu.1
    have hf_int : IntervalIntegrable f volume s u := by
      have hc : ContinuousOn f (Icc s u) := hcont_f.mono (Icc_subset_Icc le_rfl hu.2)
      exact hc.intervalIntegrable_of_Icc hu.1
    have hmono : ∫ r in s..u, ‖E r (γ r).1 - E r (γ' r).1‖ ≤
        ∫ r in s..u, C₀ * f r := by
      refine intervalIntegral.integral_mono_on hu.1 ?_ ?_ ?_
      · exact (hEint.norm)
      · exact hf_int.const_mul C₀
      · intro r hr
        have hrT : r ∈ Icc (0 : ℝ) T :=
          ⟨hs.trans hr.1, hr.2.trans (hu.2.trans htT)⟩
        exact hE_lip r hrT (γ r).1 (γ' r).1
    have hconst : ∫ r in s..u, C₀ * f r = C₀ * ∫ r in s..u, f r := by
      rw [intervalIntegral.integral_const_mul]
    calc ‖η u‖ = ‖(v - v') + ∫ r in s..u, (E r (γ r).1 - E r (γ' r).1)‖ := by
          rw [heta_diff u hu]
      _ ≤ ‖v - v'‖ + ‖∫ r in s..u, (E r (γ r).1 - E r (γ' r).1)‖ := norm_add_le _ _
      _ ≤ ‖v - v'‖ + ∫ r in s..u, ‖E r (γ r).1 - E r (γ' r).1‖ := by gcongr
      _ ≤ ‖v - v'‖ + ∫ r in s..u, C₀ * f r := by gcongr
      _ = ‖v - v'‖ + C₀ * ∫ r in s..u, f r := by rw [hconst]
  -- Grönwall inequality for `f`
  have hgron : ∀ u ∈ Icc s t,
      f u ≤ ‖v - v'‖ * (t - s) + C₀ * (t - s) * ∫ r in s..u, f r := by
    intro u hu
    have hf_int_su : IntervalIntegrable f volume s u := by
      have hc : ContinuousOn f (Icc s u) := hcont_f.mono (Icc_subset_Icc le_rfl hu.2)
      exact hc.intervalIntegrable_of_Icc hu.1
    have heta_cont_su : ContinuousOn η (Icc s u) := hcont_η.mono (Icc_subset_Icc le_rfl hu.2)
    have heta_int_su : IntervalIntegrable (fun r : ℝ => ‖η r‖) volume s u := by
      have hc : ContinuousOn (fun r : ℝ => ‖η r‖) (Icc s u) :=
        continuous_norm.comp_continuousOn heta_cont_su
      exact hc.intervalIntegrable_of_Icc hu.1
    have hbase : f u ≤ ∫ r in s..u, ‖η r‖ := by
      have h := hpos_diff u hu
      calc f u = ‖∫ r in s..u, η r‖ := by
            show ‖(γ u).1 - (γ' u).1‖ = ‖∫ r in s..u, η r‖
            rw [h]
        _ ≤ ∫ r in s..u, ‖η r‖ :=
            intervalIntegral.norm_integral_le_integral_norm hu.1
    -- bound the inner integral by a constant using `∫_s^r f ≤ ∫_s^u f`
    have hinner : ∫ r in s..u, ‖η r‖ ≤
        ∫ r in s..u, (‖v - v'‖ + C₀ * ∫ q in s..u, f q) := by
      refine intervalIntegral.integral_mono_on hu.1 heta_int_su intervalIntegrable_const ?_
      intro r hr
      have hr_su : r ∈ Icc s u := hr
      have h1 := heta_bound r (Icc_subset_Icc le_rfl hu.2 hr_su)
      have hmono_int : ∫ q in s..r, f q ≤ ∫ q in s..u, f q := by
        refine intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2 ?_ hf_int_su
        filter_upwards with q
        exact norm_nonneg _
      have hf_nonneg : 0 ≤ ∫ q in s..u, f q :=
        intervalIntegral.integral_nonneg hu.1 (fun q _ => norm_nonneg _)
      calc ‖η r‖ ≤ ‖v - v'‖ + C₀ * ∫ q in s..r, f q := h1
        _ ≤ ‖v - v'‖ + C₀ * ∫ q in s..u, f q := by
            gcongr
    have hconst_int : ∫ r in s..u, (‖v - v'‖ + C₀ * ∫ q in s..u, f q) =
        (‖v - v'‖ + C₀ * ∫ q in s..u, f q) * (u - s) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hupper : f u ≤ (‖v - v'‖ + C₀ * ∫ q in s..u, f q) * (u - s) :=
      hbase.trans (hinner.trans_eq hconst_int)
    have hI_nn : 0 ≤ ∫ q in s..u, f q :=
      intervalIntegral.integral_nonneg hu.1 (fun q _ => norm_nonneg _)
    have hle_h : u - s ≤ t - s := by linarith [hu.2]
    calc f u ≤ (‖v - v'‖ + C₀ * ∫ q in s..u, f q) * (u - s) := hupper
      _ = ‖v - v'‖ * (u - s) + C₀ * (u - s) * ∫ q in s..u, f q := by ring
      _ ≤ ‖v - v'‖ * (t - s) + C₀ * (t - s) * ∫ q in s..u, f q := by
          have hA0 : 0 ≤ ‖v - v'‖ := norm_nonneg _
          have h1 : ‖v - v'‖ * (u - s) ≤ ‖v - v'‖ * (t - s) :=
            mul_le_mul_of_nonneg_left hle_h hA0
          have h2 : C₀ * (u - s) * ∫ q in s..u, f q ≤
              C₀ * (t - s) * ∫ q in s..u, f q :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle_h hC₀) hI_nn
          linarith
  have hgronall : ∀ u ∈ Icc s t,
      f u ≤ ‖v - v'‖ * (t - s) +
        C₀ * (t - s) * ∫ r in s..u, f r := hgron
  have hcont_f_total : ContinuousOn f (Icc s t) := hcont_f
  have hg := trkS2_gronwall_integral (u := f) (a := s) (b := t)
    (c := ‖v - v'‖ * (t - s)) (L := C₀ * (t - s))
    hst hcont_f_total (fun r _ => norm_nonneg _)
    (mul_nonneg (norm_nonneg _) hh) (mul_nonneg hC₀ hh) hgronall
  have hft := hg t ⟨hst, le_rfl⟩
  -- rewrite the endpoint difference and absorb `exp (C₀ (t-s)²) ≤ exp (C₀ T²)`
  have hexp_le : Real.exp ((C₀ * (t - s)) * (t - s)) ≤ Real.exp (C₀ * T ^ 2) := by
    apply Real.exp_le_exp.mpr
    have hsq : (t - s) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hh hhT 2
    nlinarith [hC₀, hsq]
  have hend : f t = ‖(trkA4_end Φ p s t (x, v)).1 -
      (trkA4_end Φ p s t (x, v')).1‖ := rfl
  calc ‖(trkA4_end Φ p s t (x, v)).1 - (trkA4_end Φ p s t (x, v')).1‖
      = f t := hend.symm
    _ ≤ ‖v - v'‖ * (t - s) * Real.exp (C₀ * T ^ 2) := by
        have hAr : 0 ≤ ‖v - v'‖ * (t - s) := mul_nonneg (norm_nonneg _) hh
        have hstep : f t ≤ ‖v - v'‖ * (t - s) *
            Real.exp ((C₀ * (t - s)) * (t - s)) := by
          simpa only [mul_assoc] using hft
        exact hstep.trans (mul_le_mul_of_nonneg_left hexp_le hAr)
    _ = Real.exp (C₀ * T ^ 2) * (t - s) * ‖v - v'‖ := by ring

end VPFPChaos.Tracking.A4
