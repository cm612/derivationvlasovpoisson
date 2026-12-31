module

public import VPFPChaos.Tracking.H1.LimitPow

/-!
# H1: general-exponent flux limit and commutator bound

The fixed-time limit of the quadratic `J`-term `∫ G_δ^(q-2) ‖φ_δ ⋆ J‖² w` for
arbitrary `q ≥ 3`, and the uniform-in-`n` bound for the commutator/killing term.
-/

@[expose] public section

open CoulombCutoff MeasureTheory Filter Topology Metric Set Function VPFPChaos.Dynkin
open scoped NNReal ENNReal

namespace VPFPChaos.Tracking.H1

open VPFPChaos.Hierarchy VPFPChaos.Tracking.Interface

variable {k : ℕ}

/-- Fixed-time limit of the `J`-term `∫ G_δ^(q-2) ‖φ_δ ⋆ J‖² w`, `q ≥ 3`. -/
theorem trkH1_tendsto_sq_term {k : ℕ} {g w : (Fin k → Phase) → ℝ} {J : (Fin k → Phase) → Pos}
    {𝒦 : Set (Fin k → Phase)} (h𝒦 : IsCompact 𝒦) {q : ℕ} (hq : 3 ≤ q) {Cg W CJ : ℝ}
    (hCg : 0 ≤ Cg) (hW : 0 ≤ W) (hCJ : 0 ≤ CJ) (hgm : Measurable g) (hg0 : ∀ z, 0 ≤ g z)
    (hgC : ∀ z, g z ≤ Cg) (hgs : ∀ z, z ∉ 𝒦 → g z = 0) (hwm : Measurable w) (hw0 : ∀ z, 0 < w z)
    (hwW : ∀ z ∈ cthickening 1 𝒦, |w z| ≤ W) (hJm : Measurable J)
    (hJl : ∫⁻ z, (‖J z‖₊ : ℝ≥0∞) ^ (q : ℝ) ≤ ENNReal.ofReal CJ) :
    Tendsto (fun n : ℕ => ∫ z, mollConv (eiφ n) g z ^ (q - 2) * ‖mollConv (eiφ n) J z‖ ^ 2 * w z)
      atTop (𝓝 (∫ z, g z ^ (q - 2) * ‖J z‖ ^ 2 * w z)) := by
  have hKc1 : IsCompact (cthickening 1 𝒦) := h𝒦.cthickening
  have hKc2 : IsCompact (cthickening 2 𝒦) := h𝒦.cthickening
  have hm1 : MeasurableSet (cthickening 1 𝒦) := hKc1.isClosed.measurableSet
  have hm2 : MeasurableSet (cthickening 2 𝒦) := hKc2.isClosed.measurableSet
  obtain ⟨Jp, hJp⟩ : ∃ f : (Fin k → Phase) → Pos, f = (cthickening 2 𝒦).indicator J :=
    ⟨_, rfl⟩
  obtain ⟨wp, hwp⟩ : ∃ f : (Fin k → Phase) → ℝ, f = (cthickening 1 𝒦).indicator w :=
    ⟨_, rfl⟩
  have hJpm : Measurable Jp := by rw [hJp]; exact hJm.indicator hm2
  have hwpm : Measurable wp := by rw [hwp]; exact hwm.indicator hm1
  have hwpb : ∀ z, |wp z| ≤ W := by
    intro z
    rw [hwp]
    by_cases hz : z ∈ cthickening 1 𝒦
    · rw [indicator_of_mem hz]; exact hwW z hz
    · rw [indicator_of_notMem hz, abs_zero]; exact hW
  have hwp0 : ∀ z, 0 ≤ wp z := by
    intro z
    rw [hwp]
    by_cases hz : z ∈ cthickening 1 𝒦
    · rw [indicator_of_mem hz]; exact (hw0 z).le
    · rw [indicator_of_notMem hz]
  obtain ⟨hJp2, hJp1, hJpI, _hJpint⟩ := trkH1_Jp_facts h𝒦 (by omega) hCJ hJm hJl
  have hJpI' : Integrable Jp := by rw [hJp]; exact hJpI
  have hJp1' : Integrable (fun z => ‖Jp z‖) := by rw [hJp]; exact hJp1
  have hJp2' : Integrable (fun z => ‖Jp z‖ ^ 2) := by rw [hJp]; exact hJp2
  have hbd : ∀ n z, 0 ≤ mollConv (eiφ n) g z ^ (q - 2) * wp z
      ∧ mollConv (eiφ n) g z ^ (q - 2) * wp z ≤ Cg ^ (q - 2) * W := by
    intro n z
    have hG0 : 0 ≤ mollConv (eiφ n) g z :=
      mollConv_nonneg_real (1 / ((n : ℝ) + 1)) (by positivity) hg0 z
    have hGC : mollConv (eiφ n) g z ≤ Cg :=
      mollConv_le_real (1 / ((n : ℝ) + 1)) (by positivity) hgm hg0 hgC z
    have hG2 : mollConv (eiφ n) g z ^ (q - 2) ≤ Cg ^ (q - 2) :=
      pow_le_pow_left₀ hG0 hGC (q - 2)
    exact ⟨mul_nonneg (pow_nonneg hG0 (q - 2)) (hwp0 z),
      mul_le_mul hG2 ((le_abs_self _).trans (hwpb z)) (hwp0 z) (pow_nonneg hCg (q - 2))⟩
  have hbd0 : ∀ z, 0 ≤ g z ^ (q - 2) * wp z ∧ g z ^ (q - 2) * wp z ≤ Cg ^ (q - 2) * W := by
    intro z
    have hG2 : g z ^ (q - 2) ≤ Cg ^ (q - 2) := pow_le_pow_left₀ (hg0 z) (hgC z) (q - 2)
    exact ⟨mul_nonneg (pow_nonneg (hg0 z) (q - 2)) (hwp0 z),
      mul_le_mul hG2 ((le_abs_self _).trans (hwpb z)) (hwp0 z) (pow_nonneg hCg (q - 2))⟩
  have hai : ∀ n, Integrable (fun z => mollConv (eiφ n) g z ^ (q - 2) * wp z) := by
    intro n
    refine integrable_of_bdd_compact
      (((ei_measurable_mollConv (1 / ((n : ℝ) + 1)) (by positivity) hgm).pow_const (q - 2)).mul
        hwpm)
      (C := Cg ^ (q - 2) * W) (fun z => ?_) hKc1 (fun z hz => ?_)
    · rw [abs_of_nonneg (hbd n z).1]; exact (hbd n z).2
    · show mollConv (eiφ n) g z ^ (q - 2) * wp z = 0
      rw [ei_G_zero_off n hgs hz, zero_pow (by omega : q - 2 ≠ 0), zero_mul]
  have hai0 : Integrable (fun z => g z ^ (q - 2) * wp z) :=
    integrable_of_bdd_compact ((hgm.pow_const (q - 2)).mul hwpm) (C := Cg ^ (q - 2) * W)
      (fun z => by rw [abs_of_nonneg (hbd0 z).1]; exact (hbd0 z).2) h𝒦
      (fun z hz => by
        show g z ^ (q - 2) * wp z = 0
        rw [hgs z hz, zero_pow (by omega : q - 2 ≠ 0), zero_mul])
  have P1 : ∀ n z, mollConv (eiφ n) g z ^ (q - 2) * ‖mollConv (eiφ n) J z‖ ^ 2 * w z
      = mollConv (eiφ n) g z ^ (q - 2) * wp z * ‖mollConv (eiφ n) Jp z‖ ^ 2 := by
    intro n z
    by_cases hz : z ∈ cthickening (1 / ((n : ℝ) + 1)) 𝒦
    · have hzK1 : z ∈ cthickening 1 𝒦 := cthickening_mono (ei_delta_le_one n) 𝒦 hz
      rw [hJp, ei_mollConv_indicator (by positivity) (ei_delta_le_one n) hz, hwp,
        indicator_of_mem hzK1]
      ring
    · rw [mollConv_eq_zero_of_far (1 / ((n : ℝ) + 1)) (by positivity) hgs hz,
        zero_pow (by omega : q - 2 ≠ 0)]
      ring
  have P2 : ∀ z, g z ^ (q - 2) * ‖J z‖ ^ 2 * w z = g z ^ (q - 2) * wp z * ‖Jp z‖ ^ 2 := by
    intro z
    by_cases hz : z ∈ 𝒦
    · have hzK1 : z ∈ cthickening 1 𝒦 := mem_cthickening_of_dist_le z z 1 _ hz (by simp)
      have hzK2 : z ∈ cthickening 2 𝒦 := mem_cthickening_of_dist_le z z 2 _ hz (by simp)
      rw [hJp, indicator_of_mem hzK2, hwp, indicator_of_mem hzK1]
      ring
    · rw [hgs z hz, zero_pow (by omega : q - 2 ≠ 0)]
      ring
  have hf2 : ∀ n, Integrable (fun z => ‖mollConv (eiφ n) Jp z‖ ^ 2) := by
    intro n
    have hδn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨Cφ, hCφ⟩ := mollifier_abs_le (E := Fin k → Phase) (1 / ((n : ℝ) + 1)) hδn
    have hφc : Continuous (mollifier (E := Fin k → Phase) (1 / ((n : ℝ) + 1)) hδn) :=
      (mollifier_contDiff (E := Fin k → Phase) 0 _ hδn).continuous
    have hφi : Integrable (mollifier (E := Fin k → Phase) (1 / ((n : ℝ) + 1)) hδn) :=
      hφc.integrable_of_hasCompactSupport
        (mollifier_hasCompactSupport (E := Fin k → Phase) (1 / ((n : ℝ) + 1)) hδn)
    exact integrable_norm_sq_mollConv (fun x => mollifier_nonneg _ hδn x) hCφ hφi
      (mollifier_integral _ hδn) hφc hJpI' hJp1' hJp2'
  have key := ei_tendsto_weighted_sq (a := fun n z => mollConv (eiφ n) g z ^ (q - 2) * wp z)
    (a0 := fun z => g z ^ (q - 2) * wp z) (M := Cg ^ (q - 2) * W)
    (f := fun n z => mollConv (eiφ n) Jp z) (f0 := Jp)
    (fun n => ((ei_measurable_mollConv (1 / ((n : ℝ) + 1)) (by positivity) hgm).pow_const
      (q - 2)).mul hwpm)
    hai hai0 (fun n z => hbd n z) hbd0
    (fun n => ei_measurable_mollConv (1 / ((n : ℝ) + 1)) (by positivity) hJpm) hJpm hf2 hJp2'
    (trkH1_pow_weight_L1 h𝒦 (q - 2) (by omega) hCg hgm hg0 hgC hgs hwpb)
    (ei_tendsto_L2_mollConv hJpI' hJp2')
  rw [integral_congr_ae (ae_of_all _ fun z => P2 z)]
  exact Tendsto.congr (fun n => integral_congr_ae (ae_of_all _ fun z => (P1 n z).symm)) key

/-- Uniform bound for the commutator term `∫ q G_δ^(q-1) c (R_δ + φ_δ ⋆ (Wf g))`
on `cthickening 1 𝒦` for all `δ_n`, with `q ≥ 3`. -/
theorem trkH1_comm_bound {k : ℕ} {T : (Fin k → Phase) → (Fin k → Phase)} (hTc : Continuous T)
    {L : ℝ} (hL : 0 ≤ L) (hTL : ∀ y z, ‖T y - T z‖ ≤ L * ‖y - z‖)
    {g Wf c : (Fin k → Phase) → ℝ} {𝒦 : Set (Fin k → Phase)} (h𝒦 : IsCompact 𝒦) {q : ℕ}
    (hq : 3 ≤ q)
    {Cg CW H : ℝ} (hCg : 0 ≤ Cg) (hCW : 0 ≤ CW) (hH : 0 ≤ H)
    (hgm : Measurable g) (hg0 : ∀ z, 0 ≤ g z) (hgC : ∀ z, g z ≤ Cg)
    (hgs : ∀ z, z ∉ 𝒦 → g z = 0) (hWm : Measurable Wf) (hW0 : ∀ z, 0 ≤ Wf z)
    (hWb : ∀ z, Wf z ≤ CW) (hcb : ∀ z ∈ cthickening 1 𝒦, |c z| ≤ H) (n : ℕ) :
    |∫ z, (q : ℝ) * mollConv (eiφ n) g z ^ (q - 1) * c z *
        (commK (1 / ((n : ℝ) + 1)) (by positivity) T g z
          + mollConv (eiφ n) (fun y => Wf y * g y) z)|
      ≤ (q : ℝ) * Cg ^ (q - 1) * H * (L * (∫ u : Fin k → Phase, ‖u‖ *
            ‖fderiv ℝ (mollifier (E := Fin k → Phase) 1 one_pos) u‖) * (∫ z, ‖g z‖)
          + (∫ z, ‖Wf z * g z‖)) := by
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hgI : Integrable g :=
    integrable_of_bdd_compact (C := Cg) hgm (fun y => by rw [abs_of_nonneg (hg0 y)]; exact hgC y)
      h𝒦 hgs
  have hWgm : Measurable (fun z => Wf z * g z) := hWm.mul hgm
  have hWg0 : ∀ z, 0 ≤ Wf z * g z := fun z => mul_nonneg (hW0 z) (hg0 z)
  have hWgC : ∀ z, Wf z * g z ≤ CW * Cg := fun z => mul_le_mul (hWb z) (hgC z) (hg0 z) hCW
  have hWgs : ∀ z, z ∉ 𝒦 → Wf z * g z = 0 := fun z hz => by rw [hgs z hz, mul_zero]
  have hWgI : Integrable (fun z => Wf z * g z) :=
    integrable_of_bdd_compact (C := CW * Cg) hWgm
      (fun y => by rw [abs_of_nonneg (hWg0 y)]; exact hWgC y) h𝒦 hWgs
  have hmI : Integrable (mollConv (eiφ n) (fun y => Wf y * g y)) :=
    ei_mollConv_integrable (1 / ((n : ℝ) + 1)) (by positivity) h𝒦 hWgm hWg0 hWgC hWgs
  have hLn : Integrable (fun z => ‖commK (1 / ((n : ℝ) + 1)) (by positivity) T g z‖) :=
    integrable_norm_commK hTc hL hTL _ (by positivity) hgm hgI
  have hC0 : 0 ≤ (q : ℝ) * Cg ^ (q - 1) * H :=
    mul_nonneg (mul_nonneg hq0 (pow_nonneg hCg (q - 1))) hH
  have hpt : ∀ z, ‖(q : ℝ) * mollConv (eiφ n) g z ^ (q - 1) * c z *
        (commK (1 / ((n : ℝ) + 1)) (by positivity) T g z
          + mollConv (eiφ n) (fun y => Wf y * g y) z)‖
      ≤ ((q : ℝ) * Cg ^ (q - 1) * H) * (‖commK (1 / ((n : ℝ) + 1)) (by positivity) T g z‖
          + ‖mollConv (eiφ n) (fun y => Wf y * g y) z‖) := by
    intro z
    by_cases hz : z ∈ cthickening 1 𝒦
    · have hG0 := mollConv_nonneg_real (1 / ((n : ℝ) + 1)) (by positivity) hg0 z
      have hGC := mollConv_le_real (1 / ((n : ℝ) + 1)) (by positivity) hgm hg0 hgC z
      have hX : |(q : ℝ) * mollConv (eiφ n) g z ^ (q - 1) * c z|
          ≤ (q : ℝ) * Cg ^ (q - 1) * H := by
        rw [abs_mul, abs_mul, abs_of_nonneg hq0, abs_pow, abs_of_nonneg hG0]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hG0 hGC (q - 1)) hq0)
          (hcb z hz) (abs_nonneg _) (mul_nonneg hq0 (pow_nonneg hCg (q - 1)))
      have hsum := abs_add_le (commK (1 / ((n : ℝ) + 1)) (by positivity) T g z)
        (mollConv (eiφ n) (fun y => Wf y * g y) z)
      rw [norm_mul, Real.norm_eq_abs ((q : ℝ) * mollConv (eiφ n) g z ^ (q - 1) * c z),
        Real.norm_eq_abs (commK (1 / ((n : ℝ) + 1)) (by positivity) T g z
          + mollConv (eiφ n) (fun y => Wf y * g y) z),
        Real.norm_eq_abs (commK (1 / ((n : ℝ) + 1)) (by positivity) T g z),
        Real.norm_eq_abs (mollConv (eiφ n) (fun y => Wf y * g y) z)]
      exact mul_le_mul hX hsum (abs_nonneg _) hC0
    · have hG : mollConv (eiφ n) g z = 0 := ei_G_zero_off n hgs hz
      rw [hG, zero_pow (by omega : q - 1 ≠ 0)]
      simp only [mul_zero, zero_mul, norm_zero]
      exact mul_nonneg hC0 (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hbd := (abs_integral_le_integral_abs).trans
    (integral_mono_of_nonneg (ae_of_all _ fun z => abs_nonneg _)
      (((hLn).add hmI.norm).const_mul ((q : ℝ) * Cg ^ (q - 1) * H))
      (ae_of_all _ fun z => hpt z))
  refine hbd.trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add hLn hmI.norm]
  have h1 := integral_norm_commK_le (1 / ((n : ℝ) + 1)) (by positivity) T hL hTL hgm hgI
  have hδn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have h2 := integral_norm_mollConv_le (φ := eiφ (k := k) n) (fun x => mollifier_nonneg _ hδn x)
    (ei_mollifier_integrable n) (mollifier_integral _ hδn) (fun y => Wf y * g y) hWgI
  exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC0

end VPFPChaos.Tracking.H1
