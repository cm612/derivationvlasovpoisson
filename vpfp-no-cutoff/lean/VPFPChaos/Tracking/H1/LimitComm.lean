module

public import VPFPChaos.Tracking.H1.LimitFlux

/-!
# H1: general-exponent commutator and source limits

Fixed-time limits of the commutator/killing term and of the source density term
`∫ q G_δ^(q-1) (φ_δ ⋆ S) w`, their continuous-weight versions, and the uniform
source bound.
-/

@[expose] public section

open CoulombCutoff MeasureTheory Filter Topology Metric Set Function VPFPChaos.Dynkin
open scoped NNReal ENNReal

namespace VPFPChaos.Tracking.H1

open VPFPChaos.Hierarchy VPFPChaos.Tracking.Interface

variable {k : ℕ}

/-- Fixed-time limit of the commutator term
`∫ q G_δ^(q-1) c (R_δ + φ_δ ⋆ (Wf g))`, `q ≥ 3`. -/
theorem trkH1_tendsto_comm_term {k : ℕ} {T : (Fin k → Phase) → (Fin k → Phase)}
    (hTc : Continuous T) {L : ℝ} (hL : 0 ≤ L) (hTL : ∀ y z, ‖T y - T z‖ ≤ L * ‖y - z‖)
    (hdiv : ∀ χ : (Fin k → Phase) → ℝ, ContDiff ℝ 1 χ → HasCompactSupport χ →
      ∫ y, fderiv ℝ χ y (T y) = 0)
    {g Wf : (Fin k → Phase) → ℝ} {𝒦 K : Set (Fin k → Phase)} (h𝒦 : IsCompact 𝒦)
    (hK : IsCompact K) {q : ℕ} (hq : 3 ≤ q) {Cg CW W : ℝ} (hCg : 0 ≤ Cg) (hCW : 0 ≤ CW)
    (hW : 0 ≤ W)
    (hgm : Measurable g) (hg0 : ∀ z, 0 ≤ g z) (hgC : ∀ z, g z ≤ Cg)
    (hgs : ∀ z, z ∉ 𝒦 → g z = 0) (hWm : Measurable Wf) (hW0 : ∀ z, 0 ≤ Wf z)
    (hWb : ∀ z, Wf z ≤ CW)
    {c : (Fin k → Phase) → ℝ} (hcm : Measurable c) (hcb : ∀ z, |c z| ≤ W)
    (hcs : ∀ z, z ∉ K → c z = 0) :
    Tendsto (fun n : ℕ => ∫ z, (q : ℝ) * mollConv (eiφ n) g z ^ (q - 1) * c z *
        (commK (1 / ((n : ℝ) + 1)) (by positivity) T g z
          + mollConv (eiφ n) (fun y => Wf y * g y) z))
      atTop (𝓝 (∫ z, (q : ℝ) * g z ^ (q - 1) * c z * (Wf z * g z))) := by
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
  have hXb : ∀ n z, |(q : ℝ) * mollConv (eiφ n) g z ^ (q - 1) * c z|
      ≤ (q : ℝ) * Cg ^ (q - 1) * W := by
    intro n z
    have hG0 := mollConv_nonneg_real (1 / ((n : ℝ) + 1)) (by positivity) hg0 z
    have hGC := mollConv_le_real (1 / ((n : ℝ) + 1)) (by positivity) hgm hg0 hgC z
    rw [abs_mul, abs_mul, abs_of_nonneg hq0, abs_pow, abs_of_nonneg hG0]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hG0 hGC (q - 1)) hq0)
      (hcb z) (abs_nonneg _) (mul_nonneg hq0 (pow_nonneg hCg (q - 1)))
  have hX0b : ∀ z, |(q : ℝ) * g z ^ (q - 1) * c z| ≤ (q : ℝ) * Cg ^ (q - 1) * W := by
    intro z
    have hG0 := hg0 z
    have hGC := hgC z
    rw [abs_mul, abs_mul, abs_of_nonneg hq0, abs_pow, abs_of_nonneg hG0]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hG0 hGC (q - 1)) hq0)
      (hcb z) (abs_nonneg _) (mul_nonneg hq0 (pow_nonneg hCg (q - 1)))
  have hmb : ∀ n z, |mollConv (eiφ n) (fun y => Wf y * g y) z| ≤ CW * Cg := by
    intro n z
    rw [abs_of_nonneg (mollConv_nonneg_real (1 / ((n : ℝ) + 1)) (by positivity) hWg0 z)]
    exact mollConv_le_real (1 / ((n : ℝ) + 1)) (by positivity) hWgm hWg0 hWgC z
  have hXm : ∀ n, Measurable (fun z => (q : ℝ) * mollConv (eiφ n) g z ^ (q - 1) * c z) :=
    fun n => (measurable_const.mul
      ((ei_measurable_mollConv (1 / ((n : ℝ) + 1)) (by positivity) hgm).pow_const (q - 1))).mul hcm
  have hmeas : ∀ n, Measurable (mollConv (eiφ n) (fun y => Wf y * g y)) := fun n =>
    ei_measurable_mollConv (1 / ((n : ℝ) + 1)) (by positivity) hWgm
  have hLn : ∀ n : ℕ, Integrable (fun z => ‖commK (1 / ((n : ℝ) + 1)) (by positivity) T g z‖) :=
    fun n => integrable_norm_commK hTc hL hTL _ (by positivity) hgm hgI
  have hsplit : ∀ n : ℕ, ∫ z, (q : ℝ) * mollConv (eiφ n) g z ^ (q - 1) * c z *
      (commK (1 / ((n : ℝ) + 1)) (by positivity) T g z
        + mollConv (eiφ n) (fun y => Wf y * g y) z)
      = (∫ z, ((q : ℝ) * mollConv (eiφ n) g z ^ (q - 1) * c z)
          * commK (1 / ((n : ℝ) + 1)) (by positivity) T g z)
        + ∫ z, mollConv (eiφ n) (fun y => Wf y * g y) z
          * ((q : ℝ) * mollConv (eiφ n) g z ^ (q - 1) * c z) := by
    intro n
    have hI1 : Integrable (fun z => ((q : ℝ) * mollConv (eiφ n) g z ^ (q - 1) * c z)
        * commK (1 / ((n : ℝ) + 1)) (by positivity) T g z) := by
      refine Integrable.mono' ((hLn n).const_mul ((q : ℝ) * Cg ^ (q - 1) * W))
        ((hXm n).mul (ei_measurable_commK _ (by positivity) hTc hgm)).aestronglyMeasurable
        (ae_of_all _ fun z => ?_)
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hXb n z) (norm_nonneg _)
    have hI2 : Integrable (fun z => mollConv (eiφ n) (fun y => Wf y * g y) z
        * ((q : ℝ) * mollConv (eiφ n) g z ^ (q - 1) * c z)) := by
      refine integrable_of_bdd_compact ((hmeas n).mul (hXm n))
        (C := CW * Cg * ((q : ℝ) * Cg ^ (q - 1) * W)) (fun z => ?_) hK (fun z hz => ?_)
      · rw [abs_mul]
        exact mul_le_mul (hmb n z) (hXb n z) (abs_nonneg _) (mul_nonneg hCW hCg)
      · show mollConv (eiφ n) (fun y => Wf y * g y) z *
            ((q : ℝ) * mollConv (eiφ n) g z ^ (q - 1) * c z) = 0
        rw [hcs z hz, mul_zero, mul_zero]
    rw [← integral_add hI1 hI2]
    congr 1
    funext z
    ring
  have hZ : Tendsto (fun n : ℕ => ∫ z, ((q : ℝ) * mollConv (eiφ n) g z ^ (q - 1) * c z)
      * commK (1 / ((n : ℝ) + 1)) (by positivity) T g z) atTop (𝓝 0) := by
    have hbd : ∀ n : ℕ, ‖∫ z, ((q : ℝ) * mollConv (eiφ n) g z ^ (q - 1) * c z)
        * commK (1 / ((n : ℝ) + 1)) (by positivity) T g z‖
        ≤ ((q : ℝ) * Cg ^ (q - 1) * W)
          * ∫ z, ‖commK (1 / ((n : ℝ) + 1)) (by positivity) T g z‖ := by
      intro n
      rw [Real.norm_eq_abs]
      calc |∫ z, ((q : ℝ) * mollConv (eiφ n) g z ^ (q - 1) * c z)
            * commK (1 / ((n : ℝ) + 1)) (by positivity) T g z|
          ≤ ∫ z, |((q : ℝ) * mollConv (eiφ n) g z ^ (q - 1) * c z)
            * commK (1 / ((n : ℝ) + 1)) (by positivity) T g z| := abs_integral_le_integral_abs
        _ ≤ ∫ z, ((q : ℝ) * Cg ^ (q - 1) * W)
              * ‖commK (1 / ((n : ℝ) + 1)) (by positivity) T g z‖ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun z => abs_nonneg _)
            ((hLn n).const_mul _) (ae_of_all _ fun z => ?_)
          dsimp only
          rw [abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hXb n z) (abs_nonneg _)
        _ = ((q : ℝ) * Cg ^ (q - 1) * W)
              * ∫ z, ‖commK (1 / ((n : ℝ) + 1)) (by positivity) T g z‖ :=
          integral_const_mul _ _
    have hT0 : Tendsto (fun n : ℕ => ((q : ℝ) * Cg ^ (q - 1) * W)
        * ∫ z, ‖commK (1 / ((n : ℝ) + 1)) (by positivity) T g z‖) atTop (𝓝 0) := by
      have := (ei_tendsto_commK_L1 hTc hdiv hL hTL hgm hgI).const_mul
        ((q : ℝ) * Cg ^ (q - 1) * W)
      rwa [mul_zero] at this
    exact squeeze_zero_norm hbd hT0
  have hmI : ∀ n, Integrable (mollConv (eiφ n) (fun y => Wf y * g y)) := fun n =>
    ei_mollConv_integrable (1 / ((n : ℝ) + 1)) (by positivity) h𝒦 hWgm hWg0 hWgC hWgs
  have hXI : ∀ n, Integrable (fun z => (q : ℝ) * mollConv (eiφ n) g z ^ (q - 1) * c z) :=
    fun n => integrable_of_bdd_compact (hXm n) (C := (q : ℝ) * Cg ^ (q - 1) * W)
      (fun z => hXb n z) hK
      (fun z hz => by
        show (q : ℝ) * mollConv (eiφ n) g z ^ (q - 1) * c z = 0
        rw [hcs z hz, mul_zero])
  have hX0I : Integrable (fun z => (q : ℝ) * g z ^ (q - 1) * c z) :=
    integrable_of_bdd_compact
      ((measurable_const.mul ((hgm.pow_const (q - 1)))).mul hcm)
      (C := (q : ℝ) * Cg ^ (q - 1) * W) (fun z => hX0b z) hK
      (fun z hz => by
        show (q : ℝ) * g z ^ (q - 1) * c z = 0
        rw [hcs z hz, mul_zero])
  have hh1 : Tendsto (fun n : ℕ => ∫ z, |(q : ℝ) * mollConv (eiφ n) g z ^ (q - 1) * c z
      - (q : ℝ) * g z ^ (q - 1) * c z|) atTop (𝓝 0) := by
    have hpw := (trkH1_pow_weight_L1 h𝒦 (q - 1) (by omega) hCg hgm hg0 hgC hgs hcb).const_mul
      (q : ℝ)
    rw [mul_zero] at hpw
    refine hpw.congr (fun n => ?_)
    rw [← integral_const_mul]
    congr 1
    funext z
    rw [show (q : ℝ) * mollConv (eiφ n) g z ^ (q - 1) * c z
          - (q : ℝ) * g z ^ (q - 1) * c z
        = (q : ℝ) * (mollConv (eiφ n) g z ^ (q - 1) * c z - g z ^ (q - 1) * c z) by ring,
      abs_mul, abs_of_nonneg hq0]
  have hW' := ei_tendsto_prod_L1 (x := fun n => mollConv (eiφ n) (fun y => Wf y * g y))
    (h := fun n z => (q : ℝ) * mollConv (eiφ n) g z ^ (q - 1) * c z)
    (x0 := fun z => Wf z * g z) (h0 := fun z => (q : ℝ) * g z ^ (q - 1) * c z)
    (M := CW * Cg) (H := (q : ℝ) * Cg ^ (q - 1) * W) (mul_nonneg hCW hCg)
    (fun z => by rw [abs_of_nonneg (hWg0 z)]; exact hWgC z)
    (fun n z => hXb n z) (fun z => hX0b z) hmI hWgI hXI hX0I
    (by simpa only [Real.norm_eq_abs] using ei_L1_mollConv (k := k) hWgI) hh1
  have hsum := hZ.add hW'
  have hlim : ∫ z, Wf z * g z * ((q : ℝ) * g z ^ (q - 1) * c z)
      = ∫ z, (q : ℝ) * g z ^ (q - 1) * c z * (Wf z * g z) :=
    integral_congr_ae (ae_of_all _ fun z => by ring)
  rw [zero_add, hlim] at hsum
  exact Tendsto.congr (fun n => (hsplit n).symm) hsum

/-- Fixed-time limit of the commutator term for a continuous weight `c`, `q ≥ 3`. -/
theorem trkH1_comm_cont {k : ℕ} {T : (Fin k → Phase) → (Fin k → Phase)}
    (hTc : Continuous T) {L : ℝ} (hL : 0 ≤ L) (hTL : ∀ y z, ‖T y - T z‖ ≤ L * ‖y - z‖)
    (hdiv : ∀ χ : (Fin k → Phase) → ℝ, ContDiff ℝ 1 χ → HasCompactSupport χ →
      ∫ y, fderiv ℝ χ y (T y) = 0)
    {g Wf : (Fin k → Phase) → ℝ} {𝒦 : Set (Fin k → Phase)} (h𝒦 : IsCompact 𝒦) {q : ℕ}
    (hq : 3 ≤ q)
    {Cg CW : ℝ} (hCg : 0 ≤ Cg) (hCW : 0 ≤ CW)
    (hgm : Measurable g) (hg0 : ∀ z, 0 ≤ g z) (hgC : ∀ z, g z ≤ Cg)
    (hgs : ∀ z, z ∉ 𝒦 → g z = 0) (hWm : Measurable Wf) (hW0 : ∀ z, 0 ≤ Wf z)
    (hWb : ∀ z, Wf z ≤ CW) {c : (Fin k → Phase) → ℝ} (hc : Continuous c) :
    Tendsto (fun n : ℕ => ∫ z, (q : ℝ) * mollConv (eiφ n) g z ^ (q - 1) * c z *
        (commK (1 / ((n : ℝ) + 1)) (by positivity) T g z
          + mollConv (eiφ n) (fun y => Wf y * g y) z))
      atTop (𝓝 (∫ z, (q : ℝ) * g z ^ (q - 1) * c z * (Wf z * g z))) := by
  have hK1 : IsCompact (cthickening 1 𝒦) := h𝒦.cthickening
  obtain ⟨H0, hH0⟩ := hK1.exists_bound_of_continuousOn hc.continuousOn
  have hcm : Measurable ((cthickening 1 𝒦).indicator c) :=
    hc.measurable.indicator hK1.isClosed.measurableSet
  have hcb : ∀ z, |(cthickening 1 𝒦).indicator c z| ≤ max H0 0 := fun z => by
    by_cases hz : z ∈ cthickening 1 𝒦
    · rw [indicator_of_mem hz, ← Real.norm_eq_abs]
      exact (hH0 z hz).trans (le_max_left _ _)
    · rw [indicator_of_notMem hz, abs_zero]
      exact le_max_right _ _
  have hcs : ∀ z, z ∉ cthickening 1 𝒦 → (cthickening 1 𝒦).indicator c z = 0 :=
    fun z hz => indicator_of_notMem hz _
  have hLim := trkH1_tendsto_comm_term hTc hL hTL hdiv h𝒦 hK1 hq hCg hCW (le_max_right _ _)
    hgm hg0 hgC hgs hWm hW0 hWb hcm hcb hcs
  have e1 : ∀ n : ℕ, (∫ z, (q : ℝ) * mollConv (eiφ n) g z ^ (q - 1) * c z *
        (commK (1 / ((n : ℝ) + 1)) (by positivity) T g z
          + mollConv (eiφ n) (fun y => Wf y * g y) z))
      = ∫ z, (q : ℝ) * mollConv (eiφ n) g z ^ (q - 1) * (cthickening 1 𝒦).indicator c z *
        (commK (1 / ((n : ℝ) + 1)) (by positivity) T g z
          + mollConv (eiφ n) (fun y => Wf y * g y) z) := by
    intro n
    congr 1
    funext z
    by_cases hz : z ∈ cthickening 1 𝒦
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz, ei_G_zero_off n hgs hz, zero_pow (by omega : q - 1 ≠ 0)]
      ring
  have e2 : (∫ z, (q : ℝ) * g z ^ (q - 1) * c z * (Wf z * g z))
      = ∫ z, (q : ℝ) * g z ^ (q - 1) * (cthickening 1 𝒦).indicator c z * (Wf z * g z) := by
    congr 1
    funext z
    by_cases hz : z ∈ cthickening 1 𝒦
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz, hgs z (fun h => hz (self_subset_cthickening 𝒦 h)),
        zero_pow (by omega : q - 1 ≠ 0)]
      ring
  rw [e2]
  exact Tendsto.congr (fun n => (e1 n).symm) hLim

/-- Uniform bound for the source term `∫ q G_δ^(q-1) (φ_δ ⋆ S) w`, `q ≥ 3`. -/
theorem trkH1_src_bound {k : ℕ} {g S w : (Fin k → Phase) → ℝ} {𝒦 : Set (Fin k → Phase)}
    (h𝒦 : IsCompact 𝒦) {q : ℕ} (hq : 3 ≤ q) {Cg CS W : ℝ}
    (hCg : 0 ≤ Cg) (hCS : 0 ≤ CS) (hW : 0 ≤ W)
    (hgm : Measurable g) (hg0 : ∀ z, 0 ≤ g z) (hgC : ∀ z, g z ≤ Cg)
    (hgs : ∀ z, z ∉ 𝒦 → g z = 0) (hSm : Measurable S) (hS0 : ∀ z, 0 ≤ S z)
    (hSb : ∀ z, S z ≤ CS) (hw0 : ∀ z, 0 < w z) (hwW : ∀ z ∈ cthickening 1 𝒦, |w z| ≤ W)
    (n : ℕ) :
    |∫ z, (q : ℝ) * mollConv (eiφ n) g z ^ (q - 1) * mollConv (eiφ n) S z * w z|
      ≤ (q : ℝ) * Cg ^ (q - 1) * CS * W * (volume (cthickening 1 𝒦)).toReal := by
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  refine (abs_integral_le_integral_abs).trans (integral_le_of_support_le h𝒦.cthickening
    (c := (q : ℝ) * Cg ^ (q - 1) * CS * W) (fun z => abs_nonneg _) (fun z hz => ?_)
    (fun z hz => ?_))
  · have hG0 := mollConv_nonneg_real (1 / ((n : ℝ) + 1)) (by positivity) hg0 z
    have hGC := mollConv_le_real (1 / ((n : ℝ) + 1)) (by positivity) hgm hg0 hgC z
    have hS0' := mollConv_nonneg_real (1 / ((n : ℝ) + 1)) (by positivity) hS0 z
    have hSC := mollConv_le_real (1 / ((n : ℝ) + 1)) (by positivity) hSm hS0 hSb z
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hq0, abs_pow, abs_of_nonneg hG0,
      abs_of_nonneg hS0', abs_of_nonneg (hw0 z).le]
    exact mul_le_mul
      (mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hG0 hGC (q - 1)) hq0)
        hSC hS0' (mul_nonneg hq0 (pow_nonneg hCg (q - 1))))
      ((le_abs_self _).trans (hwW z hz)) (hw0 z).le
      (mul_nonneg (mul_nonneg hq0 (pow_nonneg hCg (q - 1))) hCS)
  · rw [ei_G_zero_off n hgs hz, zero_pow (by omega : q - 1 ≠ 0)]
    simp

/-- Fixed-time limit of the source term `∫ q G_δ^(q-1) (φ_δ ⋆ S) w`, `q ≥ 3`. -/
theorem trkH1_tendsto_src_term {k : ℕ} {g S w : (Fin k → Phase) → ℝ} {𝒦 : Set (Fin k → Phase)}
    (h𝒦 : IsCompact 𝒦) {q : ℕ} (hq : 3 ≤ q) {Cg CS W : ℝ}
    (hCg : 0 ≤ Cg) (hCS : 0 ≤ CS) (hW : 0 ≤ W)
    (hgm : Measurable g) (hg0 : ∀ z, 0 ≤ g z) (hgC : ∀ z, g z ≤ Cg)
    (hgs : ∀ z, z ∉ 𝒦 → g z = 0) (hSm : Measurable S) (hS0 : ∀ z, 0 ≤ S z)
    (hSb : ∀ z, S z ≤ CS) (hwm : Measurable w) (hw0 : ∀ z, 0 < w z)
    (hwW : ∀ z ∈ cthickening 1 𝒦, |w z| ≤ W) :
    Tendsto (fun n : ℕ => ∫ z, (q : ℝ) * mollConv (eiφ n) g z ^ (q - 1) *
        mollConv (eiφ n) S z * w z)
      atTop (𝓝 (∫ z, (q : ℝ) * g z ^ (q - 1) * S z * w z)) := by
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hKc1 : IsCompact (cthickening 1 𝒦) := h𝒦.cthickening
  have hKc2 : IsCompact (cthickening 2 𝒦) := h𝒦.cthickening
  have hm1 : MeasurableSet (cthickening 1 𝒦) := hKc1.isClosed.measurableSet
  have hm2 : MeasurableSet (cthickening 2 𝒦) := hKc2.isClosed.measurableSet
  obtain ⟨Sp, hSp⟩ : ∃ f : (Fin k → Phase) → ℝ, f = (cthickening 2 𝒦).indicator S :=
    ⟨_, rfl⟩
  obtain ⟨wp, hwp⟩ : ∃ f : (Fin k → Phase) → ℝ, f = (cthickening 1 𝒦).indicator w :=
    ⟨_, rfl⟩
  have hSpm : Measurable Sp := by rw [hSp]; exact hSm.indicator hm2
  have hwpm : Measurable wp := by rw [hwp]; exact hwm.indicator hm1
  have hSp0 : ∀ z, 0 ≤ Sp z := fun z => by
    rw [hSp]
    by_cases hz : z ∈ cthickening 2 𝒦
    · rw [indicator_of_mem hz]; exact hS0 z
    · rw [indicator_of_notMem hz]
  have hSpC : ∀ z, Sp z ≤ CS := fun z => by
    rw [hSp]
    by_cases hz : z ∈ cthickening 2 𝒦
    · rw [indicator_of_mem hz]; exact hSb z
    · rw [indicator_of_notMem hz]; exact hCS
  have hSps : ∀ z, z ∉ cthickening 2 𝒦 → Sp z = 0 := fun z hz => by
    rw [hSp]; exact indicator_of_notMem hz _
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
  have hSpI : Integrable Sp :=
    integrable_of_bdd_compact hSpm (C := CS)
      (fun z => by rw [abs_of_nonneg (hSp0 z)]; exact hSpC z) hKc2 hSps
  have hbd : ∀ n z, 0 ≤ mollConv (eiφ n) g z ^ (q - 1) * wp z
      ∧ mollConv (eiφ n) g z ^ (q - 1) * wp z ≤ Cg ^ (q - 1) * W := by
    intro n z
    have hG0 : 0 ≤ mollConv (eiφ n) g z :=
      mollConv_nonneg_real (1 / ((n : ℝ) + 1)) (by positivity) hg0 z
    have hGC : mollConv (eiφ n) g z ≤ Cg :=
      mollConv_le_real (1 / ((n : ℝ) + 1)) (by positivity) hgm hg0 hgC z
    exact ⟨mul_nonneg (pow_nonneg hG0 (q - 1)) (hwp0 z),
      mul_le_mul (pow_le_pow_left₀ hG0 hGC (q - 1)) ((le_abs_self _).trans (hwpb z))
        (hwp0 z) (pow_nonneg hCg (q - 1))⟩
  have hbd0 : ∀ z, 0 ≤ g z ^ (q - 1) * wp z
      ∧ g z ^ (q - 1) * wp z ≤ Cg ^ (q - 1) * W := by
    intro z
    exact ⟨mul_nonneg (pow_nonneg (hg0 z) (q - 1)) (hwp0 z),
      mul_le_mul (pow_le_pow_left₀ (hg0 z) (hgC z) (q - 1))
        ((le_abs_self _).trans (hwpb z)) (hwp0 z) (pow_nonneg hCg (q - 1))⟩
  have hai : ∀ n, Integrable (fun z => mollConv (eiφ n) g z ^ (q - 1) * wp z) := by
    intro n
    refine integrable_of_bdd_compact
      (((ei_measurable_mollConv (1 / ((n : ℝ) + 1)) (by positivity) hgm).pow_const (q - 1)).mul
        hwpm)
      (C := Cg ^ (q - 1) * W) (fun z => ?_) hKc1 (fun z hz => ?_)
    · rw [abs_of_nonneg (hbd n z).1]; exact (hbd n z).2
    · show mollConv (eiφ n) g z ^ (q - 1) * wp z = 0
      rw [ei_G_zero_off n hgs hz, zero_pow (by omega : q - 1 ≠ 0), zero_mul]
  have hai0 : Integrable (fun z => g z ^ (q - 1) * wp z) :=
    integrable_of_bdd_compact ((hgm.pow_const (q - 1)).mul hwpm) (C := Cg ^ (q - 1) * W)
      (fun z => by rw [abs_of_nonneg (hbd0 z).1]; exact (hbd0 z).2) h𝒦
      (fun z hz => by
        show g z ^ (q - 1) * wp z = 0
        rw [hgs z hz, zero_pow (by omega : q - 1 ≠ 0), zero_mul])
  have P1 : ∀ n z, (q : ℝ) * mollConv (eiφ n) g z ^ (q - 1) * mollConv (eiφ n) S z * w z
      = (q : ℝ) * (mollConv (eiφ n) g z ^ (q - 1) * wp z) * mollConv (eiφ n) Sp z := by
    intro n z
    by_cases hz : z ∈ cthickening (1 / ((n : ℝ) + 1)) 𝒦
    · have hzK1 : z ∈ cthickening 1 𝒦 := cthickening_mono (ei_delta_le_one n) 𝒦 hz
      rw [hSp, ei_mollConv_indicator (by positivity) (ei_delta_le_one n) hz, hwp,
        indicator_of_mem hzK1]
      ring
    · rw [mollConv_eq_zero_of_far (1 / ((n : ℝ) + 1)) (by positivity) hgs hz,
        zero_pow (by omega : q - 1 ≠ 0)]
      ring
  have P2 : ∀ z, (q : ℝ) * g z ^ (q - 1) * S z * w z
      = (q : ℝ) * (g z ^ (q - 1) * wp z) * Sp z := by
    intro z
    by_cases hz : z ∈ 𝒦
    · have hzK1 : z ∈ cthickening 1 𝒦 := mem_cthickening_of_dist_le z z 1 _ hz (by simp)
      have hzK2 : z ∈ cthickening 2 𝒦 := mem_cthickening_of_dist_le z z 2 _ hz (by simp)
      rw [hSp, indicator_of_mem hzK2, hwp, indicator_of_mem hzK1]
      ring
    · rw [hgs z hz, zero_pow (by omega : q - 1 ≠ 0)]
      ring
  have hmI : ∀ n, Integrable (mollConv (eiφ n) Sp) := fun n =>
    ei_mollConv_integrable (1 / ((n : ℝ) + 1)) (by positivity) hKc2 hSpm hSp0 hSpC hSps
  have hhb : ∀ n z, |mollConv (eiφ n) Sp z| ≤ CS := by
    intro n z
    rw [abs_of_nonneg (mollConv_nonneg_real (1 / ((n : ℝ) + 1)) (by positivity) hSp0 z)]
    exact mollConv_le_real (1 / ((n : ℝ) + 1)) (by positivity) hSpm hSp0 hSpC z
  have hh0b : ∀ z, |Sp z| ≤ CS := fun z => by
    rw [abs_of_nonneg (hSp0 z)]; exact hSpC z
  have key := ei_tendsto_prod_L1 (x := fun n z => mollConv (eiφ n) g z ^ (q - 1) * wp z)
    (h := fun n z => mollConv (eiφ n) Sp z) (x0 := fun z => g z ^ (q - 1) * wp z)
    (h0 := Sp) (M := Cg ^ (q - 1) * W) (H := CS)
    (mul_nonneg (pow_nonneg hCg (q - 1)) hW)
    (fun z => by rw [abs_of_nonneg (hbd0 z).1]; exact (hbd0 z).2)
    hhb hh0b hai hai0 hmI hSpI
    (trkH1_pow_weight_L1 h𝒦 (q - 1) (by omega) hCg hgm hg0 hgC hgs hwpb)
    (by simpa only [Real.norm_eq_abs] using ei_L1_mollConv (k := k) hSpI)
  have hq := key.const_mul (q : ℝ)
  have hlim : (q : ℝ) * ∫ z, (g z ^ (q - 1) * wp z) * Sp z
      = ∫ z, (q : ℝ) * g z ^ (q - 1) * S z * w z := by
    rw [← integral_const_mul]
    congr 1
    funext z
    rw [P2 z]
    ring
  rw [hlim] at hq
  have hfun : ∀ n : ℕ, (q : ℝ) * ∫ z,
        mollConv (eiφ n) g z ^ (q - 1) * wp z * mollConv (eiφ n) Sp z
      = ∫ z, (q : ℝ) * mollConv (eiφ n) g z ^ (q - 1) * mollConv (eiφ n) S z * w z := by
    intro n
    rw [← integral_const_mul]
    congr 1
    funext z
    rw [P1 n z]
    ring
  exact Tendsto.congr hfun hq


end VPFPChaos.Tracking.H1
