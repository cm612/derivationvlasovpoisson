module

public import VPFPChaos.Tracking.H1.MollEnergy

/-!
# H1: general-exponent fixed-time mollification limits

General-`q` (`q ≥ 3`) versions of the fixed-time limits and uniform bounds used to
pass from the mollified energy inequality `trkH1_energy_moll` to the energy
inequality `trkH1All`: power-weight `L¹` convergence, the `J`-moment restriction
facts, the quadratic flux bound and its limit, and the `A`-term bound.
-/

@[expose] public section

open CoulombCutoff MeasureTheory Filter Topology Metric Set Function VPFPChaos.Dynkin
open scoped NNReal ENNReal

namespace VPFPChaos.Tracking.H1

open VPFPChaos.Hierarchy VPFPChaos.Tracking.Interface

variable {k : ℕ}

/-- Weighted power limit in `L¹`: `∫ |G_δ^m w − g^m w| → 0` for the mollified
`G_δ = φ_δ ⋆ g`, for any exponent `m ≥ 1`. -/
theorem trkH1_pow_weight_L1 {k : ℕ} {g w : (Fin k → Phase) → ℝ} {𝒦 : Set (Fin k → Phase)}
    (h𝒦 : IsCompact 𝒦) {Cg W : ℝ} (m : ℕ) (hm : 1 ≤ m) (hCg : 0 ≤ Cg)
    (hgm : Measurable g) (hg0 : ∀ z, 0 ≤ g z) (hgC : ∀ z, g z ≤ Cg)
    (hgs : ∀ z, z ∉ 𝒦 → g z = 0) (hw : ∀ z, |w z| ≤ W) :
    Tendsto (fun n : ℕ => ∫ z, |mollConv (mollifier (E := Fin k → Phase)
      (1 / ((n : ℝ) + 1)) (by positivity)) g z ^ m * w z - g z ^ m * w z|) atTop (𝓝 0) := by
  have hgI : Integrable g := integrable_of_bdd_compact hgm (C := Cg)
    (fun y => by rw [abs_of_nonneg (hg0 y)]; exact hgC y) h𝒦 hgs
  have hL := (ei_L1_mollConv (k := k) (f := g) hgI).const_mul ((m : ℝ) * Cg ^ (m - 1) * W)
  rw [mul_zero] at hL
  refine squeeze_zero (fun n => integral_nonneg fun z => abs_nonneg _) (fun n => ?_) hL
  have hGI := ei_mollConv_integrable (1 / ((n : ℝ) + 1)) (by positivity) h𝒦 hgm hg0 hgC hgs
  have hR : Integrable (fun z => ((m : ℝ) * Cg ^ (m - 1) * W) *
      ‖mollConv (mollifier (E := Fin k → Phase) (1 / ((n : ℝ) + 1)) (by positivity)) g z - g z‖) :=
    ((hGI.sub hgI).norm).const_mul _
  refine le_of_le_of_eq (integral_mono_of_nonneg (ae_of_all _ fun z => abs_nonneg _) hR
    (ae_of_all _ fun z => ?_)) (integral_const_mul _ _)
  dsimp only
  have hG0 := mollConv_nonneg_real (1 / ((n : ℝ) + 1)) (by positivity) hg0 z
  have hGC := mollConv_le_real (1 / ((n : ℝ) + 1)) (by positivity) hgm hg0 hgC z
  have hp := ei_pow_diff hm hG0 hGC (hg0 z) (hgC z)
  have e : mollConv (mollifier (E := Fin k → Phase) (1 / ((n : ℝ) + 1)) (by positivity)) g z ^ m
      * w z - g z ^ m * w z = (mollConv (mollifier (E := Fin k → Phase) (1 / ((n : ℝ) + 1))
        (by positivity)) g z ^ m - g z ^ m) * w z := by ring
  rw [e, abs_mul, Real.norm_eq_abs]
  calc |mollConv (mollifier (E := Fin k → Phase) (1 / ((n : ℝ) + 1)) (by positivity)) g z ^ m
        - g z ^ m| * |w z|
      ≤ ((m : ℝ) * Cg ^ (m - 1) * |mollConv (mollifier (E := Fin k → Phase)
          (1 / ((n : ℝ) + 1)) (by positivity)) g z - g z|) * W :=
        mul_le_mul hp (hw z) (abs_nonneg _)
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hCg _)) (abs_nonneg _))
    _ = ((m : ℝ) * Cg ^ (m - 1) * W) * |mollConv (mollifier (E := Fin k → Phase)
          (1 / ((n : ℝ) + 1)) (by positivity)) g z - g z| := by ring

/-- Fixed-time limit of `∫ G_δ^m c` for a bounded integrable weight `c`, any `m ≥ 1`. -/
theorem trkH1_tendsto_pow_weight {k : ℕ} {g c : (Fin k → Phase) → ℝ} {𝒦 K : Set (Fin k → Phase)}
    (h𝒦 : IsCompact 𝒦) {Cg H : ℝ} (hCg : 0 ≤ Cg) (hH : 0 ≤ H) (hgm : Measurable g)
    (hg0 : ∀ z, 0 ≤ g z) (hgC : ∀ z, g z ≤ Cg) (hgs : ∀ z, z ∉ 𝒦 → g z = 0)
    (hcm : Measurable c) (hcb : ∀ z, |c z| ≤ H) (hK : IsCompact K) (hcs : ∀ z, z ∉ K → c z = 0)
    (m : ℕ) (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ => ∫ z, mollConv (eiφ n) g z ^ m * c z) atTop
      (𝓝 (∫ z, g z ^ m * c z)) := by
  have hcI : Integrable c := integrable_of_bdd_compact hcm (C := H) hcb hK hcs
  have hL1 : Tendsto (fun n : ℕ => ∫ z, |mollConv (eiφ n) g z ^ m - g z ^ m|) atTop
      (𝓝 0) := by
    have := trkH1_pow_weight_L1 h𝒦 m hm hCg hgm hg0 hgC hgs
      (w := fun _ => 1) (W := 1) (fun z => by simp)
    simpa only [mul_one] using this
  have := ei_tendsto_prod_L1 (x := fun n z => mollConv (eiφ n) g z ^ m)
    (h := fun _ => c) (x0 := fun z => g z ^ m) (h0 := c) (M := Cg ^ m) (H := H)
    (pow_nonneg hCg m)
    (fun z => by
      rw [abs_of_nonneg (pow_nonneg (hg0 z) m)]
      exact pow_le_pow_left₀ (hg0 z) (hgC z) m)
    (fun n z => hcb z) hcb
    (fun n => ei_pow_mollConv_integrable n h𝒦 hgm hg0 hgC hgs m hm)
    (ei_pow_integrable h𝒦 hgm hg0 hgC hgs m hm)
    (fun n => hcI) hcI hL1 (by simp only [sub_self, abs_zero, integral_zero]; exact tendsto_const_nhds)
  exact this

/-- Fixed-time limit of `∫ G_δ^m c` for a continuous weight `c`. -/
theorem trkH1_pow_cont {k : ℕ} {g : (Fin k → Phase) → ℝ} {𝒦 : Set (Fin k → Phase)}
    (h𝒦 : IsCompact 𝒦) {Cg : ℝ} (hCg : 0 ≤ Cg) (hgm : Measurable g) (hg0 : ∀ z, 0 ≤ g z)
    (hgC : ∀ z, g z ≤ Cg) (hgs : ∀ z, z ∉ 𝒦 → g z = 0) {c : (Fin k → Phase) → ℝ}
    (hc : Continuous c) (m : ℕ) (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ => ∫ z, mollConv (eiφ n) g z ^ m * c z) atTop
      (𝓝 (∫ z, g z ^ m * c z)) := by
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
  have hLim := trkH1_tendsto_pow_weight h𝒦 hCg (le_max_right _ _) hgm hg0 hgC hgs hcm hcb hK1 hcs
    m hm
  have e1 : ∀ n : ℕ, (∫ z, mollConv (eiφ n) g z ^ m * c z)
      = ∫ z, mollConv (eiφ n) g z ^ m * (cthickening 1 𝒦).indicator c z := by
    intro n
    congr 1
    funext z
    by_cases hz : z ∈ cthickening 1 𝒦
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz, ei_G_zero_off n hgs hz, zero_pow (by omega : m ≠ 0)]
      ring
  have e2 : (∫ z, g z ^ m * c z) = ∫ z, g z ^ m * (cthickening 1 𝒦).indicator c z := by
    congr 1
    funext z
    by_cases hz : z ∈ cthickening 1 𝒦
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz, hgs z (fun h => hz (self_subset_cthickening 𝒦 h)),
        zero_pow (by omega : m ≠ 0)]
      ring
  rw [e2]
  exact Tendsto.congr (fun n => (e1 n).symm) hLim

/-- Squares and powers: `x² ≤ 1 + x^q` for `x ≥ 0` and `q ≥ 2`. -/
theorem trkH1_sq_le_one_add_pow {q : ℕ} (hq : 2 ≤ q) (x : ℝ) (hx : 0 ≤ x) :
    x ^ 2 ≤ 1 + x ^ q := by
  rcases le_total x 1 with h | h
  · nlinarith [pow_nonneg hx q]
  · have h2 : x ^ 2 ≤ x ^ q := pow_le_pow_right₀ h hq
    nlinarith [pow_nonneg hx q]

/-- Integrability and an `L²` bound for the restriction of `J` to `cthickening 2 𝒦`,
from an `L^q` bound (`q ≥ 2`). -/
theorem trkH1_Jp_facts {k : ℕ} {J : (Fin k → Phase) → Pos} {𝒦 : Set (Fin k → Phase)}
    (h𝒦 : IsCompact 𝒦) {q : ℕ} (hq : 2 ≤ q) {CJ : ℝ} (hCJ : 0 ≤ CJ) (hJm : Measurable J)
    (hJl : ∫⁻ z, (‖J z‖₊ : ℝ≥0∞) ^ (q : ℝ) ≤ ENNReal.ofReal CJ) :
    Integrable (fun z => ‖(cthickening 2 𝒦).indicator J z‖ ^ 2)
    ∧ Integrable (fun z => ‖(cthickening 2 𝒦).indicator J z‖)
    ∧ Integrable ((cthickening 2 𝒦).indicator J)
    ∧ ∫ z, ‖(cthickening 2 𝒦).indicator J z‖ ^ 2
      ≤ (volume (cthickening 2 𝒦)).toReal + CJ := by
  have hKc2 : IsCompact (cthickening 2 𝒦) := h𝒦.cthickening
  have hm2 : MeasurableSet (cthickening 2 𝒦) := hKc2.isClosed.measurableSet
  have hJpm : Measurable ((cthickening 2 𝒦).indicator J) := hJm.indicator hm2
  have hl : ∫⁻ z, (‖(cthickening 2 𝒦).indicator J z‖₊ : ℝ≥0∞) ^ (q : ℝ) ≤ ENNReal.ofReal CJ := by
    refine (lintegral_mono fun z => ?_).trans hJl
    by_cases hz : z ∈ cthickening 2 𝒦
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz, nnNorm_zero, ENNReal.coe_zero,
        ENNReal.zero_rpow_of_pos (by exact_mod_cast (by omega : 0 < q))]
      exact zero_le
  obtain ⟨hP, hPle⟩ := trkH1_integrable_pow_of_lint hJpm hCJ hl
  have hpb1 : ∀ z, ‖(cthickening 2 𝒦).indicator J z‖
      ≤ (cthickening 2 𝒦).indicator (fun _ => (1 : ℝ)) z
      + ‖(cthickening 2 𝒦).indicator J z‖ ^ q := by
    intro z
    by_cases hz : z ∈ cthickening 2 𝒦
    · simp only [indicator_of_mem hz]
      exact trkH1_le_one_add_pow q (by omega) _ (norm_nonneg _)
    · simp [indicator_of_notMem hz]
  have hpb2 : ∀ z, ‖(cthickening 2 𝒦).indicator J z‖ ^ 2
      ≤ (cthickening 2 𝒦).indicator (fun _ => (1 : ℝ)) z
      + ‖(cthickening 2 𝒦).indicator J z‖ ^ q := by
    intro z
    by_cases hz : z ∈ cthickening 2 𝒦
    · simp only [indicator_of_mem hz]
      exact trkH1_sq_le_one_add_pow hq _ (norm_nonneg _)
    · simp [indicator_of_notMem hz]
  have hIind := integrable_indicator_const_of_isCompact hKc2 (1 : ℝ)
  have h2 : Integrable (fun z => ‖(cthickening 2 𝒦).indicator J z‖ ^ 2) :=
    Integrable.mono' (hIind.add hP) (hJpm.norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpb2 z)
  have h1 : Integrable (fun z => ‖(cthickening 2 𝒦).indicator J z‖) :=
    Integrable.mono' (hIind.add hP) hJpm.norm.aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpb1 z)
  have h0 : Integrable ((cthickening 2 𝒦).indicator J) :=
    (integrable_norm_iff hJpm.aestronglyMeasurable).1 h1
  refine ⟨h2, h1, h0, ?_⟩
  calc ∫ z, ‖(cthickening 2 𝒦).indicator J z‖ ^ 2
      ≤ ∫ z, ((cthickening 2 𝒦).indicator (fun _ => (1 : ℝ)) z
          + ‖(cthickening 2 𝒦).indicator J z‖ ^ q) :=
        integral_mono h2 (hIind.add hP) hpb2
    _ = (volume (cthickening 2 𝒦)).toReal
          + ∫ z, ‖(cthickening 2 𝒦).indicator J z‖ ^ q := by
        rw [integral_add hIind hP, integral_indicator_const (1 : ℝ) hm2]
        simp [Measure.real]
    _ ≤ (volume (cthickening 2 𝒦)).toReal + CJ := by linarith

/-- Pointwise identity moving the weight and the `J`-cutoff inside the mollification,
with arbitrary exponent `q - 2`. -/
theorem trkH1_sq_identity {k : ℕ} {g w : (Fin k → Phase) → ℝ} {J : (Fin k → Phase) → Pos}
    {𝒦 : Set (Fin k → Phase)} (q : ℕ) (hq : 3 ≤ q) (n : ℕ) (hgs : ∀ z, z ∉ 𝒦 → g z = 0)
    (z : Fin k → Phase) :
    mollConv (eiφ n) g z ^ (q - 2) * ‖mollConv (eiφ n) J z‖ ^ 2 * w z
      = mollConv (eiφ n) g z ^ (q - 2) * ((cthickening 1 𝒦).indicator w z)
        * ‖mollConv (eiφ n) ((cthickening 2 𝒦).indicator J) z‖ ^ 2 := by
  by_cases hz : z ∈ cthickening (1 / ((n : ℝ) + 1)) 𝒦
  · have hzK1 : z ∈ cthickening 1 𝒦 := cthickening_mono (ei_delta_le_one n) 𝒦 hz
    rw [ei_mollConv_indicator (by positivity) (ei_delta_le_one n) hz,
      indicator_of_mem hzK1]
    ring
  · rw [mollConv_eq_zero_of_far (1 / ((n : ℝ) + 1)) (by positivity) hgs hz,
      zero_pow (by omega : q - 2 ≠ 0)]
    ring

/-- Uniform bound for the `A`-term `∫ G_δ^q c` on `cthickening 1 𝒦` for all `δ_n`. -/
theorem trkH1_A_bound {k : ℕ} {g c : (Fin k → Phase) → ℝ} {𝒦 : Set (Fin k → Phase)}
    (h𝒦 : IsCompact 𝒦) {Cg H : ℝ} (hCg : 0 ≤ Cg) (hH : 0 ≤ H) (hgm : Measurable g)
    (hg0 : ∀ z, 0 ≤ g z) (hgC : ∀ z, g z ≤ Cg) (hgs : ∀ z, z ∉ 𝒦 → g z = 0)
    (hcb : ∀ z ∈ cthickening 1 𝒦, |c z| ≤ H) (q : ℕ) (hq : 1 ≤ q) (n : ℕ) :
    |∫ z, mollConv (eiφ n) g z ^ q * c z|
      ≤ Cg ^ q * H * (volume (cthickening 1 𝒦)).toReal := by
  refine (abs_integral_le_integral_abs).trans (integral_le_of_support_le h𝒦.cthickening
    (c := Cg ^ q * H) (fun z => abs_nonneg _) (fun z hz => ?_) (fun z hz => ?_))
  · have hG0 := mollConv_nonneg_real (1 / ((n : ℝ) + 1)) (by positivity) hg0 z
    have hGC := mollConv_le_real (1 / ((n : ℝ) + 1)) (by positivity) hgm hg0 hgC z
    rw [abs_mul, abs_pow, abs_of_nonneg hG0]
    exact mul_le_mul (pow_le_pow_left₀ hG0 hGC q) (hcb z hz) (abs_nonneg _) (pow_nonneg hCg q)
  · rw [ei_G_zero_off n hgs hz, zero_pow (by omega : q ≠ 0)]
    simp

/-- Uniform bound for the `J`-term: `∫ G_δ^(q-2) ‖φ_δ ⋆ J‖² w ≤ Cg^(q-2) W (vol + CJ)`
for all `δ_n`, with `q ≥ 2`. -/
theorem trkH1_sq_bound {k : ℕ} {g w : (Fin k → Phase) → ℝ} {J : (Fin k → Phase) → Pos}
    {𝒦 : Set (Fin k → Phase)} (h𝒦 : IsCompact 𝒦) {q : ℕ} (hq : 3 ≤ q) {Cg W CJ : ℝ}
    (hCg : 0 ≤ Cg) (hW : 0 ≤ W)
    (hCJ : 0 ≤ CJ) (hgm : Measurable g) (hg0 : ∀ z, 0 ≤ g z) (hgC : ∀ z, g z ≤ Cg)
    (hgs : ∀ z, z ∉ 𝒦 → g z = 0) (hw0 : ∀ z, 0 ≤ w z)
    (hwW : ∀ z ∈ cthickening 1 𝒦, |w z| ≤ W) (hJm : Measurable J)
    (hJl : ∫⁻ z, (‖J z‖₊ : ℝ≥0∞) ^ (q : ℝ) ≤ ENNReal.ofReal CJ) (n : ℕ) :
    ∫ z, mollConv (eiφ n) g z ^ (q - 2) * ‖mollConv (eiφ n) J z‖ ^ 2 * w z
      ≤ Cg ^ (q - 2) * W * ((volume (cthickening 2 𝒦)).toReal + CJ) := by
  obtain ⟨hK2a, hK2b, hK2c, hK2d⟩ := trkH1_Jp_facts h𝒦 (by omega) hCJ hJm hJl
  have hsq := ei_sq_mollConv_bound n hK2c hK2b hK2a
  have hwp0 : ∀ z, 0 ≤ (cthickening 1 𝒦).indicator w z := fun z => by
    by_cases hz : z ∈ cthickening 1 𝒦
    · rw [indicator_of_mem hz]; exact hw0 z
    · rw [indicator_of_notMem hz]
  have hwpW : ∀ z, (cthickening 1 𝒦).indicator w z ≤ W := fun z => by
    by_cases hz : z ∈ cthickening 1 𝒦
    · rw [indicator_of_mem hz]; exact (le_abs_self _).trans (hwW z hz)
    · rw [indicator_of_notMem hz]; exact hW
  have hGb : ∀ z, 0 ≤ mollConv (eiφ n) g z ∧ mollConv (eiφ n) g z ≤ Cg := fun z =>
    ⟨mollConv_nonneg_real (1 / ((n : ℝ) + 1)) (by positivity) hg0 z,
      mollConv_le_real (1 / ((n : ℝ) + 1)) (by positivity) hgm hg0 hgC z⟩
  calc ∫ z, mollConv (eiφ n) g z ^ (q - 2) * ‖mollConv (eiφ n) J z‖ ^ 2 * w z
      = ∫ z, mollConv (eiφ n) g z ^ (q - 2) * ((cthickening 1 𝒦).indicator w z)
        * ‖mollConv (eiφ n) ((cthickening 2 𝒦).indicator J) z‖ ^ 2 :=
        integral_congr_ae (ae_of_all _ fun z => trkH1_sq_identity q (by omega) n hgs z)
    _ ≤ ∫ z, (Cg ^ (q - 2) * W) * ‖mollConv (eiφ n) ((cthickening 2 𝒦).indicator J) z‖ ^ 2 := by
        refine integral_mono_of_nonneg (ae_of_all _ fun z => ?_) (hsq.1.const_mul _)
          (ae_of_all _ fun z => ?_)
        · exact mul_nonneg (mul_nonneg (pow_nonneg (hGb z).1 (q - 2)) (hwp0 z)) (sq_nonneg _)
        · exact mul_le_mul_of_nonneg_right
            (mul_le_mul (pow_le_pow_left₀ (hGb z).1 (hGb z).2 (q - 2)) (hwpW z)
              (hwp0 z) (pow_nonneg hCg (q - 2))) (sq_nonneg _)
    _ = Cg ^ (q - 2) * W * ∫ z, ‖mollConv (eiφ n) ((cthickening 2 𝒦).indicator J) z‖ ^ 2 :=
        integral_const_mul _ _
    _ ≤ Cg ^ (q - 2) * W * ∫ z, ‖(cthickening 2 𝒦).indicator J z‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsq.2 (mul_nonneg (pow_nonneg hCg (q - 2)) hW)
    _ ≤ Cg ^ (q - 2) * W * ((volume (cthickening 2 𝒦)).toReal + CJ) :=
        mul_le_mul_of_nonneg_left hK2d (mul_nonneg (pow_nonneg hCg (q - 2)) hW)

end VPFPChaos.Tracking.H1
