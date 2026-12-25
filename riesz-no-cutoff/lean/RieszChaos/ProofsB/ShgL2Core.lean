module

public import RieszChaos.ProofsB.ShgL2Ton
public import RieszChaos.ProofsB.ShgL2Pair

/-!
# Core L² estimate for the M1 shell integrals (TeX eq:shell, second line)

For a fixed reference phase `x`, an integrand `F u x w` bounded by
`K 2^α r^{-α} 1_{A_u}(w) + K r^{3-α}` on `(0,h]` has
`∫ dμ_s(w) (∫_0^h F u x w du)² ≤ C² h r^{2d}`, with `C = 10 (K 2^α + K)(1 + C₁ + C_v)`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos

lemma shg_rpow_le {α d r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hdα : d ≤ 2 - α) (hd0 : 0 ≤ d) :
    r ^ (4 - 2 * α) ≤ r ^ (2 * d) ∧ r ^ (6 - 2 * α) ≤ r ^ (2 * d) :=
  ⟨Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith),
    Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)⟩

/-- The numerical comparison behind the L² constant. -/
lemma shg_numeric {α d r h K a s1 : ℝ} (hK0 : 0 ≤ K) (ha0 : 0 ≤ a) (hs1 : 0 ≤ s1)
    (hr : 0 < r) (hr1 : r ≤ 1) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hdα : d ≤ 2 - α) (hd0 : 0 ≤ d) :
    2 * (K * a * r ^ (-α)) ^ 2 * (3 * s1 * h * (2 * r) ^ 4) + 2 * (K * r ^ (3 - α)) ^ 2 * h ^ 2
      ≤ (10 * (K * a + K) * (1 + s1)) ^ 2 * h * r ^ (2 * d) := by
  obtain ⟨hX, hY⟩ := shg_rpow_le (α := α) hr hr1 hdα hd0
  have hA : (r ^ (-α)) ^ 2 * r ^ (4 : ℕ) = r ^ (4 - 2 * α) := by
    rw [sq, show (4 : ℝ) - 2 * α = (-α) + (-α) + ((4 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_add hr, Real.rpow_add hr, Real.rpow_natCast]
  have hB : (r ^ (3 - α)) ^ 2 = r ^ (6 - 2 * α) := by
    rw [sq, ← Real.rpow_add hr]
    congr 1
    ring
  have e : 2 * (K * a * r ^ (-α)) ^ 2 * (3 * s1 * h * (2 * r) ^ 4) + 2 * (K * r ^ (3 - α)) ^ 2 * h ^ 2
      = 96 * K ^ 2 * a ^ 2 * s1 * h * ((r ^ (-α)) ^ 2 * r ^ (4 : ℕ)) +
        2 * K ^ 2 * h ^ 2 * (r ^ (3 - α)) ^ 2 := by ring
  rw [e, hA, hB]
  have hP0 : 0 ≤ r ^ (2 * d) := by positivity
  have hY0 : 0 ≤ r ^ (6 - 2 * α) := by positivity
  have hQ : 96 * K ^ 2 * a ^ 2 * s1 + 2 * K ^ 2 ≤ (10 * (K * a + K) * (1 + s1)) ^ 2 := by
    have e2 : (10 * (K * a + K) * (1 + s1)) ^ 2 = 100 * ((K * a + K) ^ 2) * ((1 + s1) ^ 2) := by
      ring
    rw [e2]
    have hA2 : K ^ 2 * a ^ 2 + K ^ 2 ≤ (K * a + K) ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg hK0 hK0) ha0]
    have hB2 : s1 ≤ (1 + s1) ^ 2 := by nlinarith
    have hB3 : 1 ≤ (1 + s1) ^ 2 := by nlinarith
    have hC : (K ^ 2 * a ^ 2 + K ^ 2) * (1 + s1) ^ 2 ≤ (K * a + K) ^ 2 * (1 + s1) ^ 2 :=
      mul_le_mul_of_nonneg_right hA2 (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hB2 (by positivity : (0 : ℝ) ≤ K ^ 2 * a ^ 2),
      mul_le_mul_of_nonneg_left hB3 (by positivity : (0 : ℝ) ≤ K ^ 2),
      mul_nonneg (mul_nonneg (sq_nonneg K) (sq_nonneg a)) hs1]
  have hXP : r ^ (4 - 2 * α) ≤ r ^ (2 * d) := hX
  have hYP : r ^ (6 - 2 * α) ≤ r ^ (2 * d) := hY
  have h1 : 96 * K ^ 2 * a ^ 2 * s1 * h * r ^ (4 - 2 * α) ≤
      96 * K ^ 2 * a ^ 2 * s1 * h * r ^ (2 * d) :=
    mul_le_mul_of_nonneg_left hXP (by positivity)
  have h2 : h ^ 2 * r ^ (6 - 2 * α) ≤ h * r ^ (2 * d) := by
    nlinarith [mul_nonneg (mul_nonneg hh0 hY0) (sub_nonneg.2 hh1),
      mul_le_mul_of_nonneg_left hYP hh0]
  have h3 : 2 * K ^ 2 * h ^ 2 * r ^ (6 - 2 * α) ≤ 2 * K ^ 2 * (h * r ^ (2 * d)) := by
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * K ^ 2)
    nlinarith [this]
  have hfin : (96 * K ^ 2 * a ^ 2 * s1 + 2 * K ^ 2) * (h * r ^ (2 * d)) ≤
      (10 * (K * a + K) * (1 + s1)) ^ 2 * (h * r ^ (2 * d)) :=
    mul_le_mul_of_nonneg_right hQ (by positivity)
  nlinarith [h1, h3, hfin]

/-- The core `L²` bound for a fixed reference phase. -/
theorem shg_L2_core {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {d K C1 Cv u₀ : ℝ}
    (hα : 0 < α) (hT : 0 < T) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (hK0 : 0 ≤ K) (hC10 : 0 ≤ C1) (hCv0 : 0 ≤ Cv)
    (hC1 : ∀ r ∈ profileTimeInterval T, ∀ r' ∈ profileTimeInterval T,
      ∀ (x : Pos) (b : ℝ), 0 < b →
        vlasovMeasure f r {w : Phase | ‖position (Φ r' r w) - x‖ ≤ b} ≤
          ENNReal.ofReal (C1 * b ^ 3))
    (hvis : ∀ s ∈ profileTimeInterval T, ∀ u : ℝ, 0 ≤ u → u ≤ u₀ → s + u ∈ profileTimeInterval T →
      ∀ a b : ℝ, 0 < a → 0 < b → ∀ ζ x₁ : Pos,
        vlasovMeasure f s {w : Phase | ‖position w - ζ‖ ≤ a ∧
          ‖position (Φ (s + u) s w) - x₁‖ ≤ b} ≤ ENNReal.ofReal (Cv * visitBound2 a b u))
    (hu₀ : u₀ ≤ 1) (hd0 : 0 ≤ d) (hdα : d ≤ 2 - α)
    {s r h : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (hr : 0 < r) (hr1 : r ≤ 1) (hh0 : 0 ≤ h)
    (hh1 : h ≤ 1) (hhu : h ≤ u₀)
    (F : ℝ → Phase → Phase → ℝ)
    (hF : ∀ u ∈ Ioc (0 : ℝ) h, ∀ x w : Phase,
      |F u x w| ≤ K * (2 : ℝ) ^ α * r ^ (-α) *
          (shgVis T Φ s r x u).indicator (fun _ => (1 : ℝ)) w + K * r ^ (3 - α))
    (x : Phase) :
    ∫⁻ w, ENNReal.ofReal ((∫ u in (0 : ℝ)..h, F u x w) ^ 2) ∂(vlasovMeasure f s)
      ≤ ENNReal.ofReal ((10 * (K * (2 : ℝ) ^ α + K) * (1 + (C1 + Cv))) ^ 2 * h * r ^ (2 * d)) := by
  have hsI : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hcA0 : 0 ≤ K * (2 : ℝ) ^ α * r ^ (-α) := by positivity
  have hcC0 : 0 ≤ K * r ^ (3 - α) := by positivity
  -- pointwise bound on the integral
  have hPb : ∀ w : Phase, |∫ u in (0 : ℝ)..h, F u x w| ≤
      K * (2 : ℝ) ^ α * r ^ (-α) * (∫ u in (0 : ℝ)..h,
        (shgVis T Φ s r x u).indicator (fun _ => (1 : ℝ)) w) + K * r ^ (3 - α) * h := by
    intro w
    have hint : IntervalIntegrable (fun u : ℝ =>
        (shgVis T Φ s r x u).indicator (fun _ => (1 : ℝ)) w) volume 0 h := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hh0]
      exact (integrable_const (1 : ℝ)).indicator (shg_offset_set hT hframe hsI x w)
    have hg : IntervalIntegrable (fun u : ℝ => K * (2 : ℝ) ^ α * r ^ (-α) *
        (shgVis T Φ s r x u).indicator (fun _ => (1 : ℝ)) w + K * r ^ (3 - α)) volume 0 h :=
      (hint.const_mul _).add intervalIntegrable_const
    have hbound := intervalIntegral.norm_integral_le_of_norm_le (f := fun u => F u x w) hh0
      (Eventually.of_forall fun u (hu : u ∈ Ioc (0 : ℝ) h) => by
        rw [Real.norm_eq_abs]; exact hF u hu x w) hg
    rw [intervalIntegral.integral_add (hint.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hbound
    rw [Real.norm_eq_abs] at hbound
    simp only [smul_eq_mul] at hbound
    linarith [hbound, mul_comm h (K * r ^ (3 - α))]
  have hsq : ∀ w : Phase, ENNReal.ofReal ((∫ u in (0 : ℝ)..h, F u x w) ^ 2) ≤
      ENNReal.ofReal (2 * (K * (2 : ℝ) ^ α * r ^ (-α)) ^ 2) *
        (∫⁻ u in Ioc (0 : ℝ) h, (shgVis T Φ s r x u).indicator (fun _ => (1 : ℝ≥0∞)) w) ^ 2 +
      ENNReal.ofReal (2 * (K * r ^ (3 - α)) ^ 2 * h ^ 2) := by
    intro w
    have hJ0 : 0 ≤ ∫ u in (0 : ℝ)..h, (shgVis T Φ s r x u).indicator (fun _ => (1 : ℝ)) w :=
      intervalIntegral.integral_nonneg hh0
        (fun u _ => indicator_nonneg (fun _ _ => zero_le_one) _)
    have hJE := shg_J_ofReal (r := r) hT hframe hsI hh0 x w
    rw [← hJE]
    have hPb' := hPb w
    have hsum : (∫ u in (0 : ℝ)..h, F u x w) ^ 2 ≤
        (2 * (K * (2 : ℝ) ^ α * r ^ (-α)) ^ 2) *
          (∫ u in (0 : ℝ)..h, (shgVis T Φ s r x u).indicator (fun _ => (1 : ℝ)) w) ^ 2 +
        2 * (K * r ^ (3 - α)) ^ 2 * h ^ 2 := by
      have hc := mul_nonneg hcA0 hJ0
      have hsq2 := sq_abs (∫ u in (0 : ℝ)..h, F u x w)
      have hab : |∫ u in (0 : ℝ)..h, F u x w| ^ 2 ≤
          (K * (2 : ℝ) ^ α * r ^ (-α) * (∫ u in (0 : ℝ)..h,
            (shgVis T Φ s r x u).indicator (fun _ => (1 : ℝ)) w) + K * r ^ (3 - α) * h) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hPb' 2
      nlinarith [sq_nonneg ((K * (2 : ℝ) ^ α * r ^ (-α)) *
          (∫ u in (0 : ℝ)..h, (shgVis T Φ s r x u).indicator (fun _ => (1 : ℝ)) w) -
          K * r ^ (3 - α) * h)]
    calc ENNReal.ofReal ((∫ u in (0 : ℝ)..h, F u x w) ^ 2)
        ≤ ENNReal.ofReal (2 * (K * (2 : ℝ) ^ α * r ^ (-α)) ^ 2 *
            (∫ u in (0 : ℝ)..h, (shgVis T Φ s r x u).indicator (fun _ => (1 : ℝ)) w) ^ 2 +
            2 * (K * r ^ (3 - α)) ^ 2 * h ^ 2) := ENNReal.ofReal_le_ofReal hsum
      _ = ENNReal.ofReal (2 * (K * (2 : ℝ) ^ α * r ^ (-α)) ^ 2) *
            ENNReal.ofReal (∫ u in (0 : ℝ)..h, (shgVis T Φ s r x u).indicator (fun _ => (1 : ℝ)) w) ^ 2 +
          ENNReal.ofReal (2 * (K * r ^ (3 - α)) ^ 2 * h ^ 2) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow hJ0]
  have hI2m : Measurable (fun w : Phase =>
      (∫⁻ u in Ioc (0 : ℝ) h, (shgVis T Φ s r x u).indicator (fun _ => (1 : ℝ≥0∞)) w) ^ 2) := by
    have hm : Measurable (fun p : Phase × ℝ =>
        (shgVis T Φ s r x p.2).indicator (fun _ => (1 : ℝ≥0∞)) p.1) :=
      shg_visit_joint_comp hT hframe hsI x (fun p : Phase × ℝ => p.2) (fun p : Phase × ℝ => p.1)
        measurable_snd measurable_fst
    exact (hm.lintegral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) h))).pow_const 2
  have hnum := shg_numeric (α := α) (d := d) (r := r) (h := h) (K := K) (a := (2 : ℝ) ^ α)
    (s1 := C1 + Cv) hK0 (by positivity) (by linarith) hr hr1 hh0 hh1 hdα hd0
  calc ∫⁻ w, ENNReal.ofReal ((∫ u in (0 : ℝ)..h, F u x w) ^ 2) ∂(vlasovMeasure f s)
      ≤ ∫⁻ w, (ENNReal.ofReal (2 * (K * (2 : ℝ) ^ α * r ^ (-α)) ^ 2) *
          (∫⁻ u in Ioc (0 : ℝ) h, (shgVis T Φ s r x u).indicator (fun _ => (1 : ℝ≥0∞)) w) ^ 2 +
          ENNReal.ofReal (2 * (K * r ^ (3 - α)) ^ 2 * h ^ 2)) ∂(vlasovMeasure f s) :=
        lintegral_mono hsq
    _ = ENNReal.ofReal (2 * (K * (2 : ℝ) ^ α * r ^ (-α)) ^ 2) *
          ∫⁻ q, vlasovMeasure f s (shgVis T Φ s r x q.1 ∩ shgVis T Φ s r x q.2)
            ∂((volume.restrict (Ioc (0 : ℝ) h)).prod (volume.restrict (Ioc (0 : ℝ) h))) +
        ENNReal.ofReal (2 * (K * r ^ (3 - α)) ^ 2 * h ^ 2) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hI2m,
          lintegral_const, shg_tonelli hT hframe hsI x, shg_mass hbase hframe hsI, mul_one]
    _ ≤ ENNReal.ofReal (2 * (K * (2 : ℝ) ^ α * r ^ (-α)) ^ 2) *
          ENNReal.ofReal (3 * (C1 + Cv) * h * (2 * r) ^ 4) +
        ENNReal.ofReal (2 * (K * r ^ (3 - α)) ^ 2 * h ^ 2) :=
        add_le_add (mul_le_mul' le_rfl (shg_pair_integral hT hframe hC10 hCv0 hC1 hvis hs hr hh0
          hh1 hhu hu₀ x)) le_rfl
    _ = ENNReal.ofReal (2 * (K * (2 : ℝ) ^ α * r ^ (-α)) ^ 2 * (3 * (C1 + Cv) * h * (2 * r) ^ 4) +
          2 * (K * r ^ (3 - α)) ^ 2 * h ^ 2) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        exact (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith [hnum])

end RieszChaos.ProofsB
