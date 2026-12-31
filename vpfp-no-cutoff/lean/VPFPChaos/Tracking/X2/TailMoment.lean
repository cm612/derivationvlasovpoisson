module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# A moment bound from a Gaussian tail

If a nonnegative random variable `X` has the tail bound
`P(u ≤ X) ≤ M exp (-a (u² - u0²))` for `u ≥ u0 ≥ 1`, then its `r`-th moment
(`r ≥ 1`) is at most
`(r + 1) u0^r + M * (r 2^r u0^r + r (1/2) Γ(r/2) (a/2)^{-r/2})`.

The proof is the layer-cake formula for the `r`-th moment and the Gaussian
integral `∫_0^∞ t^{r-1} exp (-b t²) dt = (1/2) Γ(r/2) b^{-r/2}`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open MeasureTheory ProbabilityTheory Filter Topology Set Classical
open scoped NNReal ENNReal

/-- `∫_0^x r t^{r-1} dt = x^r` for `r ≥ 1` and `x ≥ 0`. -/
lemma trkX2_integral_r_mul_pow {r : ℝ} (hr : 1 ≤ r) {x : ℝ} (_hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..x, r * t ^ (r - 1) = x ^ r := by
  have hr0 : r ≠ 0 := ne_of_gt (by linarith)
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
  rw [show r - 1 + 1 = r by ring, Real.zero_rpow hr0, sub_zero, mul_div_cancel₀ _ hr0]

/-- The Gaussian integral `∫_0^∞ r t^{r-1} e^{-b t²} dt = r (1/2) Γ(r/2) b^{-r/2}`. -/
lemma trkX2_integral_r_pow_exp {r b : ℝ} (hr : 1 ≤ r) (hb : 0 < b) :
    ∫ t in Ioi (0 : ℝ), r * t ^ (r - 1) * Real.exp (-b * t ^ 2)
      = r * ((1 / 2) * Real.Gamma (r / 2) * b ^ (-(r / 2))) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := r - 1) (b := b)
    two_pos (by linarith : (-1 : ℝ) < r - 1) hb
  have heq : ∫ t in Ioi (0 : ℝ), r * t ^ (r - 1) * Real.exp (-b * t ^ 2)
      = r * ∫ t in Ioi (0 : ℝ), t ^ (r - 1) * Real.exp (-b * t ^ (2 : ℝ)) := by
    rw [← integral_const_mul]
    congr 1
    funext t
    rw [Real.rpow_two]
    ring
  rw [heq, h]
  have hq : r - 1 + 1 = r := by ring
  rw [hq]
  ring

/-- **Moment bound from a Gaussian tail.** -/
theorem trkX2_moment_le_of_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hXm : AEMeasurable X P) (hXnn : ∀ ω, 0 ≤ X ω)
    {r : ℝ} (hr : 1 ≤ r) {a u0 M : ℝ} (ha : 0 < a) (hu0 : 1 ≤ u0) (hM : 0 ≤ M)
    (htail : ∀ u : ℝ, u0 ≤ u →
      P {ω | u ≤ X ω} ≤ ENNReal.ofReal (M * Real.exp (-(a * (u ^ 2 - u0 ^ 2))))) :
    ∫⁻ ω, ENNReal.ofReal (X ω ^ r) ∂P
      ≤ ENNReal.ofReal
          ((r + 1) * u0 ^ r + M * (r * 2 ^ r * u0 ^ r
            + r * (1 / 2) * Real.Gamma (r / 2) * (a / 2) ^ (-(r / 2)))) := by
  have hr0 : 0 ≤ r := by linarith
  have hu0pos : 0 < u0 := by linarith
  -- layer cake identity
  have hLC := lintegral_comp_eq_lintegral_meas_le_mul P (f := X)
    (g := fun t => r * t ^ (r - 1))
    (ae_of_all _ hXnn) hXm
    (fun t _ => (continuous_const.mul (continuous_id.rpow_const
      fun _ => Or.inr (by linarith : (0 : ℝ) ≤ r - 1))).intervalIntegrable _ _)
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht =>
      mul_nonneg (by linarith) (Real.rpow_nonneg (le_of_lt ht) _)))
  have hL : ∫⁻ ω, ENNReal.ofReal (∫ t in (0 : ℝ)..X ω, r * t ^ (r - 1)) ∂P
      = ∫⁻ ω, ENNReal.ofReal (X ω ^ r) ∂P :=
    lintegral_congr fun ω => by rw [trkX2_integral_r_mul_pow hr (hXnn ω)]
  rw [hL] at hLC
  rw [hLC]
  set F : ℝ → ℝ≥0∞ := fun t =>
    P {ω | t ≤ X ω} * ENNReal.ofReal (r * t ^ (r - 1)) with hF
  have hsplit : ∫⁻ t in Ioi (0 : ℝ), F t
      ≤ (∫⁻ t in Ioc (0 : ℝ) u0, F t) + (∫⁻ t in Ioi u0, F t) := by
    have hsub : Ioi (0 : ℝ) ⊆ Ioc (0 : ℝ) u0 ∪ Ioi u0 := by
      intro t ht
      rcases le_or_gt t u0 with h | h
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr h
    refine (lintegral_mono_set hsub).trans ?_
    exact lintegral_union_le F (Ioc 0 u0) (Ioi u0)
  -- first piece: `P{t ≤ X} ≤ 1` and `t^{r-1} ≤ u0^{r-1}`
  have hfirst : ∫⁻ t in Ioc (0 : ℝ) u0, F t ≤ ENNReal.ofReal (r * u0 ^ r) := by
    have hpt : ∀ t ∈ Ioc (0 : ℝ) u0, F t ≤ ENNReal.ofReal (r * u0 ^ (r - 1)) := by
      intro t ht
      have htpos : 0 < t := ht.1
      have htle : t ≤ u0 := ht.2
      have hP1 : P {ω | t ≤ X ω} ≤ 1 := by
        calc P {ω | t ≤ X ω} ≤ P univ := measure_mono (subset_univ _)
          _ = 1 := measure_univ
      have hrpow : t ^ (r - 1) ≤ u0 ^ (r - 1) :=
        Real.rpow_le_rpow htpos.le htle (by linarith : 0 ≤ r - 1)
      have hcoef : r * t ^ (r - 1) ≤ r * u0 ^ (r - 1) :=
        mul_le_mul_of_nonneg_left hrpow (by linarith)
      calc F t = P {ω | t ≤ X ω} * ENNReal.ofReal (r * t ^ (r - 1)) := rfl
        _ ≤ 1 * ENNReal.ofReal (r * u0 ^ (r - 1)) := by
            gcongr
        _ = ENNReal.ofReal (r * u0 ^ (r - 1)) := one_mul _
    have hint : ∫⁻ t in Ioc (0 : ℝ) u0, ENNReal.ofReal (r * u0 ^ (r - 1))
        = ENNReal.ofReal (r * u0 ^ r) := by
      rw [setLIntegral_const, Real.volume_Ioc]
      have hpow : u0 ^ (r - 1) * u0 = u0 ^ r := by
        have h := Real.rpow_add hu0pos (r - 1) 1
        rw [show r - 1 + 1 = r by ring, Real.rpow_one] at h
        exact h.symm
      have hnn : 0 ≤ r * u0 ^ (r - 1) :=
        mul_nonneg (by linarith) (Real.rpow_nonneg hu0pos.le _)
      rw [← ENNReal.ofReal_mul hnn, sub_zero]
      congr 1
      rw [mul_assoc, hpow]
    refine (setLIntegral_mono' measurableSet_Ioc hpt).trans ?_
    rw [hint]
  -- second piece: use the tail bound and split at `√2 u0`
  have hsecond : ∫⁻ t in Ioi u0, F t
      ≤ ENNReal.ofReal (M * (r * 2 ^ r * u0 ^ r
          + r * (1 / 2) * Real.Gamma (r / 2) * (a / 2) ^ (-(r / 2)))) := by
    have hpt : ∀ t ∈ Ioi u0, F t
        ≤ ENNReal.ofReal (M * Real.exp (-(a * (t ^ 2 - u0 ^ 2)))) *
            ENNReal.ofReal (r * t ^ (r - 1)) := by
      intro t ht
      have ht0 : 0 < t := lt_trans hu0pos ht
      have h1 := htail t ht.le
      have h2 : 0 ≤ r * t ^ (r - 1) := mul_nonneg (by linarith) (Real.rpow_nonneg ht0.le _)
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    have hmid : ∫⁻ t in Ioi u0, F t
        ≤ ENNReal.ofReal M * ∫⁻ t in Ioi u0,
            ENNReal.ofReal (Real.exp (-(a * (t ^ 2 - u0 ^ 2))) * (r * t ^ (r - 1))) := by
      have h1 : ∫⁻ t in Ioi u0, F t
          ≤ ∫⁻ t in Ioi u0, (fun t : ℝ => ENNReal.ofReal M *
              ENNReal.ofReal (Real.exp (-(a * (t ^ 2 - u0 ^ 2))) * (r * t ^ (r - 1)))) t := by
        refine (setLIntegral_mono' measurableSet_Ioi ?_)
        intro t ht
        calc F t
            ≤ ENNReal.ofReal (M * Real.exp (-(a * (t ^ 2 - u0 ^ 2)))) *
                ENNReal.ofReal (r * t ^ (r - 1)) := hpt t ht
          _ = ENNReal.ofReal M * ENNReal.ofReal
                (Real.exp (-(a * (t ^ 2 - u0 ^ 2))) * (r * t ^ (r - 1))) := by
              rw [ENNReal.ofReal_mul hM, ENNReal.ofReal_mul (Real.exp_pos _).le]
              ring
      refine h1.trans ?_
      rw [lintegral_const_mul'' _ (by fun_prop)]
    -- split `Ioi u0` at `c = √2 * u0`
    set c : ℝ := Real.sqrt 2 * u0 with hc
    have hcpos : 0 < c := by rw [hc]; positivity
    have hcu : u0 < c := by
      rw [hc]
      have h2 : (1 : ℝ) < Real.sqrt 2 := Real.one_lt_sqrt_two
      nlinarith
    have hsub2 : Ioi u0 ⊆ Ioc u0 c ∪ Ioi c := by
      intro t ht
      rcases le_or_gt t c with h | h
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr h
    have hsplit2 : ∫⁻ t in Ioi u0,
          ENNReal.ofReal (Real.exp (-(a * (t ^ 2 - u0 ^ 2))) * (r * t ^ (r - 1)))
        ≤ (∫⁻ t in Ioc u0 c, ENNReal.ofReal (Real.exp (-(a * (t ^ 2 - u0 ^ 2))) * (r * t ^ (r - 1))))
          + (∫⁻ t in Ioi c, ENNReal.ofReal (Real.exp (-(a * (t ^ 2 - u0 ^ 2))) * (r * t ^ (r - 1)))) := by
      refine (lintegral_mono_set hsub2).trans ?_
      exact lintegral_union_le _ _ _
    -- piece `(u0, c]`
    have hA : ∫⁻ t in Ioc u0 c,
          ENNReal.ofReal (Real.exp (-(a * (t ^ 2 - u0 ^ 2))) * (r * t ^ (r - 1)))
        ≤ ENNReal.ofReal (r * 2 ^ r * u0 ^ r) := by
      have hptA : ∀ t ∈ Ioc u0 c,
          ENNReal.ofReal (Real.exp (-(a * (t ^ 2 - u0 ^ 2))) * (r * t ^ (r - 1)))
            ≤ ENNReal.ofReal (r * 2 ^ r * u0 ^ (r - 1)) := by
        intro t ht
        have ht0 : 0 < t := lt_trans hu0pos ht.1
        have htc : t ≤ c := ht.2
        have hexp_le : Real.exp (-(a * (t ^ 2 - u0 ^ 2))) ≤ 1 := by
          have hsq : 0 ≤ t ^ 2 - u0 ^ 2 := by
            have hgt : u0 < t := ht.1
            nlinarith [hu0pos]
          have h1 : -(a * (t ^ 2 - u0 ^ 2)) ≤ 0 := by nlinarith [ha, hsq]
          calc Real.exp (-(a * (t ^ 2 - u0 ^ 2))) ≤ Real.exp 0 := Real.exp_le_exp.mpr h1
            _ = 1 := Real.exp_zero
        have hsqrt2 : Real.sqrt 2 ≤ 2 := by
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
        have ht_le : t ≤ 2 * u0 := by
          rw [hc] at htc
          nlinarith
        have hpow : t ^ (r - 1) ≤ (2 * u0) ^ (r - 1) :=
          Real.rpow_le_rpow ht0.le ht_le (by linarith : 0 ≤ r - 1)
        have h2u : (2 * u0) ^ (r - 1) = 2 ^ (r - 1) * u0 ^ (r - 1) :=
          Real.mul_rpow (by norm_num) hu0pos.le
        have hpow2 : (2 : ℝ) ^ (r - 1) ≤ (2 : ℝ) ^ r :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have hnonneg : 0 ≤ u0 ^ (r - 1) := Real.rpow_nonneg hu0pos.le _
        have ht2 : t ^ (r - 1) ≤ 2 ^ r * u0 ^ (r - 1) := by
          calc t ^ (r - 1) ≤ (2 * u0) ^ (r - 1) := hpow
            _ = 2 ^ (r - 1) * u0 ^ (r - 1) := h2u
            _ ≤ 2 ^ r * u0 ^ (r - 1) := mul_le_mul_of_nonneg_right hpow2 hnonneg
        have hprod : Real.exp (-(a * (t ^ 2 - u0 ^ 2))) * (r * t ^ (r - 1))
            ≤ r * 2 ^ r * u0 ^ (r - 1) := by
          calc Real.exp (-(a * (t ^ 2 - u0 ^ 2))) * (r * t ^ (r - 1))
              ≤ 1 * (r * t ^ (r - 1)) := by
                exact mul_le_mul_of_nonneg_right hexp_le
                  (mul_nonneg (by linarith) (Real.rpow_nonneg ht0.le _))
            _ = r * t ^ (r - 1) := one_mul _
            _ ≤ r * (2 ^ r * u0 ^ (r - 1)) := mul_le_mul_of_nonneg_left ht2 (by linarith)
            _ = r * 2 ^ r * u0 ^ (r - 1) := by rw [mul_assoc]
        exact ENNReal.ofReal_le_ofReal hprod
      refine (setLIntegral_mono' measurableSet_Ioc hptA).trans ?_
      rw [setLIntegral_const, Real.volume_Ioc]
      have hsqrt2 : Real.sqrt 2 ≤ 2 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      have hvol : c - u0 ≤ u0 := by
        rw [hc]
        nlinarith
      have hvolnn : 0 ≤ c - u0 := by linarith
      have hCnn : 0 ≤ r * 2 ^ r * u0 ^ (r - 1) :=
        mul_nonneg (mul_nonneg (by linarith) (by positivity)) (Real.rpow_nonneg hu0pos.le _)
      have hpow : u0 ^ (r - 1) * u0 = u0 ^ r := by
        have h := Real.rpow_add hu0pos (r - 1) 1
        rw [show r - 1 + 1 = r by ring, Real.rpow_one] at h
        exact h.symm
      calc ENNReal.ofReal (r * 2 ^ r * u0 ^ (r - 1)) * ENNReal.ofReal (c - u0)
          ≤ ENNReal.ofReal (r * 2 ^ r * u0 ^ (r - 1)) * ENNReal.ofReal u0 := by
              gcongr
        _ = ENNReal.ofReal (r * 2 ^ r * u0 ^ (r - 1) * u0) := by
              rw [← ENNReal.ofReal_mul hCnn]
        _ = ENNReal.ofReal (r * 2 ^ r * u0 ^ r) := by
              congr 1
              calc r * 2 ^ r * u0 ^ (r - 1) * u0
                  = (r * 2 ^ r) * (u0 ^ (r - 1) * u0) := by ring
                _ = (r * 2 ^ r) * u0 ^ r := by rw [hpow]
                _ = r * 2 ^ r * u0 ^ r := by ring
    -- piece `Ioi c`
    have hB : ∫⁻ t in Ioi c,
          ENNReal.ofReal (Real.exp (-(a * (t ^ 2 - u0 ^ 2))) * (r * t ^ (r - 1)))
        ≤ ENNReal.ofReal (r * (1 / 2) * Real.Gamma (r / 2) * (a / 2) ^ (-(r / 2))) := by
      have hc2 : c ^ 2 = 2 * u0 ^ 2 := by
        rw [hc, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have hptB : ∀ t ∈ Ioi c,
          ENNReal.ofReal (Real.exp (-(a * (t ^ 2 - u0 ^ 2))) * (r * t ^ (r - 1)))
            ≤ ENNReal.ofReal (r * t ^ (r - 1) * Real.exp (-(a / 2) * t ^ 2)) := by
        intro t ht
        have htc : c < t := ht
        have ht0 : 0 < t := lt_trans hcpos htc
        have hsq : t ^ 2 - u0 ^ 2 ≥ t ^ 2 / 2 := by
          have : c ^ 2 < t ^ 2 := by nlinarith [hcpos]
          nlinarith
        have hexp : -(a * (t ^ 2 - u0 ^ 2)) ≤ -(a / 2 * t ^ 2) := by nlinarith
        have he := Real.exp_le_exp.mpr hexp
        have hnn : 0 ≤ r * t ^ (r - 1) :=
          mul_nonneg (by linarith) (Real.rpow_nonneg ht0.le _)
        apply ENNReal.ofReal_le_ofReal
        calc Real.exp (-(a * (t ^ 2 - u0 ^ 2))) * (r * t ^ (r - 1))
            ≤ Real.exp (-(a / 2 * t ^ 2)) * (r * t ^ (r - 1)) :=
              mul_le_mul_of_nonneg_right he hnn
          _ = r * t ^ (r - 1) * Real.exp (-(a / 2) * t ^ 2) := by ring
      refine (setLIntegral_mono' measurableSet_Ioi hptB).trans ?_
      have hsub3 : Ioi c ⊆ Ioi (0 : ℝ) := fun t ht => lt_trans hcpos ht
      refine (lintegral_mono_set hsub3).trans ?_
      have hInt : IntegrableOn (fun t : ℝ => r * t ^ (r - 1) * Real.exp (-(a / 2) * t ^ 2)) (Ioi 0) := by
        have hbase : IntegrableOn (fun t : ℝ => t ^ (r - 1) * Real.exp (-(a / 2) * t ^ (2:ℝ))) (Ioi 0) :=
          integrableOn_rpow_mul_exp_neg_mul_rpow (p := 2) (s := r - 1) (b := a / 2)
            (by linarith : (-1 : ℝ) < r - 1) two_pos (by positivity)
        have h2 : IntegrableOn (fun t : ℝ => r * (t ^ (r - 1) * Real.exp (-(a / 2) * t ^ 2))) (Ioi 0) := by
          have := Integrable.const_mul hbase r
          simpa [IntegrableOn] using this
        refine h2.congr_fun ?_ measurableSet_Ioi
        intro t ht
        ring
      have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
          fun t : ℝ => r * t ^ (r - 1) * Real.exp (-(a / 2) * t ^ 2) := by
        refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
        have htpos : 0 < t := ht
        exact mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg htpos.le _))
          (Real.exp_pos _).le
      rw [← ofReal_integral_eq_lintegral_ofReal hInt hnn]
      congr 1
      rw [trkX2_integral_r_pow_exp hr (by positivity)]
      exact le_of_eq (by ring)
    -- combine the two pieces
    calc ∫⁻ t in Ioi u0, F t
        ≤ ENNReal.ofReal M * ∫⁻ t in Ioi u0,
            ENNReal.ofReal (Real.exp (-(a * (t ^ 2 - u0 ^ 2))) * (r * t ^ (r - 1))) := hmid
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal (r * 2 ^ r * u0 ^ r
            + r * (1 / 2) * Real.Gamma (r / 2) * (a / 2) ^ (-(r / 2))) := by
          apply mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc ∫⁻ t in Ioi u0,
                ENNReal.ofReal (Real.exp (-(a * (t ^ 2 - u0 ^ 2))) * (r * t ^ (r - 1)))
              ≤ _ := hsplit2
            _ ≤ ENNReal.ofReal (r * 2 ^ r * u0 ^ r)
                  + ENNReal.ofReal (r * (1 / 2) * Real.Gamma (r / 2) * (a / 2) ^ (-(r / 2))) :=
                add_le_add hA hB
            _ = ENNReal.ofReal (r * 2 ^ r * u0 ^ r
                  + r * (1 / 2) * Real.Gamma (r / 2) * (a / 2) ^ (-(r / 2))) := by
                rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      _ = ENNReal.ofReal (M * (r * 2 ^ r * u0 ^ r
            + r * (1 / 2) * Real.Gamma (r / 2) * (a / 2) ^ (-(r / 2)))) := by
          rw [ENNReal.ofReal_mul hM]
  -- final assembly
  calc ∫⁻ t in Ioi (0 : ℝ), F t
      ≤ (∫⁻ t in Ioc (0 : ℝ) u0, F t) + (∫⁻ t in Ioi u0, F t) := hsplit
    _ ≤ ENNReal.ofReal (r * u0 ^ r)
          + ENNReal.ofReal (M * (r * 2 ^ r * u0 ^ r
            + r * (1 / 2) * Real.Gamma (r / 2) * (a / 2) ^ (-(r / 2)))) :=
        add_le_add hfirst hsecond
    _ ≤ ENNReal.ofReal ((r + 1) * u0 ^ r
          + M * (r * 2 ^ r * u0 ^ r
            + r * (1 / 2) * Real.Gamma (r / 2) * (a / 2) ^ (-(r / 2)))) := by
        rw [← ENNReal.ofReal_add (by positivity)
          (mul_nonneg hM (by positivity))]
        apply ENNReal.ofReal_le_ofReal
        have hu0r : 0 ≤ u0 ^ r := Real.rpow_nonneg hu0pos.le _
        have h1 : r * u0 ^ r ≤ (r + 1) * u0 ^ r := by nlinarith
        have h2 : 0 ≤ M * (r * 2 ^ r * u0 ^ r
            + r * (1 / 2) * Real.Gamma (r / 2) * (a / 2) ^ (-(r / 2))) :=
          mul_nonneg hM (by positivity)
        linarith

end VPFPChaos.Tracking.X2
