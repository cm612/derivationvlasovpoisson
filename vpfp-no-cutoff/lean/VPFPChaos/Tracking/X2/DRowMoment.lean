module

public import VPFPChaos.Tracking.X2.DRowTail
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# X2: moments of the maximal row from its exponential tail

This file turns the exponential tail bound for the maximal row into an `L^r` bound.
The constants in the Gaussian-tail lemma `trkX2_moment_le_of_tail` are not strong enough
for the linear tail produced by the row bound, so we integrate the linear tail directly
with the layer-cake formula.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open CoulombCutoff MeasureTheory ProbabilityTheory Set Classical
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- `(a+b)^p ≤ 2^p (a^p + b^p)` for `a,b ≥ 0` and `p ≥ 0`. -/
lemma trkX2_add_rpow_le {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    (a + b) ^ p ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := by
  rcases le_total a b with hab | hab
  · have h1 : a + b ≤ 2 * b := by linarith
    have h2 : (a + b) ^ p ≤ (2 * b) ^ p :=
      Real.rpow_le_rpow (by linarith) h1 hp
    have h3 : (2 * b) ^ p = (2 : ℝ) ^ p * b ^ p := Real.mul_rpow (by norm_num) hb
    have h4 : b ^ p ≤ a ^ p + b ^ p := by linarith [Real.rpow_nonneg ha p]
    calc (a + b) ^ p ≤ (2 * b) ^ p := h2
      _ = (2 : ℝ) ^ p * b ^ p := h3
      _ ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := by
          exact mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg (by norm_num) p)
  · have h1 : a + b ≤ 2 * a := by linarith
    have h2 : (a + b) ^ p ≤ (2 * a) ^ p :=
      Real.rpow_le_rpow (by linarith) h1 hp
    have h3 : (2 * a) ^ p = (2 : ℝ) ^ p * a ^ p := Real.mul_rpow (by norm_num) ha
    have h4 : a ^ p ≤ a ^ p + b ^ p := by linarith [Real.rpow_nonneg hb p]
    calc (a + b) ^ p ≤ (2 * a) ^ p := h2
      _ = (2 : ℝ) ^ p * a ^ p := h3
      _ ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := by
          exact mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg (by norm_num) p)

/-- The linear exponential moment integral `∫_0^∞ r t^{r-1} e^{-λt} dt = r λ^{-r} Γ(r)`. -/
lemma trkX2_integral_r_pow_exp_lin {r lam : ℝ} (hr : 1 ≤ r) (hlam : 0 < lam) :
    ∫ t : ℝ in Ioi (0 : ℝ), r * t ^ (r - 1) * Real.exp (-(lam * t))
      = r * ((1 / lam) ^ r * Real.Gamma r) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := r) (r := lam) (by linarith) hlam
  calc ∫ t : ℝ in Ioi (0 : ℝ), r * t ^ (r - 1) * Real.exp (-(lam * t))
      = r * ∫ t : ℝ in Ioi (0 : ℝ), t ^ (r - 1) * Real.exp (-(lam * t)) := by
        rw [← integral_const_mul]
        congr 1
        funext t
        ring
    _ = r * ((1 / lam) ^ r * Real.Gamma r) := by rw [h]

/-- A linear factor times an exponential is integrable on the positive axis. -/
lemma trkX2_integrableOn_lin_exp {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun v : ℝ => Real.exp (-(lam * v))) (Ioi (0 : ℝ)) volume := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 0) (b := lam)
    (by norm_num) one_pos hlam
  refine IntegrableOn.congr_fun h (fun v hv => ?_) measurableSet_Ioi
  have hv0 : 0 < v := hv
  simp [Real.rpow_one, Real.rpow_zero]

/-- A real power times an exponential is integrable on the positive axis. -/
lemma trkX2_integrableOn_rpow_exp {r lam : ℝ} (hr : 1 ≤ r) (hlam : 0 < lam) :
    IntegrableOn (fun v : ℝ => v ^ (r - 1) * Real.exp (-(lam * v))) (Ioi (0 : ℝ)) volume := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := r - 1) (b := lam)
    (by linarith) one_pos hlam
  refine IntegrableOn.congr_fun h (fun v hv => ?_) measurableSet_Ioi
  simp [Real.rpow_one]

/-- Shifted lintegral bound for the exponential tail integral. -/
lemma trkX2_lintegral_shift_exp_le {r lam u1 : ℝ} (hr : 1 ≤ r) (hlam : 0 < lam)
    (hu1 : 0 ≤ u1) :
    ∫⁻ t : ℝ in Ioi u1,
        ENNReal.ofReal (r * t ^ (r - 1) * Real.exp (-(lam * (t - u1))))
      ≤ ENNReal.ofReal ((2 : ℝ) ^ (r - 1) * (r * ((1 / lam) ^ r * Real.Gamma r)
          + r * u1 ^ (r - 1) * (1 / lam))) := by
  classical
  set F : ℝ → ℝ≥0∞ := fun t =>
    ENNReal.ofReal (r * t ^ (r - 1) * Real.exp (-(lam * (t - u1)))) with hF
  -- translate `Ioi u1` to `Ioi 0`
  have htrans : ∫⁻ t : ℝ in Ioi u1, F t ∂volume
      = ∫⁻ v : ℝ in Ioi (0 : ℝ),
          ENNReal.ofReal (r * (v + u1) ^ (r - 1) * Real.exp (-(lam * v))) := by
    have step1 : ∫⁻ t : ℝ in Ioi u1, F t ∂volume
        = ∫⁻ t : ℝ, (Ioi u1).indicator F t ∂volume := by
      rw [lintegral_indicator measurableSet_Ioi]
    have step2 : ∫⁻ t : ℝ, (Ioi u1).indicator F t ∂volume
        = ∫⁻ v : ℝ, (Ioi u1).indicator F (v + u1) ∂volume := by
      rw [← lintegral_add_right_eq_self (fun t : ℝ => (Ioi u1).indicator F t) u1]
    have step3 : ∫⁻ v : ℝ, (Ioi u1).indicator F (v + u1) ∂volume
        = ∫⁻ v : ℝ, (Ioi (0 : ℝ)).indicator
            (fun v : ℝ => F (v + u1)) v ∂volume := by
      apply lintegral_congr
      intro v
      by_cases hv : (0 : ℝ) < v
      · have hv' : v + u1 ∈ Ioi u1 := by simp [Set.mem_Ioi]; linarith
        rw [Set.indicator_of_mem hv', Set.indicator_of_mem hv]
      · have hv' : v + u1 ∉ Ioi u1 := by
          simp [Set.mem_Ioi]
          linarith
        have hv0 : v ∉ Ioi (0 : ℝ) := by simpa [Set.mem_Ioi] using not_lt.mp hv
        rw [Set.indicator_of_notMem hv', Set.indicator_of_notMem hv0]
    have step4 : ∫⁻ v : ℝ, (Ioi (0 : ℝ)).indicator (fun v : ℝ => F (v + u1)) v ∂volume
        = ∫⁻ v : ℝ in Ioi (0 : ℝ), F (v + u1) ∂volume := by
      rw [lintegral_indicator measurableSet_Ioi]
    rw [step1, step2, step3, step4]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro v hv
    have hv0 : 0 < v := hv
    simp only [F, add_sub_cancel_right]
  rw [htrans]
  -- pointwise majorant
  have hpt : ∀ v ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (r * (v + u1) ^ (r - 1) * Real.exp (-(lam * v)))
        ≤ ENNReal.ofReal ((2 : ℝ) ^ (r - 1) *
            (r * v ^ (r - 1) + r * u1 ^ (r - 1)) * Real.exp (-(lam * v))) := by
    intro v hv
    have hv0 : 0 < v := hv
    have hvnn : 0 ≤ v := hv0.le
    have hpow := trkX2_add_rpow_le hvnn hu1 (by linarith : 0 ≤ r - 1)
    have hexpnn : 0 ≤ Real.exp (-(lam * v)) := (Real.exp_pos _).le
    have hrnn : 0 ≤ r := by linarith
    have hle : r * (v + u1) ^ (r - 1) * Real.exp (-(lam * v))
        ≤ (2 : ℝ) ^ (r - 1) * (r * v ^ (r - 1) + r * u1 ^ (r - 1)) *
            Real.exp (-(lam * v)) := by
      have hmul : r * (v + u1) ^ (r - 1) ≤
          r * ((2 : ℝ) ^ (r - 1) * (v ^ (r - 1) + u1 ^ (r - 1))) :=
        mul_le_mul_of_nonneg_left hpow hrnn
      have hrew : r * ((2 : ℝ) ^ (r - 1) * (v ^ (r - 1) + u1 ^ (r - 1)))
          = (2 : ℝ) ^ (r - 1) * (r * v ^ (r - 1) + r * u1 ^ (r - 1)) := by ring
      have := mul_le_mul_of_nonneg_right hmul hexpnn
      rwa [hrew] at this
    exact ENNReal.ofReal_le_ofReal hle
  -- majorant is integrable and its integral is explicit
  have hExp := trkX2_integrableOn_lin_exp (lam := lam) hlam
  have hPow := trkX2_integrableOn_rpow_exp (r := r) (lam := lam) hr hlam
  have hmajInt : IntegrableOn
      (fun v : ℝ => (2 : ℝ) ^ (r - 1) * (r * v ^ (r - 1) + r * u1 ^ (r - 1)) *
        Real.exp (-(lam * v))) (Ioi (0 : ℝ)) volume := by
    have h1 : IntegrableOn (fun v : ℝ => r * (v ^ (r - 1) * Real.exp (-(lam * v))))
        (Ioi (0 : ℝ)) volume := hPow.const_mul r
    have h2 : IntegrableOn (fun v : ℝ => (r * u1 ^ (r - 1)) * Real.exp (-(lam * v)))
        (Ioi (0 : ℝ)) volume := hExp.const_mul (r * u1 ^ (r - 1))
    have hsum : IntegrableOn
        (fun v : ℝ => r * (v ^ (r - 1) * Real.exp (-(lam * v)))
          + (r * u1 ^ (r - 1)) * Real.exp (-(lam * v))) (Ioi (0 : ℝ)) volume :=
      h1.add h2
    have hconst : IntegrableOn
        (fun v : ℝ => (2 : ℝ) ^ (r - 1) *
          (r * (v ^ (r - 1) * Real.exp (-(lam * v)))
            + (r * u1 ^ (r - 1)) * Real.exp (-(lam * v)))) (Ioi (0 : ℝ)) volume :=
      hsum.const_mul ((2 : ℝ) ^ (r - 1))
    refine IntegrableOn.congr_fun hconst (fun v hv => ?_) measurableSet_Ioi
    ring
  have hmajnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun v : ℝ => (2 : ℝ) ^ (r - 1) * (r * v ^ (r - 1) + r * u1 ^ (r - 1)) *
        Real.exp (-(lam * v)) := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun v hv => ?_)
    have hv0 : 0 < v := hv
    have h1 : 0 ≤ r * v ^ (r - 1) := mul_nonneg (by linarith) (Real.rpow_nonneg hv0.le _)
    have h2 : 0 ≤ r * u1 ^ (r - 1) := mul_nonneg (by linarith) (Real.rpow_nonneg hu1 _)
    have h3 : 0 ≤ (2 : ℝ) ^ (r - 1) := Real.rpow_nonneg (by norm_num) _
    positivity
  have hint : ∫⁻ v : ℝ in Ioi (0 : ℝ),
        ENNReal.ofReal ((2 : ℝ) ^ (r - 1) * (r * v ^ (r - 1) + r * u1 ^ (r - 1)) *
          Real.exp (-(lam * v))) ∂volume
      = ENNReal.ofReal ((2 : ℝ) ^ (r - 1) * (r * ((1 / lam) ^ r * Real.Gamma r)
          + r * u1 ^ (r - 1) * (1 / lam))) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hmajInt hmajnn]
    congr 1
    have hExpInt : ∫ v : ℝ in Ioi (0 : ℝ), Real.exp (-(lam * v)) = 1 / lam := by
      have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) (r := lam) one_pos hlam
      simpa [Real.Gamma_one] using h
    have hPowInt : ∫ v : ℝ in Ioi (0 : ℝ), v ^ (r - 1) * Real.exp (-(lam * v))
        = (1 / lam) ^ r * Real.Gamma r := by
      exact Real.integral_rpow_mul_exp_neg_mul_Ioi (a := r) (r := lam) (by linarith) hlam
    have hInt1 : IntegrableOn (fun v : ℝ => r * (v ^ (r - 1) * Real.exp (-(lam * v))))
        (Ioi (0 : ℝ)) volume := hPow.const_mul r
    have hInt2 : IntegrableOn (fun v : ℝ => (r * u1 ^ (r - 1)) * Real.exp (-(lam * v)))
        (Ioi (0 : ℝ)) volume := hExp.const_mul (r * u1 ^ (r - 1))
    have hfun : (fun v : ℝ => (2 : ℝ) ^ (r - 1) *
          (r * v ^ (r - 1) + r * u1 ^ (r - 1)) * Real.exp (-(lam * v)))
        = fun v : ℝ => (2 : ℝ) ^ (r - 1) *
          (r * (v ^ (r - 1) * Real.exp (-(lam * v)))
            + (r * u1 ^ (r - 1)) * Real.exp (-(lam * v))) := by
      funext v; ring
    rw [show ((fun v : ℝ => (2 : ℝ) ^ (r - 1) *
          (r * v ^ (r - 1) + r * u1 ^ (r - 1)) * Real.exp (-(lam * v))))
        = fun v : ℝ => (2 : ℝ) ^ (r - 1) *
          (r * (v ^ (r - 1) * Real.exp (-(lam * v)))
            + (r * u1 ^ (r - 1)) * Real.exp (-(lam * v))) from hfun]
    rw [integral_const_mul, integral_add hInt1 hInt2]
    rw [integral_const_mul, integral_const_mul]
    rw [hPowInt, hExpInt]
  calc ∫⁻ v : ℝ in Ioi (0 : ℝ),
        ENNReal.ofReal (r * (v + u1) ^ (r - 1) * Real.exp (-(lam * v)))
      ≤ ∫⁻ v : ℝ in Ioi (0 : ℝ),
          ENNReal.ofReal ((2 : ℝ) ^ (r - 1) * (r * v ^ (r - 1) + r * u1 ^ (r - 1)) *
            Real.exp (-(lam * v))) :=
        setLIntegral_mono' measurableSet_Ioi hpt
    _ = _ := hint

/-- **Moment bound from a linear exponential tail.** If `P(u ≤ X) ≤ M exp(-λ (u - s0))`
for `u ≥ s0`, then the `r`-th moment is bounded by a constant depending on
`r, s0, λ, M` and `Γ(r)`. -/
theorem trkX2_exp_tail_moment_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hXm : AEMeasurable X P) (hXnn : ∀ ω, 0 ≤ X ω)
    {r : ℝ} (hr : 1 ≤ r) {s0 lam M : ℝ} (hs0 : 0 ≤ s0) (hlam : 0 < lam) (hM : 1 ≤ M)
    (htail : ∀ u : ℝ, s0 ≤ u →
      P {ω | u ≤ X ω} ≤ ENNReal.ofReal (M * Real.exp (-(lam * (u - s0))))) :
    ∫⁻ ω, ENNReal.ofReal (X ω ^ r) ∂P
      ≤ ENNReal.ofReal ((s0 + Real.log M / lam) ^ r
          + (2 : ℝ) ^ (r - 1) * (r * ((1 / lam) ^ r * Real.Gamma r)
              + r * (s0 + Real.log M / lam) ^ (r - 1) * (1 / lam))) := by
  classical
  have hr0 : 0 ≤ r := by linarith
  -- layer cake
  have hLC := lintegral_comp_eq_lintegral_meas_le_mul P (f := X)
    (g := fun t : ℝ => r * t ^ (r - 1))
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
  set u1 : ℝ := s0 + Real.log M / lam with hu1def
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM
  have hu1 : 0 ≤ u1 := by
    rw [hu1def]
    have : 0 ≤ Real.log M / lam := div_nonneg hlogM hlam.le
    linarith
  set F : ℝ → ℝ≥0∞ := fun t => P {ω | t ≤ X ω} * ENNReal.ofReal (r * t ^ (r - 1))
    with hF
  -- split at `u1`
  have hsplit : ∫⁻ t in Ioi (0 : ℝ), F t
      ≤ (∫⁻ t in Ioc (0 : ℝ) u1, F t) + (∫⁻ t in Ioi u1, F t) := by
    have hsub : Ioi (0 : ℝ) ⊆ Ioc 0 u1 ∪ Ioi u1 := by
      intro t ht
      rcases le_or_gt t u1 with h | h
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr h
    refine (lintegral_mono_set hsub).trans ?_
    exact lintegral_union_le F (Ioc 0 u1) (Ioi u1)
  -- first piece
  have hfirst : ∫⁻ t in Ioc (0 : ℝ) u1, F t ≤ ENNReal.ofReal (u1 ^ r) := by
    have hpt : ∀ t ∈ Ioc (0 : ℝ) u1,
        F t ≤ ENNReal.ofReal (r * t ^ (r - 1)) := by
      intro t ht
      have hP1 : P {ω | t ≤ X ω} ≤ 1 := by
        calc P {ω | t ≤ X ω} ≤ P univ := measure_mono (subset_univ _)
          _ = 1 := measure_univ
      calc F t = P {ω | t ≤ X ω} * ENNReal.ofReal (r * t ^ (r - 1)) := rfl
        _ ≤ 1 * ENNReal.ofReal (r * t ^ (r - 1)) := mul_le_mul_left hP1 _
        _ = ENNReal.ofReal (r * t ^ (r - 1)) := one_mul _
    have hcont : Continuous fun t : ℝ => r * t ^ (r - 1) :=
      continuous_const.mul (Real.continuous_rpow_const (q := r - 1) (by linarith))
    have hint : IntegrableOn (fun t : ℝ => r * t ^ (r - 1)) (Ioc (0 : ℝ) u1) volume :=
      (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) u1)]
        fun t : ℝ => r * t ^ (r - 1) := by
      refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => ?_)
      exact mul_nonneg (by linarith) (Real.rpow_nonneg (le_of_lt ht.1) _)
    have heq : ∫⁻ t in Ioc (0 : ℝ) u1, ENNReal.ofReal (r * t ^ (r - 1))
        = ENNReal.ofReal (∫ t in Ioc (0 : ℝ) u1, r * t ^ (r - 1)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
    calc ∫⁻ t in Ioc (0 : ℝ) u1, F t
        ≤ ∫⁻ t in Ioc (0 : ℝ) u1, ENNReal.ofReal (r * t ^ (r - 1)) :=
          setLIntegral_mono' measurableSet_Ioc hpt
      _ = ENNReal.ofReal (∫ t in Ioc (0 : ℝ) u1, r * t ^ (r - 1)) := heq
      _ = ENNReal.ofReal (u1 ^ r) := by
          congr 1
          rw [← intervalIntegral.integral_of_le hu1]
          exact trkX2_integral_r_mul_pow hr hu1
  -- second piece
  have hsecond : ∫⁻ t in Ioi u1, F t
      ≤ ENNReal.ofReal ((2 : ℝ) ^ (r - 1) * (r * ((1 / lam) ^ r * Real.Gamma r)
          + r * u1 ^ (r - 1) * (1 / lam))) := by
    have hu1eq : lam * u1 = lam * s0 + Real.log M := by
      rw [hu1def]
      field_simp [hlam.ne']
    have hpt : ∀ t ∈ Ioi u1,
        F t ≤ ENNReal.ofReal (r * t ^ (r - 1) * Real.exp (-(lam * (t - u1)))) := by
      intro t ht
      have ht1 : u1 < t := ht
      have hts0 : s0 ≤ t := by
        have hlog : 0 ≤ Real.log M / lam := div_nonneg hlogM hlam.le
        have : s0 ≤ u1 := by rw [hu1def]; linarith
        linarith
      have htail_t := htail t hts0
      have hexp_eq : M * Real.exp (-(lam * (t - s0)))
          = Real.exp (-(lam * (t - u1))) := by
        rw [← Real.exp_log (by linarith : (0 : ℝ) < M), ← Real.exp_add]
        congr 1
        nlinarith [hu1eq]
      have hstep : F t ≤ ENNReal.ofReal (Real.exp (-(lam * (t - u1)))) *
          ENNReal.ofReal (r * t ^ (r - 1)) := by
        calc F t = P {ω | t ≤ X ω} * ENNReal.ofReal (r * t ^ (r - 1)) := rfl
          _ ≤ ENNReal.ofReal (M * Real.exp (-(lam * (t - s0)))) *
                ENNReal.ofReal (r * t ^ (r - 1)) :=
            mul_le_mul_left htail_t _
          _ = ENNReal.ofReal (Real.exp (-(lam * (t - u1)))) *
                ENNReal.ofReal (r * t ^ (r - 1)) := by rw [hexp_eq]
      refine hstep.trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      ring
    calc ∫⁻ t in Ioi u1, F t
        ≤ ∫⁻ t in Ioi u1,
            ENNReal.ofReal (r * t ^ (r - 1) * Real.exp (-(lam * (t - u1)))) :=
          setLIntegral_mono' measurableSet_Ioi hpt
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (r - 1) * (r * ((1 / lam) ^ r * Real.Gamma r)
            + r * u1 ^ (r - 1) * (1 / lam))) :=
          trkX2_lintegral_shift_exp_le hr hlam hu1
  -- combine
  have hsum : ∫⁻ t in Ioi (0 : ℝ), F t
      ≤ ENNReal.ofReal (u1 ^ r)
        + ENNReal.ofReal ((2 : ℝ) ^ (r - 1) * (r * ((1 / lam) ^ r * Real.Gamma r)
            + r * u1 ^ (r - 1) * (1 / lam))) :=
    hsplit.trans (add_le_add hfirst hsecond)
  refine hsum.trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (Real.rpow_nonneg hu1 _) (by positivity)]

/-- `L = log(e+N) ≥ 1`. -/
lemma trkX2_L_ge_one (N : ℕ) : 1 ≤ trkX2_L N := by
  unfold trkX2_L
  have h1 : Real.exp 1 ≤ Real.exp 1 + (N : ℝ) := by
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  have h2 : Real.log (Real.exp 1) ≤ Real.log (Real.exp 1 + (N : ℝ)) :=
    Real.log_le_log (Real.exp_pos 1) h1
  rwa [Real.log_exp] at h2

/-- `log N ≤ L` for `N ≥ 1`. -/
lemma trkX2_log_le_L {N : ℕ} (hN : 1 ≤ N) : Real.log N ≤ trkX2_L N := by
  unfold trkX2_L
  apply Real.log_le_log (by exact_mod_cast hN)
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  linarith [Real.exp_pos 1]

end VPFPChaos.Tracking.X2

