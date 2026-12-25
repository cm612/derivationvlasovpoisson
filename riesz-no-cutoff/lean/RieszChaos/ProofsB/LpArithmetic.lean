module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.Convex.Integral

@[expose] public section

open MeasureTheory

namespace RieszChaos.M15

variable {α : Type*} [MeasurableSpace α]

/-- Generic real `L^p` norm `(∫ |g|^p dμ)^{1/p}` (matching `configLpNorm`). -/
noncomputable def lpNorm (μ : Measure α) (p : ℝ) (g : α → ℝ) : ℝ :=
  (∫ x, |g x| ^ p ∂μ) ^ (1 / p)

lemma lpNorm_nonneg (μ : Measure α) (p : ℝ) (g : α → ℝ) :
    0 ≤ lpNorm μ p g :=
  Real.rpow_nonneg (integral_nonneg (fun x => Real.rpow_nonneg (abs_nonneg (g x)) p)) _

lemma lpNorm_congr {μ : Measure α} {p : ℝ} {g h : α → ℝ} (hgh : ∀ x, g x = h x) :
    lpNorm μ p g = lpNorm μ p h := by
  unfold lpNorm
  simp only [hgh]

lemma lpNorm_zero (μ : Measure α) {p : ℝ} (hp : 0 < p) :
    lpNorm μ p (fun _ : α => (0 : ℝ)) = 0 := by
  unfold lpNorm
  have h : (fun x : α => |(0 : ℝ)| ^ p) = fun _ => (0 : ℝ) := by
    funext x
    simp [Real.zero_rpow hp.ne']
  rw [h, integral_zero]
  exact Real.zero_rpow (by positivity : (1 / p : ℝ) ≠ 0)

/-- Exact scalar pull-out for `lpNorm` of a constant multiple. -/
lemma lpNorm_const_mul (μ : Measure α) {p : ℝ} (hp : 0 < p) (c : ℝ) (g : α → ℝ) :
    lpNorm μ p (fun x => c * g x) = |c| * lpNorm μ p g := by
  unfold lpNorm
  have hpt : ∀ x : α, |c * g x| ^ p = |c| ^ p * |g x| ^ p := by
    intro x
    rw [abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg (g x))]
  simp_rw [hpt]
  rw [integral_const_mul]
  have hI : 0 ≤ ∫ x, |g x| ^ p ∂μ :=
    integral_nonneg (fun x => Real.rpow_nonneg (abs_nonneg (g x)) p)
  have hc : 0 ≤ |c| ^ p := Real.rpow_nonneg (abs_nonneg c) _
  rw [Real.mul_rpow hc hI]
  have hc' : (|c| ^ p) ^ (1 / p) = |c| := by
    rw [← Real.rpow_mul (abs_nonneg c)]
    have hpne : p ≠ 0 := hp.ne'
    rw [show p * (1 / p) = 1 by field_simp, Real.rpow_one]
  rw [hc']

/-- `lpNorm` raised to the power `p` recovers the integral of `|g|^p`. -/
lemma lpNorm_rpow (μ : Measure α) {p : ℝ} (hp : 0 < p) (g : α → ℝ) :
    (lpNorm μ p g) ^ p = ∫ x, |g x| ^ p ∂μ := by
  unfold lpNorm
  have hI : 0 ≤ ∫ x, |g x| ^ p ∂μ :=
    integral_nonneg (fun x => Real.rpow_nonneg (abs_nonneg (g x)) p)
  rw [← Real.rpow_mul hI]
  have hpne : p ≠ 0 := hp.ne'
  rw [show (1 / p) * p = 1 by field_simp, Real.rpow_one]

/-- Two constant factors pulled out of `lpNorm`. -/
lemma lpNorm_const_mul_const_mul (μ : Measure α) {p : ℝ} (hp : 0 < p)
    (c d : ℝ) (g : α → ℝ) :
    lpNorm μ p (fun x => c * (d * g x)) = |c| * |d| * lpNorm μ p g := by
  rw [lpNorm_const_mul μ hp c (fun x => d * g x), lpNorm_const_mul μ hp d g]
  ring

/-- Monotonicity of `lpNorm` under pointwise domination. -/
lemma lpNorm_mono {μ : Measure α} {p : ℝ} (hp : 0 < p) {g h : α → ℝ}
    (hgh : ∀ x, |g x| ≤ h x) (hh0 : ∀ x, 0 ≤ h x)
    (hg : Integrable (fun x => |g x| ^ p) μ)
    (hh : Integrable (fun x => h x ^ p) μ) :
    lpNorm μ p g ≤ lpNorm μ p h := by
  unfold lpNorm
  have hle : (∫ x, |g x| ^ p ∂μ) ≤ ∫ x, |h x| ^ p ∂μ := by
    have hh' : (fun x : α => |h x| ^ p) = fun x => h x ^ p := by
      funext x
      rw [abs_of_nonneg (hh0 x)]
    rw [hh']
    refine integral_mono hg hh ?_
    intro x
    exact Real.rpow_le_rpow (abs_nonneg (g x)) (hgh x) hp.le
  exact Real.rpow_le_rpow
    (integral_nonneg (fun x => Real.rpow_nonneg (abs_nonneg (g x)) p)) hle
    (by positivity : (0 : ℝ) ≤ 1 / p)

lemma lpNorm_congr_ae {μ : Measure α} {p : ℝ} {g h : α → ℝ} (hgh : g =ᵐ[μ] h) :
    lpNorm μ p g = lpNorm μ p h := by
  unfold lpNorm
  congr 1
  exact integral_congr_ae (hgh.mono fun x hx => by simp [hx])

/-- Pointwise quasi-triangle inequality for `p ≥ 1`:
`|a+b|^p ≤ 2^{p-1} (|a|^p + |b|^p)`. -/
lemma abs_add_rpow_le_two {p : ℝ} (hp : (1 : ℝ) ≤ p) (a b : ℝ) :
    |a + b| ^ p ≤ (2 : ℝ) ^ (p - 1) * (|a| ^ p + |b| ^ p) := by
  have hp0 : 0 ≤ p := le_trans (by norm_num) hp
  have htri : |a + b| ≤ |a| + |b| := abs_add_le a b
  have hmono : |a + b| ^ p ≤ (|a| + |b|) ^ p :=
    Real.rpow_le_rpow (abs_nonneg _) htri hp0
  have hA : 0 ≤ |a| := abs_nonneg a
  have hB : 0 ≤ |b| := abs_nonneg b
  have hconv := convexOn_rpow hp
  have hmap := hconv.2 (show |a| ∈ Set.Ici (0 : ℝ) from hA)
    (show |b| ∈ Set.Ici (0 : ℝ) from hB)
    (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2) (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)
    (by norm_num : (1 : ℝ) / 2 + (1 : ℝ) / 2 = 1)
  have hmap' : ((|a| + |b|) / 2) ^ p ≤ (|a| ^ p + |b| ^ p) / 2 := by
    have h := hmap
    simp only [smul_eq_mul] at h
    convert h using 2 <;> ring
  have htwo : (|a| + |b|) ^ p ≤ (2 : ℝ) ^ (p - 1) * (|a| ^ p + |b| ^ p) := by
    have hsum : (|a| + |b|) = 2 * ((|a| + |b|) / 2) := by ring
    have hhalf : 0 ≤ (|a| + |b|) / 2 := by positivity
    calc
      (|a| + |b|) ^ p = (2 * ((|a| + |b|) / 2)) ^ p := by
        conv_lhs => rw [hsum]
      _ = (2 : ℝ) ^ p * ((|a| + |b|) / 2) ^ p := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hhalf]
      _ ≤ (2 : ℝ) ^ p * ((|a| ^ p + |b| ^ p) / 2) :=
        mul_le_mul_of_nonneg_left hmap' (Real.rpow_nonneg (by norm_num) _)
      _ = ((2 : ℝ) ^ p / 2) * (|a| ^ p + |b| ^ p) := by ring
      _ = (2 : ℝ) ^ (p - 1) * (|a| ^ p + |b| ^ p) := by
        have hsub : (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ p / 2 := by
          rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
        rw [hsub]
  exact le_trans hmono htwo

/-- Quasi-triangle inequality for `lpNorm` with the explicit constant
`2^{1-1/p}` for `p ≥ 1`, including integrability of the sum. -/
lemma lpNorm_add_le {μ : Measure α} {p : ℝ} (hp : (1 : ℝ) ≤ p) {g h : α → ℝ}
    (hg_meas : AEStronglyMeasurable g μ) (hh_meas : AEStronglyMeasurable h μ)
    (hg : Integrable (fun x => |g x| ^ p) μ)
    (hh : Integrable (fun x => |h x| ^ p) μ) :
    Integrable (fun x => |g x + h x| ^ p) μ ∧
    lpNorm μ p (fun x => g x + h x) ≤
      (2 : ℝ) ^ (1 - 1 / p) * (lpNorm μ p g + lpNorm μ p h) := by
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp
  have hpt : ∀ x : α, |g x + h x| ^ p ≤
      (2 : ℝ) ^ (p - 1) * (|g x| ^ p + |h x| ^ p) := fun x =>
    abs_add_rpow_le_two hp (g x) (h x)
  have hmajor : Integrable (fun x => (2 : ℝ) ^ (p - 1) * (|g x| ^ p + |h x| ^ p)) μ :=
    (hg.add hh).const_mul _
  have hsum_meas : AEStronglyMeasurable (fun x => |g x + h x| ^ p) μ := by
    have hsum : AEStronglyMeasurable (fun x => g x + h x) μ := hg_meas.add hh_meas
    have hsum_ae : AEMeasurable (fun x => g x + h x) μ := hsum.aemeasurable
    have hnorm_ae : AEMeasurable (fun x => ‖g x + h x‖) μ := hsum_ae.norm
    have hpow_ae : AEMeasurable (fun x => ‖g x + h x‖ ^ p) μ := hnorm_ae.pow_const p
    have hEq : (fun x => ‖g x + h x‖ ^ p) = fun x => |g x + h x| ^ p := by
      funext x
      rw [Real.norm_eq_abs]
    rw [← hEq]
    exact hpow_ae.aestronglyMeasurable
  have hInt : Integrable (fun x => |g x + h x| ^ p) μ :=
    hmajor.mono' hsum_meas (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
      exact hpt x)
  refine ⟨hInt, ?_⟩
  have hle : (∫ x, |g x + h x| ^ p ∂μ) ≤
      ∫ x, (2 : ℝ) ^ (p - 1) * (|g x| ^ p + |h x| ^ p) ∂μ :=
    integral_mono hInt hmajor hpt
  have hR : (∫ x, (2 : ℝ) ^ (p - 1) * (|g x| ^ p + |h x| ^ p) ∂μ) =
      (2 : ℝ) ^ (p - 1) * ((∫ x, |g x| ^ p ∂μ) + ∫ x, |h x| ^ p ∂μ) := by
    rw [integral_const_mul, integral_add hg hh]
  rw [hR] at hle
  have hIg : 0 ≤ ∫ x, |g x| ^ p ∂μ :=
    integral_nonneg (fun x => Real.rpow_nonneg (abs_nonneg (g x)) p)
  have hIh : 0 ≤ ∫ x, |h x| ^ p ∂μ :=
    integral_nonneg (fun x => Real.rpow_nonneg (abs_nonneg (h x)) p)
  unfold lpNorm
  have hpowle : (∫ x, |g x + h x| ^ p ∂μ) ^ (1 / p) ≤
      ((2 : ℝ) ^ (p - 1) * ((∫ x, |g x| ^ p ∂μ) + ∫ x, |h x| ^ p ∂μ)) ^ (1 / p) :=
    Real.rpow_le_rpow (integral_nonneg (fun x => Real.rpow_nonneg (abs_nonneg _) p)) hle
      (by positivity)
  refine le_trans hpowle ?_
  have hc0 : 0 ≤ (2 : ℝ) ^ (p - 1) := Real.rpow_nonneg (by norm_num) _
  have hI0 : 0 ≤ (∫ x, |g x| ^ p ∂μ) + ∫ x, |h x| ^ p ∂μ := by linarith
  rw [Real.mul_rpow hc0 hI0]
  have hsub : ((∫ x, |g x| ^ p ∂μ) + ∫ x, |h x| ^ p ∂μ) ^ (1 / p) ≤
      (∫ x, |g x| ^ p ∂μ) ^ (1 / p) + (∫ x, |h x| ^ p ∂μ) ^ (1 / p) := by
    exact Real.rpow_add_le_add_rpow hIg hIh (by positivity) (by
      rw [div_le_one hp0]; linarith)
  have hcconst : ((2 : ℝ) ^ (p - 1)) ^ (1 / p) = (2 : ℝ) ^ (1 - 1 / p) := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    field_simp
  rw [hcconst]
  have hc0' : 0 ≤ (2 : ℝ) ^ (1 - 1 / p) := Real.rpow_nonneg (by norm_num) _
  calc
    (2 : ℝ) ^ (1 - 1 / p) * ((∫ x, |g x| ^ p ∂μ) + ∫ x, |h x| ^ p ∂μ) ^ (1 / p)
        ≤ (2 : ℝ) ^ (1 - 1 / p) *
            ((∫ x, |g x| ^ p ∂μ) ^ (1 / p) + (∫ x, |h x| ^ p ∂μ) ^ (1 / p)) :=
          mul_le_mul_of_nonneg_left hsub hc0'
    _ = (2 : ℝ) ^ (1 - 1 / p) * (lpNorm μ p g + lpNorm μ p h) := by rfl

/-- Monotonicity of `lpNorm` in the exponent on a probability space:
`0 < p ≤ q` implies `lpNorm μ p g ≤ lpNorm μ q g` when both powers are
integrable.  This is Jensen's inequality for `t ↦ t^(q/p)`. -/
lemma lpNorm_le_lpNorm_of_le {μ : Measure α} [IsProbabilityMeasure μ]
    {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q) {g : α → ℝ}
    (hgp : Integrable (fun x => |g x| ^ p) μ)
    (hgq : Integrable (fun x => |g x| ^ q) μ) :
    lpNorm μ p g ≤ lpNorm μ q g := by
  rcases eq_or_lt_of_le hpq with hEq | hlt
  · subst q
    rfl
  have hq0 : 0 < q := lt_trans hp0 hlt
  have hr1 : (1 : ℝ) ≤ q / p := by
    rw [le_div_iff₀ hp0]
    linarith
  have hconv := convexOn_rpow hr1
  have hcont : ContinuousOn (fun t : ℝ => t ^ (q / p)) (Set.Ici (0 : ℝ)) :=
    (Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ q / p)).continuousOn
  have hcongr : (fun x : α => (|g x| ^ p) ^ (q / p)) = fun x => |g x| ^ q := by
    funext x
    rw [← Real.rpow_mul (abs_nonneg (g x)) p (q / p)]
    congr 1
    field_simp [hp0.ne']
  have hgi : Integrable (fun x : α => (fun t : ℝ => t ^ (q / p)) (|g x| ^ p)) μ := by
    rw [hcongr]
    exact hgq
  have hJ := hconv.map_integral_le hcont isClosed_Ici
    (f := fun x : α => |g x| ^ p) (μ := μ)
    (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg (g x)) p)
    hgp hgi
  have hJ' : ((∫ x, |g x| ^ p ∂μ) ^ (q / p)) ≤ ∫ x, |g x| ^ q ∂μ := by
    simpa [hcongr] using hJ
  have hI0 : 0 ≤ ∫ x, |g x| ^ p ∂μ :=
    integral_nonneg (fun x => Real.rpow_nonneg (abs_nonneg (g x)) p)
  have hraise := Real.rpow_le_rpow (Real.rpow_nonneg hI0 (q / p)) hJ' (by positivity : (0 : ℝ) ≤ 1 / q)
  unfold lpNorm
  have hleft : ((∫ x, |g x| ^ p ∂μ) ^ (q / p)) ^ (1 / q) =
      (∫ x, |g x| ^ p ∂μ) ^ (1 / p) := by
    rw [← Real.rpow_mul hI0]
    congr 1
    field_simp [hp0.ne', hq0.ne']
  have hr := hraise
  rw [hleft] at hr
  exact hr

/-- On a probability space, `|g|^q` integrable with `0 < p ≤ q` implies
`|g|^p` integrable (for measurable `g`). -/
lemma integrable_abs_rpow_of_le_prob {μ : Measure α} [IsProbabilityMeasure μ]
    {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q) {g : α → ℝ}
    (hg_meas : AEStronglyMeasurable g μ)
    (hgq : Integrable (fun x => |g x| ^ q) μ) :
    Integrable (fun x => |g x| ^ p) μ := by
  have hq0 : 0 < q := lt_of_lt_of_le hp0 hpq
  have hmeas : AEStronglyMeasurable (fun x => |g x| ^ p) μ := by
    have hga : AEMeasurable (fun x => g x) μ := hg_meas.aemeasurable
    have hnorm : AEMeasurable (fun x => ‖g x‖) μ := hga.norm
    have hpow : AEMeasurable (fun x => ‖g x‖ ^ p) μ := hnorm.pow_const p
    have hEq : (fun x => ‖g x‖ ^ p) = fun x => |g x| ^ p := by
      funext x; rw [Real.norm_eq_abs]
    rw [← hEq]
    exact hpow.aestronglyMeasurable
  have hmajor : Integrable (fun x : α => (1 : ℝ) + |g x| ^ q) μ :=
    (integrable_const (1 : ℝ)).add hgq
  refine hmajor.mono' hmeas (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg (g x)) p)]
  by_cases hle : |g x| ≤ 1
  · have hA : |g x| ^ p ≤ 1 := Real.rpow_le_one (abs_nonneg _) hle hp0.le
    have hB : 0 ≤ |g x| ^ q := Real.rpow_nonneg (abs_nonneg _) q
    linarith
  · have hge : (1 : ℝ) ≤ |g x| := le_of_not_ge hle
    have hA : |g x| ^ p ≤ |g x| ^ q :=
      Real.rpow_le_rpow_of_exponent_le hge hpq
    have hB : 0 ≤ |g x| ^ q := Real.rpow_nonneg (abs_nonneg _) q
    linarith

end RieszChaos.M15
