module

public import RieszChaos.ProofsB.Lead.CltCoord

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Finset Filter Topology
open scoped BigOperators

namespace RieszChaos.ProofsB

/-- Taylor bound for the complex exponential of a real number. -/
lemma clt_cexp_bound (z : ℝ) :
    ‖Complex.exp (Complex.I * z) - 1 - Complex.I * z + (z : ℂ) ^ 2 / 2‖ ≤ 4 * |z| ^ 3 := by
  by_cases hz : |z| ≤ 1
  · have hx : ‖Complex.I * (z : ℂ)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact hz
    have h := Complex.exp_bound hx (n := 3) (by norm_num)
    have e : Complex.exp (Complex.I * z) - 1 - Complex.I * z + (z : ℂ) ^ 2 / 2 =
        Complex.exp (Complex.I * z) - ∑ m ∈ Finset.range 3, (Complex.I * z) ^ m / (m.factorial : ℂ) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [e]
    refine h.trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hpos : 0 ≤ |z| ^ 3 := by positivity
    norm_num
    nlinarith [hpos]
  · push_neg at hz
    have h1 : ‖Complex.exp (Complex.I * z)‖ = 1 := by
      rw [Complex.norm_exp]
      simp
    have hIz : ‖(Complex.I * (z : ℂ))‖ = |z| := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hz2 : ‖(z : ℂ) ^ 2 / 2‖ = |z| ^ 2 / 2 := by
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      norm_num
    have tri : ‖Complex.exp (Complex.I * z) - 1 - Complex.I * z + (z : ℂ) ^ 2 / 2‖ ≤
        ‖Complex.exp (Complex.I * z)‖ + ‖(1 : ℂ)‖ + ‖Complex.I * (z : ℂ)‖ + ‖(z : ℂ) ^ 2 / 2‖ := by
      calc ‖Complex.exp (Complex.I * z) - 1 - Complex.I * z + (z : ℂ) ^ 2 / 2‖
          ≤ ‖Complex.exp (Complex.I * z) - 1 - Complex.I * z‖ + ‖(z : ℂ) ^ 2 / 2‖ :=
            norm_add_le _ _
        _ ≤ (‖Complex.exp (Complex.I * z) - 1‖ + ‖Complex.I * (z : ℂ)‖) + ‖(z : ℂ) ^ 2 / 2‖ := by
            gcongr
            exact norm_sub_le _ _
        _ ≤ ((‖Complex.exp (Complex.I * z)‖ + ‖(1 : ℂ)‖) + ‖Complex.I * (z : ℂ)‖)
              + ‖(z : ℂ) ^ 2 / 2‖ := by
            gcongr
            exact norm_sub_le _ _
        _ = _ := by ring
    rw [h1, hz2, hIz, norm_one] at tri
    have ha0 : 0 ≤ |z| := abs_nonneg z
    have ha2 : 1 ≤ |z| ^ 2 := by nlinarith
    have ha3 : 1 ≤ |z| ^ 3 := by nlinarith
    have hz3 : |z| ≤ |z| ^ 3 := by nlinarith [mul_nonneg ha0 (sub_nonneg.2 ha2)]
    have hz4 : |z| ^ 2 ≤ |z| ^ 3 := by nlinarith [mul_nonneg (sq_nonneg |z|) (sub_nonneg.2 hz.le)]
    nlinarith

/-- The auxiliary one-variable estimate `|e^a (1-a) - 1| ≤ 2 e^a a²` for `a ≥ 0`. -/
lemma clt_exp_aux {a : ℝ} (ha : 0 ≤ a) :
    |Real.exp a * (1 - a) - 1| ≤ 2 * Real.exp a * a ^ 2 := by
  have key : |Real.exp (-a) - 1 + a| ≤ 2 * a ^ 2 := by
    by_cases h1 : a ≤ 1
    · have := Real.abs_exp_sub_one_sub_id_le (x := -a) (by rw [abs_neg, abs_of_nonneg ha]; exact h1)
      have e : Real.exp (-a) - 1 + a = Real.exp (-a) - 1 - (-a) := by ring
      rw [e]
      have hs : (-a) ^ 2 = a ^ 2 := by ring
      rw [hs] at this
      nlinarith [sq_nonneg a]
    · push_neg at h1
      have hp : 0 < Real.exp (-a) := Real.exp_pos _
      have hle : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have : |Real.exp (-a) - 1 + a| ≤ 2 * a := by
        rw [abs_le]
        constructor <;> linarith
      nlinarith [sq_nonneg a]
  have e : Real.exp a * (1 - a) - 1 = -(Real.exp a * (Real.exp (-a) - 1 + a)) := by
    have h : Real.exp a * Real.exp (-a) = 1 := by
      rw [← Real.exp_add]; simp
    linear_combination h
  rw [e, abs_neg, abs_mul, abs_of_pos (Real.exp_pos a)]
  nlinarith [Real.exp_pos a]

/-- Jensen for the fourth moment: `(∫ g²)² ≤ ∫ g⁴` for bounded measurable `g`. -/
lemma clt_jensen {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {g : Y → ℝ} (hg : Measurable g) {C : ℝ} (hb : ∀ y, |g y| ≤ C) :
    (∫ y, g y ^ 2 ∂ν) ^ 2 ≤ ∫ y, g y ^ 4 ∂ν := by
  obtain ⟨c, hc⟩ : ∃ c, c = ∫ y, g y ^ 2 ∂ν := ⟨_, rfl⟩
  rw [← hc]
  have hi2 : Integrable (fun y => g y ^ 2) ν := by
    refine clt_integrable_bdd (hg.pow_const 2) (C := C ^ 2) (fun y => ?_)
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb y) 2
  have hi4 : Integrable (fun y => g y ^ 4) ν := by
    refine clt_integrable_bdd (hg.pow_const 4) (C := C ^ 4) (fun y => ?_)
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb y) 4
  have hI2c : Integrable (fun y => 2 * c * g y ^ 2) ν := hi2.const_mul (2 * c)
  have hI1 : Integrable (fun y => g y ^ 4 - 2 * c * g y ^ 2) ν := hi4.sub hI2c
  have hnn : 0 ≤ ∫ y, (g y ^ 2 - c) ^ 2 ∂ν := integral_nonneg fun y => sq_nonneg _
  have hexp : ∀ y, (g y ^ 2 - c) ^ 2 = (g y ^ 4 - 2 * c * g y ^ 2) + c ^ 2 := fun y => by ring
  simp only [hexp] at hnn
  have hint : ∫ y, ((g y ^ 4 - 2 * c * g y ^ 2) + c ^ 2) ∂ν
      = (∫ y, g y ^ 4 ∂ν - 2 * c * ∫ y, g y ^ 2 ∂ν) + c ^ 2 := by
    rw [integral_add hI1 (integrable_const _), integral_sub hi4 hI2c, integral_const_mul]
    simp
  rw [hint, ← hc] at hnn
  nlinarith [hnn]

/-- The stopping inequality for the sum of the stopped conditional variances. -/
lemma clt_stop_nat (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) {c : ℝ} (hc : 0 ≤ c) (j : ℕ) :
    (∑ k ∈ Finset.range j, (if ∑ l ∈ Finset.range (k + 1), g l ≤ c then g k else 0)) ≤ c ∧
      (∑ l ∈ Finset.range j, g l ≤ c →
        ∑ k ∈ Finset.range j, (if ∑ l ∈ Finset.range (k + 1), g l ≤ c then g k else 0)
          = ∑ l ∈ Finset.range j, g l) := by
  induction j with
  | zero => simp [hc]
  | succ j ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hS : ∑ l ∈ Finset.range (j + 1), g l = ∑ l ∈ Finset.range j, g l + g j :=
      Finset.sum_range_succ _ _
    have hE : ∑ k ∈ Finset.range (j + 1), (if ∑ l ∈ Finset.range (k + 1), g l ≤ c then g k else 0)
        = ∑ k ∈ Finset.range j, (if ∑ l ∈ Finset.range (k + 1), g l ≤ c then g k else 0)
          + (if ∑ l ∈ Finset.range (j + 1), g l ≤ c then g j else 0) :=
      Finset.sum_range_succ _ _
    rw [hE]
    by_cases h : ∑ l ∈ Finset.range (j + 1), g l ≤ c
    · have hle : ∑ l ∈ Finset.range j, g l ≤ c := by linarith [hg j]
      have hT := ih2 hle
      rw [if_pos h]
      refine ⟨?_, fun _ => ?_⟩
      · rw [hT, ← hS]; exact h
      · rw [hT, hS]
    · rw [if_neg h]
      exact ⟨by simpa using ih1, fun hh => absurd hh h⟩

/-- Measurability of a parametric integral. -/
lemma clt_meas_param {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure β} [SFinite ν] {F : α × β → ℝ} (hF : Measurable F) :
    Measurable (fun a => ∫ b, F (a, b) ∂ν) :=
  (hF.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

end RieszChaos.ProofsB
