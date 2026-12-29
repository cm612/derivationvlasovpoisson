module

public import RieszChaos.ProofsB.VarSup.SignedDyson
public import RieszChaos.ProofsB.VarSup.Uniform
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped ENNReal

/-- A uniform bound on the second signed Dyson term propagates to a summable
factorial bound on the remaining terms. -/
theorem varSup_loss_iteration {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K : ℝ → Phase → Phase → ℝ} {T C : ℝ} {R : ℝ≥0∞}
    (hC : 0 ≤ C) (hR : R < ⊤)
    (hrow : ∀ s ∈ Icc 0 T, VarSupUniform μ (K s) R)
    (hfirst : ∀ t ∈ Icc 0 T, ∀ x z, |varSupSignedDyson μ K 1 t x z| ≤ C) :
    ∃ b : ℕ → ℝ, Summable b ∧ (∀ n, 0 ≤ b n) ∧
      ∀ n : ℕ, ∀ t ∈ Icc 0 T, ∀ x z, |varSupSignedDyson μ K (n+1) t x z| ≤ b n := by
  let r : ℝ := R.toReal
  have hr : 0 ≤ r := ENNReal.toReal_nonneg
  have row_integral {s : ℝ} (hs : s ∈ Icc 0 T) (x : Phase) :
      Integrable (K s x) μ ∧ (∫ y, ‖K s x y‖ ∂μ) ≤ r := by
    have h := hrow s hs
    have hfin := (h.row x).trans_lt hR
    have hi : Integrable (K s x) μ :=
      ⟨h.meas.of_uncurry_left.stronglyMeasurable.aestronglyMeasurable,
        hasFiniteIntegral_iff_eNorm.mpr hfin⟩
    refine ⟨hi, ?_⟩
    rw [integral_norm_eq_lintegral_eNorm hi.aestronglyMeasurable]
    exact ENNReal.toReal_mono hR.ne (h.row x)
  let a (n : ℕ) : ℝ := C * (r ^ n / n.factorial)
  have ha (n : ℕ) : 0 ≤ a n := by
    dsimp [a]
    positivity
  have hiter (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) (x z : Phase) :
      |varSupSignedDyson μ K (n+1) t x z| ≤ a n * t ^ n := by
    induction n generalizing t x z with
    | zero => simpa [a] using hfirst t ht x z
    | succ n ih =>
      let F (s : ℝ) := ∫ y, K s x y * varSupSignedDyson μ K (n+1) s y z ∂μ
      let G (s : ℝ) := (r * a n) * s ^ n
      have hG : Continuous G := continuous_const.mul (continuous_id.pow n)
      have hFG (s : ℝ) (hs : s ∈ Icc 0 t) : ‖F s‖ ≤ G s := by
        have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
        obtain ⟨hi, hb⟩ := row_integral hs' x
        have hc : 0 ≤ a n * s ^ n := mul_nonneg (ha n) (pow_nonneg hs.1 n)
        calc
          ‖F s‖ ≤ ∫ y, ‖K s x y‖ * (a n * s ^ n) ∂μ := by
            apply norm_integral_le_of_norm_le (hi.norm.mul_const _)
            exact Filter.Eventually.of_forall fun y => by
              rw [norm_mul, Real.norm_eq_abs (varSupSignedDyson μ K (n+1) s y z)]
              exact mul_le_mul_of_nonneg_left (ih s hs' y z) (norm_nonneg _)
          _ ≤ G s := by
            rw [integral_mul_const]
            simpa only [G, mul_assoc] using mul_le_mul_of_nonneg_right hb hc
      change |∫ s in Icc 0 t, F s| ≤ a (n+1) * t ^ (n+1)
      rw [← Real.norm_eq_abs, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.1]
      refine (intervalIntegral.norm_integral_le_of_norm_le ht.1
        (Filter.Eventually.of_forall fun s hs => hFG s ⟨hs.1.le, hs.2⟩)
        (hG.intervalIntegrable 0 t)).trans_eq ?_
      change (∫ s in 0..t, (r * a n) * s ^ n) = a (n+1) * t ^ (n+1)
      rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
      simp only [a, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
      have hn : (n.factorial : ℝ) ≠ 0 := by positivity
      have hn' : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      <;> ring
  let b (n : ℕ) : ℝ := C * ((r * |T|) ^ n / n.factorial)
  refine ⟨b, (Real.summable_pow_div_factorial (r * |T|)).mul_left C, ?_, ?_⟩
  · intro n
    dsimp [b]
    positivity
  · intro n t ht x z
    refine (hiter n t ht x z).trans ?_
    calc
      a n * t ^ n ≤ a n * |T| ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 (ht.2.trans (le_abs_self T)) _) (ha n)
      _ = b n := by
        simp only [a, b, mul_pow]
        ring

end RieszChaos.ProofsB
