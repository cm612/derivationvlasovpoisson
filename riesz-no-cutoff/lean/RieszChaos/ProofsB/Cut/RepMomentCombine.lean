module

public import RieszChaos.ProofsB.Cut.CutRepeatShellCount
public import RieszChaos.ProofsB.Cut.CutRepeatTail

@[expose] public section

namespace RieszChaos.ProofsB

open Set Filter MeasureTheory

/-- Two logarithmic shell counts and one positive-power velocity cutoff
can be paid for with an arbitrarily small exponent. -/
theorem cut_repeat_shell_loss {η : ℝ} (hη : 0 < η) :
    ∃ K ≥ 0, ∀ᶠ N : ℕ in atTop,
      ((Finset.range (Nat.log 2 N + 2)).card : ℝ) ^ 2 * (N : ℝ) ^ (η / 3) ≤
        K * (N : ℝ) ^ η := by
  have hη' : 0 < η / 3 := by positivity
  obtain ⟨A, hA, hAN⟩ := cut_repeat_dyadic_count (η / 3) hη'
  refine ⟨A ^ 2, sq_nonneg _, ?_⟩
  filter_upwards [hAN, eventually_ge_atTop (1 : ℕ)] with N hN h1
  have hn : 0 < (N : ℝ) := zero_lt_one.trans_le (by exact_mod_cast h1)
  have hcount : ((Finset.range (Nat.log 2 N + 2)).card : ℝ) ≤ A * (N : ℝ) ^ (η / 3) := by
    have hh : 0 ≤ ((Finset.range (Nat.log 2 N + 2)).card : ℝ) := Nat.cast_nonneg _
    rw [Real.norm_of_nonneg hh, norm_one, mul_one] at hN
    exact hN
  calc
    _ ≤ (A * (N : ℝ) ^ (η / 3)) ^ 2 * (N : ℝ) ^ (η / 3) := by gcongr
    _ = _ := by
      rw [mul_pow, pow_two ((N : ℝ) ^ (η / 3)), mul_assoc,
        ← Real.rpow_add hn, ← Real.rpow_add hn]
      congr 2
      ring

/-- Split the square moment at the velocity cutoff. On its complement,
a polynomial envelope and the large-mark tail give the same target rate. -/
theorem cut_repeat_add_mark_tail {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {E : Set X} (hE : MeasurableSet E) {P : X → ℝ}
    (hP : Integrable (fun x => P x ^ 2) μ) {A ε B : ℝ}
    (hA : ∀ᵐ x ∂μ, |P x| ≤ A)
    (hε : μ.real Eᶜ ≤ ε) (hB : (∫ x in E, P x ^ 2 ∂μ) ≤ B) :
    (∫ x, P x ^ 2 ∂μ) ≤ B + ε * A ^ 2 := by
  rw [← integral_add_compl hE hP]
  refine add_le_add hB ?_
  calc
    _ ≤ ∫ _x in Eᶜ, A ^ 2 ∂μ := by
      apply integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg (P x)) (integrable_const _)
      filter_upwards [ae_restrict_of_ae hA] with x hx
      rw [← sq_abs (P x)]
      exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    _ = μ.real Eᶜ * A ^ 2 := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hε (sq_nonneg A)

end RieszChaos.ProofsB
