module

public import RieszChaos.ProofsB.Cut.CutRepeatStar

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter

/-- A polynomial envelope and an arbitrarily small complement probability
give the bad-set bound at any fixed power scale. -/
theorem cut_repeat_tail_conditional {X : ℕ → Type*} [∀ N, MeasurableSpace (X N)]
    {μ : ∀ N, Measure (X N)} [∀ N, IsFiniteMeasure (μ N)]
    {P : ∀ N, X N → ℝ} {G : ∀ N, Set (X N)}
    {c C e : ℝ} (hC : 0 ≤ C)
    (hP : ∀ᶠ N : ℕ in atTop, ∀ x, |P N x| ≤ C * (N : ℝ) ^ e)
    (hG : ∀ D : ℝ, 0 < D → ∀ᶠ N : ℕ in atTop, (μ N).real (G N)ᶜ ≤ (N : ℝ) ^ (-D)) :
    StarBound (fun N => ∫ x in (G N)ᶜ, P N x ^ 2 ∂μ N) (lengthScale c) := by
  let D := 1 + |2 * e + c|
  have hD : 0 < D := by dsimp [D]; positivity
  intro η hη
  refine ⟨C ^ 2, sq_nonneg C, ?_⟩
  filter_upwards [hP, hG D hD, eventually_ge_atTop 1] with N hp hg hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : 0 < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  let A := C * (N : ℝ) ^ e
  have hpoint (x : X N) : P N x ^ 2 ≤ A ^ 2 := by
    rw [← sq_abs (P N x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hp x) 2
  have hNnonneg : 0 ≤ ∫ x in (G N)ᶜ, P N x ^ 2 ∂μ N := integral_nonneg (fun x => sq_nonneg _)
  have he : 2 * e - D ≤ η - c := by
    dsimp [D]
    linarith [le_abs_self (2 * e + c)]
  rw [Real.norm_of_nonneg hNnonneg, Real.norm_of_nonneg (lengthScale_pos c hN).le]
  calc
    _ ≤ ∫ _x in (G N)ᶜ, A ^ 2 ∂μ N :=
      integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg (P N x)) (integrable_const _)
        (ae_of_all _ hpoint)
    _ = (μ N).real (G N)ᶜ * A ^ 2 := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ (N : ℝ) ^ (-D) * A ^ 2 := mul_le_mul_of_nonneg_right hg (sq_nonneg A)
    _ = C ^ 2 * (N : ℝ) ^ (2 * e - D) := by
      unfold A
      rw [mul_pow, pow_two ((N : ℝ) ^ e), ← Real.rpow_add hN0 e e,
        sub_eq_add_neg, Real.rpow_add hN0 (2 * e) (-D), show e + e = 2 * e by ring]
      ring
    _ ≤ C ^ 2 * (N : ℝ) ^ (η - c) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 he) (sq_nonneg C)
    _ = _ := by rw [lengthScale, sub_eq_add_neg, Real.rpow_add hN0, mul_assoc]

end RieszChaos.ProofsB
