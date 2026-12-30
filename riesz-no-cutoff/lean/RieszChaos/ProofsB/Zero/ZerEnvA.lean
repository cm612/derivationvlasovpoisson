module

public import RieszChaos.Setting.Measures

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology

namespace RieszChaos.ProofsB

/-! # Exponential sup-envelope of a bounded profile (plan Z2, envelope step 1)

For a bounded nonnegative profile `s` on phase space, `zerEnv s z` is the
supremum of `s z' · e^{-‖z - z'‖}`.  It dominates `s`, is positive where `s`
is, satisfies the unit-scale log-Lipschitz bounds
`zerEnv s t ≤ e^{‖t - z‖} zerEnv s z`, is continuous, and has polynomially
weighted decay whenever `s` does. -/

/-- The exponential sup-envelope `z ↦ sup_{z'} s z' · e^{-‖z - z'‖}`. -/
noncomputable def zerEnv (s : Phase → ℝ) (z : Phase) : ℝ :=
  ⨆ z' : Phase, s z' * Real.exp (-‖z - z'‖)

section Env

variable {s : Phase → ℝ}

lemma zerEnv_bdd (hs0 : ∀ z, 0 ≤ s z) {M : ℝ} (hM : ∀ z, s z ≤ M) (z : Phase) :
    BddAbove (Set.range fun z' : Phase => s z' * Real.exp (-‖z - z'‖)) := by
  refine ⟨M, ?_⟩
  rintro _ ⟨z', rfl⟩
  have h1 : Real.exp (-‖z - z'‖) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith [norm_nonneg (z - z')]
  calc s z' * Real.exp (-‖z - z'‖) ≤ s z' * 1 := mul_le_mul_of_nonneg_left h1 (hs0 z')
    _ ≤ M := by rw [mul_one]; exact hM z'

lemma zerEnv_ge (hs0 : ∀ z, 0 ≤ s z) {M : ℝ} (hM : ∀ z, s z ≤ M) (z : Phase) :
    s z ≤ zerEnv s z := by
  have h := le_ciSup (zerEnv_bdd hs0 hM z) z
  simpa [zerEnv] using h

lemma zerEnv_nonneg (hs0 : ∀ z, 0 ≤ s z) {M : ℝ} (hM : ∀ z, s z ≤ M) (z : Phase) :
    0 ≤ zerEnv s z :=
  le_trans (hs0 z) (zerEnv_ge hs0 hM z)

/-- Upper log-Lipschitz bound: `zerEnv s t ≤ e^{‖t - z‖} zerEnv s z`. -/
lemma zerEnv_le_mul (hs0 : ∀ z, 0 ≤ s z) {M : ℝ} (hM : ∀ z, s z ≤ M) (t z : Phase) :
    zerEnv s t ≤ Real.exp ‖t - z‖ * zerEnv s z := by
  unfold zerEnv
  refine ciSup_le fun z' => ?_
  have hz : s z' * Real.exp (-‖z - z'‖) ≤ ⨆ z'' : Phase, s z'' * Real.exp (-‖z - z''‖) :=
    le_ciSup (zerEnv_bdd hs0 hM z) z'
  have h1 : ‖z - z'‖ ≤ ‖z - t‖ + ‖t - z'‖ := by
    have := norm_add_le (z - t) (t - z')
    rwa [sub_add_sub_cancel] at this
  have hexp : -‖t - z'‖ ≤ ‖t - z‖ + -‖z - z'‖ := by
    rw [norm_sub_rev z t] at h1
    linarith
  calc s z' * Real.exp (-‖t - z'‖)
      ≤ s z' * Real.exp (‖t - z‖ + -‖z - z'‖) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (hs0 z')
    _ = Real.exp ‖t - z‖ * (s z' * Real.exp (-‖z - z'‖)) := by
        rw [Real.exp_add]; ring
    _ ≤ Real.exp ‖t - z‖ * ⨆ z'' : Phase, s z'' * Real.exp (-‖z - z''‖) :=
        mul_le_mul_of_nonneg_left hz (Real.exp_nonneg _)

/-- Lower log-Lipschitz bound: `e^{-‖z - t‖} zerEnv s z ≤ zerEnv s t`. -/
lemma zerEnv_lower (hs0 : ∀ z, 0 ≤ s z) {M : ℝ} (hM : ∀ z, s z ≤ M) (t z : Phase) :
    Real.exp (-‖z - t‖) * zerEnv s z ≤ zerEnv s t := by
  have h := zerEnv_le_mul hs0 hM z t
  calc Real.exp (-‖z - t‖) * zerEnv s z
      ≤ Real.exp (-‖z - t‖) * (Real.exp ‖z - t‖ * zerEnv s t) :=
        mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)
    _ = zerEnv s t := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

lemma zerEnv_pos (hs0 : ∀ z, 0 ≤ s z) {M : ℝ} (hM : ∀ z, s z ≤ M) {z0 : Phase}
    (hz0 : 0 < s z0) (z : Phase) : 0 < zerEnv s z :=
  lt_of_lt_of_le (mul_pos hz0 (Real.exp_pos _)) (le_ciSup (zerEnv_bdd hs0 hM z) z0)

/-- The sup-envelope is continuous (squeezed between the two log-Lipschitz bounds). -/
lemma zerEnv_continuous (hs0 : ∀ z, 0 ≤ s z) {M : ℝ} (hM : ∀ z, s z ≤ M) :
    Continuous (zerEnv s) := by
  rw [continuous_iff_continuousAt]
  intro z
  unfold ContinuousAt
  have hlo : Tendsto (fun t : Phase => Real.exp (-‖z - t‖) * zerEnv s z) (𝓝 z)
      (𝓝 (zerEnv s z)) := by
    have hc : Continuous (fun t : Phase => Real.exp (-‖z - t‖) * zerEnv s z) := by
      fun_prop
    simpa using hc.tendsto z
  have hhi : Tendsto (fun t : Phase => Real.exp ‖t - z‖ * zerEnv s z) (𝓝 z)
      (𝓝 (zerEnv s z)) := by
    have hc : Continuous (fun t : Phase => Real.exp ‖t - z‖ * zerEnv s z) := by
      fun_prop
    simpa using hc.tendsto z
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi
    (fun t => zerEnv_lower hs0 hM t z) (fun t => zerEnv_le_mul hs0 hM t z)

/-- An elementary bound: `(1 + x)^k ≤ (2k)^k e^{x/2}` for `x ≥ 0`. -/
lemma zer_poly_le_exp (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) ^ k ≤ (2 * (k : ℝ)) ^ k * Real.exp (x / 2) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · norm_num
    linarith
  · have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    have hkpos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
    have h1 : 1 + x ≤ (2 * (k : ℝ)) * (1 + x / (2 * (k : ℝ))) := by
      have e : (2 * (k : ℝ)) * (x / (2 * (k : ℝ))) = x := by field_simp
      rw [mul_add, mul_one, e]
      linarith
    have h2 : (1 + x) ^ k ≤ ((2 * (k : ℝ)) * (1 + x / (2 * (k : ℝ)))) ^ k :=
      pow_le_pow_left₀ (by linarith) h1 k
    have h3 : 1 + x / (2 * (k : ℝ)) ≤ Real.exp (x / (2 * (k : ℝ))) := by
      linarith [Real.add_one_le_exp (x / (2 * (k : ℝ)))]
    have h4 : (1 + x / (2 * (k : ℝ))) ^ k ≤ (Real.exp (x / (2 * (k : ℝ)))) ^ k :=
      pow_le_pow_left₀ (by positivity) h3 k
    have h5 : (Real.exp (x / (2 * (k : ℝ)))) ^ k = Real.exp (x / 2) := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp
    calc (1 + x) ^ k ≤ ((2 * (k : ℝ)) * (1 + x / (2 * (k : ℝ)))) ^ k := h2
      _ = (2 * (k : ℝ)) ^ k * (1 + x / (2 * (k : ℝ))) ^ k := mul_pow _ _ _
      _ ≤ (2 * (k : ℝ)) ^ k * Real.exp (x / 2) := by
          rw [← h5]
          exact mul_le_mul_of_nonneg_left h4 (by positivity)

/-- Polynomially weighted decay of the sup-envelope, from the same decay of `s`. -/
lemma zerEnv_decay (hs0 : ∀ z, 0 ≤ s z) {M : ℝ} (hM : ∀ z, s z ≤ M)
    (hdec : ∀ k : ℕ, ∃ K : ℝ, ∀ z, s z * (1 + ‖z‖) ^ k ≤ K) (k : ℕ) :
    ∃ B : ℝ, ∀ z, zerEnv s z * (1 + ‖z‖) ^ k ≤ B := by
  obtain ⟨K, hK⟩ := hdec k
  have hM0 : 0 ≤ M := le_trans (hs0 0) (hM 0)
  have hK0 : 0 ≤ K := le_trans (mul_nonneg (hs0 0) (pow_nonneg (by positivity) k)) (hK 0)
  refine ⟨M * (2 * (k : ℝ)) ^ k + 2 ^ k * K, fun z => ?_⟩
  have hw : 0 < (1 + ‖z‖) ^ k := pow_pos (by linarith [norm_nonneg z]) k
  have hterm : ∀ z' : Phase, s z' * Real.exp (-‖z - z'‖)
      ≤ (M * (2 * (k : ℝ)) ^ k + 2 ^ k * K) / (1 + ‖z‖) ^ k := by
    intro z'
    rw [le_div_iff₀ hw]
    by_cases hc : ‖z'‖ ≤ ‖z‖ / 2
    · have hd : ‖z‖ / 2 ≤ ‖z - z'‖ := by
        have := norm_sub_norm_le z z'
        linarith
      have he : Real.exp (-‖z - z'‖) ≤ Real.exp (-(‖z‖ / 2)) :=
        Real.exp_le_exp.mpr (by linarith)
      have hp := zer_poly_le_exp k (norm_nonneg z)
      have hes : Real.exp (-(‖z‖ / 2)) * Real.exp (‖z‖ / 2) = 1 := by
        rw [← Real.exp_add]; simp
      have hA : s z' * Real.exp (-‖z - z'‖) * (1 + ‖z‖) ^ k
          ≤ M * Real.exp (-(‖z‖ / 2)) * ((2 * (k : ℝ)) ^ k * Real.exp (‖z‖ / 2)) := by
        apply mul_le_mul
        · exact mul_le_mul (hM z') he (Real.exp_nonneg _) hM0
        · exact hp
        · exact pow_nonneg (by linarith [norm_nonneg z]) k
        · exact mul_nonneg hM0 (Real.exp_nonneg _)
      have hB : M * Real.exp (-(‖z‖ / 2)) * ((2 * (k : ℝ)) ^ k * Real.exp (‖z‖ / 2))
          = M * (2 * (k : ℝ)) ^ k := by
        linear_combination (M * (2 * (k : ℝ)) ^ k) * hes
      have hC : 0 ≤ 2 ^ k * K := mul_nonneg (by positivity) hK0
      have hD : 0 ≤ M * (2 * (k : ℝ)) ^ k := mul_nonneg hM0 (by positivity)
      linarith
    · push_neg at hc
      have h1 : 1 + ‖z‖ ≤ 2 * (1 + ‖z'‖) := by linarith
      have h2 : (1 + ‖z‖) ^ k ≤ 2 ^ k * (1 + ‖z'‖) ^ k := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by linarith [norm_nonneg z]) h1 k
      have h3 : s z' * (1 + ‖z'‖) ^ k ≤ K := hK z'
      have hD : 0 ≤ M * (2 * (k : ℝ)) ^ k := mul_nonneg hM0 (by positivity)
      have h4 : Real.exp (-‖z - z'‖) ≤ 1 := by
        rw [Real.exp_le_one_iff]; linarith [norm_nonneg (z - z')]
      have hs' : 0 ≤ s z' := hs0 z'
      calc s z' * Real.exp (-‖z - z'‖) * (1 + ‖z‖) ^ k
          ≤ s z' * 1 * (2 ^ k * (1 + ‖z'‖) ^ k) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left h4 hs') h2
            · exact pow_nonneg (by linarith [norm_nonneg z]) k
            · exact mul_nonneg hs' zero_le_one
        _ = 2 ^ k * (s z' * (1 + ‖z'‖) ^ k) := by ring
        _ ≤ 2 ^ k * K := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ ≤ M * (2 * (k : ℝ)) ^ k + 2 ^ k * K := by linarith
  exact (le_div_iff₀ hw).mp (ciSup_le hterm)

end Env

end RieszChaos.ProofsB
