import Mathlib
import RepulsiveChaos.Blocks.Impulse
open MeasureTheory ProbabilityTheory Set Metric
open RepulsiveChaos

noncomputable def radialField (k : ℝ → ℝ) (x : Pos) : Pos :=
  if x = 0 then 0 else (k ‖x‖ / ‖x‖) • x

/-- For every admissible datum, the conclusion of moment_kernel_exists fails with `C₁ = 2`. -/
example (χ₀ : ℝ → ℝ) (hχ0 : ∀ r ≤ 3 / 4, χ₀ r = 0)
    (ψ : Fin 4 → ℝ → ℝ) (a b : Fin 4 → ℝ)
    (hψs : ∀ l u, ψ l u ≠ 0 → a l < u ∧ u < b l) (ha : ∀ l, 1 / 2 ≤ a l) :
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ρ : ℝ, 0 < ε → 2 * ε ≤ ρ → ∀ k : ℝ → ℝ, ContinuousOn k (Ioi 0) →
      (∀ r, ε ≤ r → k r = (r ^ 2)⁻¹) → (∀ r, 0 < r → |k r| ≤ 2 * (r ^ 2)⁻¹) →
      ∃ c : Fin 4 → ℝ, (∀ l, |c l| ≤ C) ∧
        have D : Pos → Pos := fun x => radialField k x -
          radialField (fun r => (r ^ 2)⁻¹ * (χ₀ (r / ρ) + ∑ l, c l * ψ l (r / ρ))) x
        (∀ x, ρ < ‖x‖ → D x = 0) ∧ (∀ x, ‖D x‖ ≤ C * (ε + ‖x‖) ^ (-(2 : ℝ))) ∧
        ∀ j < 8, ∀ L : ContinuousMultilinearMap ℝ (fun _ : Fin j => Pos) ℝ,
          ∫ x, L (fun _ => x) • D x = 0 := by
  rintro ⟨C, hC, h⟩
  obtain ⟨k, hk⟩ : ∃ k : ℝ → ℝ, k = fun r => (r ^ 2)⁻¹ * max 1 (2 - r) := ⟨_, rfl⟩
  have hkc : ContinuousOn k (Ioi 0) := by
    rw [hk]
    refine ContinuousOn.mul ?_ ?_
    · exact ContinuousOn.inv₀ (continuous_pow 2).continuousOn (fun r hr => pow_ne_zero 2 (Set.mem_Ioi.1 hr).ne')
    · exact (Continuous.max (continuous_const (y := (1:ℝ))) (Continuous.sub (continuous_const (y := (2:ℝ))) continuous_id)).continuousOn
  have hk1 : ∀ r, 1 ≤ r → k r = (r ^ 2)⁻¹ := by
    intro r hr
    rw [hk]
    show (r ^ 2)⁻¹ * max 1 (2 - r) = _
    rw [max_eq_left (by linarith), mul_one]
  have hk2 : ∀ r, 0 < r → |k r| ≤ 2 * (r ^ 2)⁻¹ := by
    intro r hr
    rw [hk]
    show |(r ^ 2)⁻¹ * max 1 (2 - r)| ≤ _
    have hpos : 0 < (r ^ 2)⁻¹ := by positivity
    rw [abs_of_nonneg (mul_nonneg hpos.le (le_trans zero_le_one (le_max_left _ _)))]
    have : max 1 (2 - r) ≤ 2 := max_le (by norm_num) (by linarith)
    nlinarith
  obtain ⟨c, hc, -, hD, -⟩ := h 1 2 one_pos (by norm_num) k hkc hk1 hk2
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 / (C + 2) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr1 : r < 1 := by
    rw [hr, div_lt_one (by linarith)]; linarith
  obtain ⟨x, hx⟩ : ∃ x : Pos, x = EuclideanSpace.single 0 r := ⟨_, rfl⟩
  have hxn : ‖x‖ = r := by
    rw [hx]; simp [abs_of_pos hr0]
  have hx0 : x ≠ 0 := by
    intro h0; rw [h0] at hxn; simp at hxn; linarith
  have hKt : (r ^ 2)⁻¹ * (χ₀ (r / 2) + ∑ l, c l * ψ l (r / 2)) = 0 := by
    have h1 : χ₀ (r / 2) = 0 := hχ0 _ (by linarith)
    have h2 : ∀ l, ψ l (r / 2) = 0 := by
      intro l
      by_contra hne
      have := (hψs l _ hne).1
      have := ha l
      linarith
    simp [h1, h2]
  have hD1 := hD x
  simp only [radialField, if_neg hx0, hxn, hKt] at hD1
  simp only [zero_div, zero_smul, sub_zero] at hD1
  rw [norm_smul, hxn] at hD1
  have hkr : k r = (r ^ 2)⁻¹ * max 1 (2 - r) := by rw [hk]
  have h3 : (r ^ 2)⁻¹ ≤ k r := by
    rw [hkr]; nlinarith [le_max_left 1 (2 - r), (by positivity : 0 < (r ^ 2)⁻¹)]
  have h4 : ‖k r / r‖ * r = k r := by
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (le_trans (by positivity) h3) hr0.le)]
    field_simp
  rw [h4] at hD1
  have h5 : (1 + r) ^ (-(2:ℝ)) ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have h7 : (r ^ 2)⁻¹ = (C + 2) ^ 2 := by
    rw [hr]; field_simp
  have : (C + 2) ^ 2 ≤ C * (1 + r) ^ (-(2:ℝ)) := by
    calc (C + 2) ^ 2 = (r ^ 2)⁻¹ := h7.symm
      _ ≤ k r := h3
      _ ≤ _ := hD1
  nlinarith [mul_le_mul_of_nonneg_left h5 hC]
