module

public import ChaosF.Section7.Proofs.HatErrA

/-! # hat_error piece (E7): generic comparison lemmas for the pair estimates (secant with comparable denominators) -/

@[expose] public section

namespace ChaosF

namespace S7

open MeasureTheory Set

/-- Pointwise secant bound with comparable denominators: if `‖x - y‖ ≤ δ` and `max(r,‖y‖)/2 ≤ max(r,‖x‖)`, then the
difference of the outer forces is at most `9 C δ max(r,‖y‖)^{-3}`. -/
theorem hte_secG {V : Type*} [NormedAddCommGroup V] (O : V → V) (r C δ : ℝ) (hr : 0 < r) (hC : 0 ≤ C)
    (hsec : ∀ x y : V, ‖O x - O y‖ ≤ C * ‖x - y‖ * ((max r ‖x‖ ^ 3)⁻¹ + (max r ‖y‖ ^ 3)⁻¹))
    (x y : V) (hδ : ‖x - y‖ ≤ δ) (hcmp : max r ‖y‖ / 2 ≤ max r ‖x‖) :
    ‖O x - O y‖ ≤ 9 * C * δ * (max r ‖y‖ ^ 3)⁻¹ := by
  have hy0 : 0 < max r ‖y‖ := lt_of_lt_of_le hr (le_max_left _ _)
  have hx0 : 0 < max r ‖x‖ := lt_of_lt_of_le hr (le_max_left _ _)
  have hA : (max r ‖x‖ ^ 3)⁻¹ ≤ 8 * (max r ‖y‖ ^ 3)⁻¹ := by
    have key : ((max r ‖y‖ / 2) ^ 3)⁻¹ = 8 * (max r ‖y‖ ^ 3)⁻¹ := by
      rw [div_pow, inv_div]
      ring
    rw [← key]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hcmp 3)
  have hδ0 : 0 ≤ δ := le_trans (norm_nonneg _) hδ
  have hi0 : 0 ≤ (max r ‖y‖ ^ 3)⁻¹ := (inv_pos.2 (pow_pos hy0 3)).le
  have hi1 : 0 ≤ (max r ‖x‖ ^ 3)⁻¹ := (inv_pos.2 (pow_pos hx0 3)).le
  calc ‖O x - O y‖ ≤ C * ‖x - y‖ * ((max r ‖x‖ ^ 3)⁻¹ + (max r ‖y‖ ^ 3)⁻¹) := hsec x y
    _ ≤ C * δ * ((max r ‖x‖ ^ 3)⁻¹ + (max r ‖y‖ ^ 3)⁻¹) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ hC) (add_nonneg hi1 hi0)
    _ ≤ C * δ * (8 * (max r ‖y‖ ^ 3)⁻¹ + (max r ‖y‖ ^ 3)⁻¹) :=
        mul_le_mul_of_nonneg_left (add_le_add hA le_rfl) (mul_nonneg hC hδ0)
    _ = 9 * C * δ * (max r ‖y‖ ^ 3)⁻¹ := by ring

/-- Comparability from a common reference point: if `u` is within `η max(ε,‖x‖)` of `x` and within `η max(ε,‖y‖)` of
`y`, with `η ≤ 1/5` and `ε ≤ r`, then `‖x - y‖ ≤ max(ε,‖y‖)/2` and `max(r,‖y‖)/2 ≤ max(r,‖x‖)`. -/
theorem hte_cmp_rel {V : Type*} [NormedAddCommGroup V] (u x y : V) (r ε η : ℝ) (hε : ε ≤ r)
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / 5) (hx : ‖u - x‖ ≤ η * max ε ‖x‖) (hy : ‖u - y‖ ≤ η * max ε ‖y‖) :
    ‖x - y‖ ≤ max ε ‖y‖ / 2 ∧ max r ‖y‖ / 2 ≤ max r ‖x‖ := by
  have hD : ‖x - y‖ ≤ ‖u - x‖ + ‖u - y‖ := by
    have h := norm_sub_le (u - x) (u - y)
    have e : (u - x) - (u - y) = y - x := by abel
    rw [e, norm_sub_rev] at h
    exact h
  have hD0 : 0 ≤ ‖x - y‖ := norm_nonneg _
  have hM0 : 0 ≤ max ε ‖y‖ := le_trans (norm_nonneg _) (le_max_right _ _)
  have hm : max ε ‖y‖ ≤ max r ‖y‖ := max_le_max hε le_rfl
  have hxM : max ε ‖x‖ ≤ max ε ‖y‖ + ‖x - y‖ := by
    have h1 := norm_sub_norm_le x y
    apply max_le
    · linarith [le_max_left ε ‖y‖]
    · linarith [le_max_right ε ‖y‖]
  have h1 : ‖x - y‖ ≤ η * (max ε ‖y‖ + ‖x - y‖) + η * max ε ‖y‖ := by
    have h2 : η * max ε ‖x‖ ≤ η * (max ε ‖y‖ + ‖x - y‖) := mul_le_mul_of_nonneg_left hxM hη0
    linarith
  have hDM : 2 * ‖x - y‖ ≤ max ε ‖y‖ := by
    nlinarith [mul_nonneg hM0 (sub_nonneg.2 hη)]
  refine ⟨by linarith, ?_⟩
  have hyx : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
    have h := norm_sub_norm_le y x
    rw [norm_sub_rev y x] at h
    linarith
  have hmP : max r ‖y‖ ≤ max r ‖x‖ + ‖x - y‖ := by
    apply max_le
    · linarith [le_max_left r ‖x‖]
    · linarith [le_max_right r ‖x‖]
  linarith

/-- If two points are within `r/2`, the denominators `max(r,·)` are comparable within the factor `2`. -/
theorem hte_shift_cmp {V : Type*} [NormedAddCommGroup V] (x y : V) (r : ℝ) (hr : 0 < r)
    (h : ‖x - y‖ ≤ r / 2) : max r ‖y‖ / 2 ≤ max r ‖x‖ ∧ max r ‖x‖ / 2 ≤ max r ‖y‖ := by
  have h1 := norm_sub_norm_le y x
  have h2 := norm_sub_norm_le x y
  rw [norm_sub_rev y x] at h1
  have hP : r ≤ max r ‖x‖ := le_max_left _ _
  have hQ : r ≤ max r ‖y‖ := le_max_left _ _
  constructor
  · have : max r ‖y‖ ≤ max r ‖x‖ * 2 := by
      apply max_le
      · linarith [le_max_left r ‖x‖]
      · linarith [le_max_right r ‖x‖]
    linarith
  · have : max r ‖x‖ ≤ max r ‖y‖ * 2 := by
      apply max_le
      · linarith [le_max_left r ‖y‖]
      · linarith [le_max_right r ‖y‖]
    linarith

/-- A fixed power of `N` is at most `1/5` for all large `N`. -/
theorem hte_pow_small (c : ℝ) (hc : 0 < c) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N : ℝ) ^ (-c) ≤ 1 / 5 := by
  refine ⟨⌈(5 : ℝ) ^ (1 / c)⌉₊ + 1, fun N hN => ?_⟩
  have hN' : (5 : ℝ) ^ (1 / c) ≤ N := by
    have h1 : (5 : ℝ) ^ (1 / c) ≤ ⌈(5 : ℝ) ^ (1 / c)⌉₊ := Nat.le_ceil _
    have h2 : ((⌈(5 : ℝ) ^ (1 / c)⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
    push_cast at h2
    linarith
  have hpos : (0 : ℝ) < (5 : ℝ) ^ (1 / c) := by positivity
  have h3 : (5 : ℝ) ≤ (N : ℝ) ^ c := by
    have h := Real.rpow_le_rpow hpos.le hN' hc.le
    rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hc.ne', Real.rpow_one] at h
  rw [Real.rpow_neg (Nat.cast_nonneg N), one_div]
  exact inv_anti₀ (by norm_num) h3

/-- Monotonicity of the interval integral when only the bigger function is continuous (no integrability of the smaller one). -/
theorem hte_int_mono {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hg : ContinuousOn g (Icc a b))
    (hf0 : ∀ u ∈ Icc a b, 0 ≤ f u) (hfg : ∀ u ∈ Icc a b, f u ≤ g u) :
    ∫ u in a..b, f u ≤ ∫ u in a..b, g u := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  refine MeasureTheory.integral_mono_of_nonneg ?_ ?_ ?_
  · exact (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).2
      (Filter.Eventually.of_forall fun u hu => hf0 u (Ioc_subset_Icc_self hu))
  · exact (hg.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  · exact (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).2
      (Filter.Eventually.of_forall fun u hu => hfg u (Ioc_subset_Icc_self hu))

end S7

end ChaosF
