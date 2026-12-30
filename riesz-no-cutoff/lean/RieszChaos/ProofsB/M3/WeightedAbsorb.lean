module

public import RieszChaos.Estimates.MidScaleShell

/-! # Absorption of the weighted estimate's radius loss -/

@[expose] public section
namespace RieszChaos.ProofsB

open Filter

/-- A single exponent absorbs the radius loss uniformly in the shell parameter. -/
theorem mthree_weighted_absorb {K : Set ℝ} {sc : ℝ → MidScales}
    (scData : ShellMidScaleData K sc) {η : ℝ} (hη : 0 < η) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      ∀ᶠ N : ℕ in atTop, ∀ z ∈ K, ((sc z).r N) ^ (-θ) ≤ (N : ℝ) ^ η := by
  obtain ⟨C, hC⟩ := scData.uniform_power_lower
  let A := max C 1
  have hA : 0 < A := zero_lt_one.trans_le (le_max_right C 1)
  let θ := min (η / A) (1 / 2)
  have hθ : 0 < θ := lt_min (div_pos hη hA) (by norm_num)
  have hAθ : A * θ ≤ η := by
    have hle : θ ≤ η / A := min_le_left _ _
    have := (le_div_iff₀ hA).mp hle
    rwa [mul_comm] at this
  refine ⟨θ, hθ, (min_le_right _ _ : θ ≤ 1 / 2).trans_lt (by norm_num), ?_⟩
  filter_upwards [hC, eventually_ge_atTop 1] with N hN hN1
  intro z hz
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < N := zero_lt_one.trans_le hN1r
  have hlow : (N : ℝ) ^ (-A) ≤ (sc z).r N := by
    exact (Real.rpow_le_rpow_of_exponent_le hN1r (neg_le_neg (le_max_left C 1))).trans
      (hN z hz).1
  calc
    _ ≤ ((N : ℝ) ^ (-A)) ^ (-θ) :=
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hNpos _) hlow (neg_nonpos.mpr hθ.le)
    _ = (N : ℝ) ^ (A * θ) := by rw [← Real.rpow_mul hNpos.le, neg_mul_neg]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1r hAθ

end RieszChaos.ProofsB
