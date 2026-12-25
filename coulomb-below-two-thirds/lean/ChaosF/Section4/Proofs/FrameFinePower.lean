module
public import ChaosF.Section4.Proofs.FrameStepPower

@[expose] public section
namespace ChaosF.Proofs

/-- Absorb any fixed multiplicity of current/suffix errors and the
aggregate omitted-label cost into one strict gain. -/
theorem frame_fine_two_power (A B c₁ c₂ : ℝ) (hA : 0≤A) (hB : 0≤B) (h₁ : 0<c₁) (h₂ : 0<c₂) :
    ∃ c : ℝ,0<c ∧ ∃ n₀ : ℕ,∀ N≥n₀,2≤N→
      A*(N:ℝ)^(-c₁)+B*(N:ℝ)^(-c₂)≤(N:ℝ)^(-c) := by
  let c := min c₁ c₂/2
  have hc : 0<c := half_pos (lt_min h₁ h₂)
  have hc₁ : 2*c≤c₁ := by unfold c; linarith [min_le_left c₁ c₂]
  have hc₂ : 2*c≤c₂ := by unfold c; linarith [min_le_right c₁ c₂]
  let D := max 1 (A+B)
  have hD : 0<D := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨n₀,hn₀⟩ := exists_nat_ge (D^(1/c))
  refine ⟨c,hc,n₀,?_⟩
  intro N hN h2
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hD' : D≤(N:ℝ)^c := by
    have h := Real.rpow_le_rpow (by positivity : 0≤D^(1/c))
      (hn₀.trans (show (n₀:ℝ)≤(N:ℝ) by exact_mod_cast hN)) hc.le
    rwa [←Real.rpow_mul hD.le,one_div,inv_mul_cancel₀ hc.ne',Real.rpow_one] at h
  have hp₁ : (N:ℝ)^(-c₁)≤(N:ℝ)^(-(2*c)) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hp₂ : (N:ℝ)^(-c₂)≤(N:ℝ)^(-(2*c)) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  calc
    _ ≤ (A+B)*(N:ℝ)^(-(2*c)) := by linarith [mul_le_mul_of_nonneg_left hp₁ hA,mul_le_mul_of_nonneg_left hp₂ hB]
    _ ≤ D*(N:ℝ)^(-(2*c)) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    _ ≤ (N:ℝ)^c*(N:ℝ)^(-(2*c)) := mul_le_mul_of_nonneg_right hD' (by positivity)
    _ = _ := by rw [←Real.rpow_add hn]; congr 1; ring
end ChaosF.Proofs
