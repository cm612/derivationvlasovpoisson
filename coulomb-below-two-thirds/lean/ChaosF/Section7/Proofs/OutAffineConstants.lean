module

public import ChaosF.Section7.Proofs.OutAffineSplit

@[expose] public section

namespace ChaosF.Proofs

/-- Uniform constants for the affine cover over all subsystem sizes up to `n`. -/
theorem out_affine_constants (n : ℕ) {CK C₀ C c : ℝ} (hK : 0 < CK) (h₀ : 0 < C₀)
    (hC : 0 < C) (hc : 0 < c) :
    ∃ C' c' : ℝ, 0 < C' ∧ 0 < c' ∧ ∀ k : ℕ, k ≤ n →
      C ≤ C' ∧ 6 * (4 * ((k : ℝ) + C₀ + 1)) ≤ C' ∧
        1 + 12 * (out_affine_steps k : ℝ) * C ≤ C' ∧
        c' ≤ c ∧ ((k : ℝ) ^ 2 * CK) * c' ≤ 1 := by
  let U (k : ℕ) : ℝ := 6 * (4 * ((k : ℝ) + C₀ + 1))
  let V (k : ℕ) : ℝ := 1 + 12 * (out_affine_steps k : ℝ) * C
  let C' := C + ∑ k ∈ Finset.range (n + 1), (U k + V k)
  let D := 1 + (n : ℝ) ^ 2 * CK
  let c' := min c (1 / D)
  have hU (k : ℕ) : 0 ≤ U k := by unfold U; positivity
  have hV (k : ℕ) : 0 ≤ V k := by unfold V; positivity
  have hsum : 0 ≤ ∑ k ∈ Finset.range (n + 1), (U k + V k) :=
    Finset.sum_nonneg fun k _ => add_nonneg (hU k) (hV k)
  have hCC : C ≤ C' := le_add_of_nonneg_right hsum
  have hD : 0 < D := by unfold D; positivity
  have hc' : 0 < c' := lt_min hc (one_div_pos.mpr hD)
  refine ⟨C', c', hC.trans_le hCC, hc', fun k hk => ?_⟩
  have hk' : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  have hkC : U k + V k ≤ C' :=
    (Finset.single_le_sum (fun j _ => add_nonneg (hU j) (hV j)) hk').trans
      (le_add_of_nonneg_left hC.le)
  have hkD : (k : ℝ) ^ 2 * CK ≤ D := by
    have hk₀ : (k : ℝ) ≤ n := by exact_mod_cast hk
    have hmono := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg k) hk₀ 2) hK.le
    exact hmono.trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨hCC, (le_add_of_nonneg_right (hV k)).trans hkC,
    (le_add_of_nonneg_left (hU k)).trans hkC, min_le_left _ _, ?_⟩
  calc
    _ ≤ D * c' := mul_le_mul_of_nonneg_right hkD hc'.le
    _ ≤ D * (1 / D) := mul_le_mul_of_nonneg_left (min_le_right _ _) hD.le
    _ = _ := mul_one_div_cancel hD.ne'

end ChaosF.Proofs
