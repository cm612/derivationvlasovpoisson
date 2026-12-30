module

public import RieszChaos.ProofsB.Cut.ForestPairTail

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

noncomputable def cut_forest_coeff (A : ℝ≥0∞) (m : ℕ) : ℝ≥0∞ :=
  ((2 * 4^m : ℝ≥0∞) ^ Module.finrank ℝ (Fin m → Pos)) * A^m

theorem cut_forest_pair_budget (r : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    {A : ℝ≥0∞} (hA : A ≠ ⊤) (q m : ℕ) (hm : m ≤ 4) {η : ℝ} (hη : 0 < η)
    (u : ℝ) :
    ((2 * 4^m : ℝ≥0∞) ^ Module.finrank ℝ (Fin m → Pos)) *
      (A * ENNReal.ofReal ((N:ℝ)^(η/4)))^m *
      (cut_forest_rate r N (some u))^2 * (cut_forest_rate r N none)^q ≤
    ENNReal.ofReal ((cut_forest_coeff A m).toReal * (N:ℝ)^η *
      ((N:ℝ)^(-cut_forest_pair_power r q))) := by
  have h1 : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have h0 : 0 < (N:ℝ) := zero_lt_one.trans_le h1
  have hR := signRstar_pos r hN
  have hM : 0 ≤ signM r N := by
    have := signm_pos r hN
    unfold signM
    positivity
  have he : ((N:ℝ)^(η/4))^m ≤ (N:ℝ)^η := by
    rw [← Real.rpow_mul_natCast h0.le]
    have hm' : (m:ℝ) ≤ 4 := by exact_mod_cast hm
    exact Real.rpow_le_rpow_of_exponent_le h1 (by nlinarith)
  have hr : signRstar r N ^ (2 + 2 * (r.d:ℝ)) = (signRstar r N ^ (1 + (r.d:ℝ)))^2 := by
    rw [← Real.rpow_mul_natCast hR.le]
    congr 1
    push_cast
    ring
  have hf : cut_forest_coeff A m ≠ ⊤ := by unfold cut_forest_coeff; finiteness
  rw [cut_forest_pair_power_eq r hN,hr,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hf,
    ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_pow hM]
  rw [mul_pow A,← ENNReal.ofReal_pow (by positivity : 0 ≤ (N:ℝ)^(η/4))]
  refine le_trans ?_ (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal he)) le_rfl)
  simp only [cut_forest_coeff,cut_forest_rate,mul_assoc]
  exact le_rfl

end RieszChaos.ProofsB
