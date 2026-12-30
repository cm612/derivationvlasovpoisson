module

public import RieszChaos.Estimates.SignDefsPart1

@[expose] public section

namespace RieszChaos.ProofsB

/-- The incident seed, the repeated prediction, and the three possible
costs of extending a selected forest, evaluated at the exact row powers. -/
theorem cut_tree_moment_scales (row : ScalesRow) (hr : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N) :
    let d : ℝ := row.d
    let A := signH row N * signRstar row N ^ (1+d)
    (N : ℝ) * A ^ 2 ≤ (N : ℝ) ^ (-6/100 : ℝ) ∧
    signH row N * signRstar row N ^ (2*d) ≤ (N : ℝ) ^ (-6/100 : ℝ) ∧
    A ≤ (N : ℝ) ^ (-3/100 : ℝ) ∧
    signA row N ^ (-1+d) / N ≤ (N : ℝ) ^ (-3/100 : ℝ) ∧
    (N : ℝ) * signM row N ≤ 1 := by
  intro d A
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : 0 < (N : ℝ) := zero_lt_one.trans_le hn
  have mulP (x y : ℝ) : (N : ℝ)^x * (N : ℝ)^y = (N : ℝ)^(x+y) :=
    (Real.rpow_add hp _ _).symm
  have divP (x : ℝ) : (N : ℝ)^x / N = (N : ℝ)^(x-1) := by
    rw [Real.rpow_sub hp,Real.rpow_one]
  have mulN (x : ℝ) : (N : ℝ) * (N : ℝ)^x = (N : ℝ)^(1+x) := by
    rw [Real.rpow_add hp,Real.rpow_one]
  unfold A signH signRstar signA signM signm signB lengthScale
  simp only [← Real.rpow_mul hp.le, ← Real.rpow_mul_natCast hp.le, mulP, divP, mulN]
  refine ⟨Real.rpow_le_rpow_of_exponent_le hn ?_, Real.rpow_le_rpow_of_exponent_le hn ?_,
    Real.rpow_le_rpow_of_exponent_le hn ?_, Real.rpow_le_rpow_of_exponent_le hn ?_, ?_⟩
  · rcases hr with rfl | rfl <;> norm_num [d,scalesRowSubcritical,scalesRowCoulomb]
  · rcases hr with rfl | rfl <;> norm_num [d,scalesRowSubcritical,scalesRowCoulomb]
  · rcases hr with rfl | rfl <;> norm_num [d,scalesRowSubcritical,scalesRowCoulomb]
  · rcases hr with rfl | rfl <;> norm_num [d,scalesRowSubcritical,scalesRowCoulomb]
  · apply Real.rpow_le_one_of_one_le_of_nonpos hn
    rcases hr with rfl | rfl <;> norm_num [scalesRowSubcritical,scalesRowCoulomb]

end RieszChaos.ProofsB
