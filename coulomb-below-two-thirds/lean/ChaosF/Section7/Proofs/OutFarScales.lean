module

public import ChaosF.Setting.Scales

/-! # The radius of the centred exterior force row

At this radius the two Bernstein terms have the same scale.
-/

@[expose] public section

namespace ChaosF.Proofs

private lemma out_radius_rpow {N : ℕ} (hN : 2 ≤ N) :
    scD N * likelihoodScale N ^ (1 / 3 : ℝ) =
      (N : ℝ) ^ ((100315 * eta - 1) / 3) := by
  have hNpos : (0 : ℝ) < N := by
    exact_mod_cast (show 0 < N by omega)
  rw [scD, likelihoodScale, ← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos]
  congr 1
  ring

/-- The exterior radius cubed is the product of the charge and likelihood scales. -/
theorem out_cube {N : ℕ} (hN : 2 ≤ N) :
    (scD N * likelihoodScale N ^ (1 / 3 : ℝ)) ^ 3 =
      charge N * likelihoodScale N := by
  have hNpos : (0 : ℝ) < N := by
    exact_mod_cast (show 0 < N by omega)
  rw [out_radius_rpow hN, ← Real.rpow_mul_natCast hNpos.le, charge,
    ← Real.rpow_neg_one, likelihoodScale, ← Real.rpow_add hNpos]
  congr 1
  push_cast
  ring

/-- The exterior radius lies between the core radius and one, and dominates the charge. -/
theorem out_radius {β : ℝ} (hβ : BetaRange β) {N : ℕ} (hN : 2 ≤ N) :
    let r₀ := scD N * likelihoodScale N ^ (1 / 3 : ℝ)
    0 < coreRadius β N ∧ coreRadius β N ≤ r₀ ∧ r₀ ≤ 1 ∧ charge N ≤ r₀ := by
  have hNreal : (1 : ℝ) ≤ N := by
    exact_mod_cast (show 1 ≤ N by omega)
  dsimp only
  rw [out_radius_rpow hN, coreRadius, charge, ← Real.rpow_neg_one]
  refine ⟨Real.rpow_pos_of_pos (by linarith) _, ?_, ?_, ?_⟩
  · apply Real.rpow_le_rpow_of_exponent_le hNreal
    have hβlower := hβ.1
    norm_num [eta] at *
    linarith
  · exact Real.rpow_le_one_of_one_le_of_nonpos hNreal (by norm_num [eta])
  · exact Real.rpow_le_rpow_of_exponent_le hNreal (by norm_num [eta])

/-- The linear and square-root contributions to Bernstein's bound at the exterior radius. -/
theorem out_bernstein {N : ℕ} (hN : 2 ≤ N) :
    let r₀ := scD N * likelihoodScale N ^ (1 / 3 : ℝ)
    likelihoodScale N * charge N / r₀ ^ 2 = r₀ ∧
      Real.sqrt (likelihoodScale N * charge N / r₀) = r₀ := by
  let r₀ := scD N * likelihoodScale N ^ (1 / 3 : ℝ)
  have hNpos : (0 : ℝ) < N := by
    exact_mod_cast (show 0 < N by omega)
  have hr : 0 < r₀ := by
    dsimp only [r₀]
    rw [out_radius_rpow hN]
    exact Real.rpow_pos_of_pos hNpos _
  have hr3 : likelihoodScale N * charge N = r₀ ^ 3 := by
    rw [mul_comm, ← out_cube hN]
  change likelihoodScale N * charge N / r₀ ^ 2 = r₀ ∧
    Real.sqrt (likelihoodScale N * charge N / r₀) = r₀
  rw [hr3]
  constructor
  · exact (div_eq_iff (pow_ne_zero _ hr.ne')).mpr (by ring)
  · rw [show r₀ ^ 3 / r₀ = r₀ ^ 2 from (div_eq_iff hr.ne').mpr (by ring),
      Real.sqrt_sq hr.le]

end ChaosF.Proofs
