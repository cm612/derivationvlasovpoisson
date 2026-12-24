module

public import RepulsiveChaos.Step.Exterior.Cover
public import RepulsiveChaos.Likelihood.Stop
public import RepulsiveChaos.Setting.Law

@[expose] public section

namespace RepulsiveChaos

open MeasureTheory

lemma spacingD_cube {N : ℕ} (hN : 0 < N) : spacingD N ^ 3 = (N : ℝ)⁻¹ := by
  unfold spacingD
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num
  rw [Real.rpow_neg_one]

lemma spacingD_pos {N : ℕ} (hN : 0 < N) : 0 < spacingD N := by
  unfold spacingD
  exact Real.rpow_pos_of_pos (by exact_mod_cast hN) _

end RepulsiveChaos
