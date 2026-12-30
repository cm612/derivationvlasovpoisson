module

public import RieszChaos.ProofsB.Cut.TwoVisitScale

@[expose] public section

namespace RieszChaos.ProofsB

/-- The first block of a positive-remainder component has the required
power on either row, whether its retained seed is a tree or a triangle. -/
theorem cut_tree_remainder_seed_scales (row : ScalesRow) (hr : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N) :
    let A := signH row N * signRstar row N ^ (1+(row.d:ℝ))
    (N : ℝ)^3 * A * signM row N^2 +
      (N : ℝ)^2 * A * signM row N * cut_twoVisitTriangle row N ≤ 5 * (N : ℝ)^(-3/100:ℝ) := by
  intro A
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hp := zero_lt_one.trans_le h1
  let U := (N : ℝ)^(-3/100:ℝ)
  have hmono {e : ℝ} (he : e ≤ -3/100) : (N:ℝ)^e ≤ U :=
    Real.rpow_le_rpow_of_exponent_le h1 he
  have hm (x y : ℝ) : (N:ℝ)^x * (N:ℝ)^y = (N:ℝ)^(x+y) := (Real.rpow_add hp x y).symm
  have hd (x y : ℝ) : (N:ℝ)^x / (N:ℝ)^y = (N:ℝ)^(x-y) := (Real.rpow_sub hp x y).symm
  let B := (N:ℝ)^2 * A * signM row N
  have htree : (N:ℝ)^3 * A * signM row N ^ 2 ≤ U := by
    dsimp only [A,signM,signH,signRstar,signm,signB,lengthScale]
    simp only [← Real.rpow_natCast, ← Real.rpow_mul hp.le, hm]
    apply hmono
    rcases hr with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hH : B * signH row N ^ 4 ≤ U := by
    dsimp only [B,A,signM,signH,signRstar,signm,signB,lengthScale]
    simp only [← Real.rpow_natCast, ← Real.rpow_mul hp.le, hm]
    apply hmono
    rcases hr with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hR : B * (signRstar row N / signm row N)^2 ≤ U := by
    dsimp only [B,A,signM,signH,signRstar,signm,signB,lengthScale]
    simp only [← Real.rpow_natCast, ← Real.rpow_mul hp.le, hm, hd]
    apply hmono
    rcases hr with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hθ : B * (signB row N ^ 2 * predictionTheta row N (signB row N) ^ (3-4*predictionP row) /
      signm row N ^ 2) ≤ U := by
    dsimp only [B,A,signM,predictionTheta,signH,signRstar,signm,signB,lengthScale]
    simp only [← Real.rpow_natCast, ← Real.rpow_mul hp.le, hm, hd]
    apply hmono
    rcases hr with rfl | rfl <;> norm_num [predictionP,scalesRowSubcritical,scalesRowCoulomb]
  have hb : B * (signB row N / signm row N) ^ (3/(1+predictionP row)) ≤ U := by
    dsimp only [B,A,signM,signH,signRstar,signm,signB,lengthScale]
    simp only [← Real.rpow_natCast, ← Real.rpow_mul hp.le, hm, hd]
    apply hmono
    rcases hr with rfl | rfl <;> norm_num [predictionP,scalesRowSubcritical,scalesRowCoulomb]
  change _ + B * cut_twoVisitTriangle row N ≤ 5*U
  simp only [cut_twoVisitTriangle, mul_add]
  linarith only [htree,hH,hR,hθ,hb]

end RieszChaos.ProofsB
