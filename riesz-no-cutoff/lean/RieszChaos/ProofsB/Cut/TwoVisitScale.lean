module

public import RieszChaos.ProofsB.Cut.TwoVisitMean

@[expose] public section
namespace RieszChaos.ProofsB

open scoped ENNReal

/-- The triangle gain for prediction offsets at least `20m`. -/
noncomputable def cut_twoVisitTriangle (row : ScalesRow) (N : ℕ) : ℝ :=
  let m := signm row N
  let b := signB row N
  let p := predictionP row
  let θ := predictionTheta row N b
  signH row N ^ 4 + (signRstar row N / m) ^ 2 +
    b ^ 2 * θ ^ (3 - 4 * p) / m ^ 2 + (b / m) ^ (3 / (1 + p))

theorem cut_twoVisit_normalization (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) :
    let h := signH row N
    let m := signm row N
    let b := signB row N
    let R := signRstar row N
    let d := (row.d : ℝ)
    let M := signM row N
    let D := cut_twoVisitTriangle row N
    ENNReal.ofReal (((N : ℝ) * m)⁻¹) * (ENNReal.ofReal C *
      ((N : ℝ≥0∞) ^ 4 * ENNReal.ofReal (K * h * R ^ (1 + d) * M ^ 2) +
       (N : ℝ≥0∞) ^ 3 * ENNReal.ofReal (K * h * R ^ (1 + d) * M * D))) =
      ENNReal.ofReal (C * K * ((N : ℝ) ^ 3 * h * m * R ^ (1 + d) * b ^ 4 +
        (N : ℝ) ^ 2 * h * R ^ (1 + d) * b ^ 2 * D)) := by
  dsimp only
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hm : 0 < signm row N := lengthScale_pos row.m hN
  have hh : 0 < signH row N := lengthScale_pos row.h hN
  have hb : 0 < signB row N := lengthScale_pos row.b hN
  have hr : 0 < signRstar row N := lengthScale_pos row.Rstar hN
  have hM : 0 ≤ signM row N := by unfold signM; positivity
  have hθ := predictionTheta_pos row hN hb
  have hD : 0 ≤ cut_twoVisitTriangle row N := by
    unfold cut_twoVisitTriangle
    positivity
  rw [show (N : ℝ≥0∞) = ENNReal.ofReal (N : ℝ) by simp,
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold signM
  field_simp

end RieszChaos.ProofsB
