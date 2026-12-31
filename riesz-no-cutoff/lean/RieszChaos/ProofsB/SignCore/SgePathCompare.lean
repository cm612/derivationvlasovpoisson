module

public import RieszChaos.ProofsB.SignCore.SgePathScale
public import RieszChaos.ProofsB.S5.S5Majorant

@[expose] public section

namespace RieszChaos.ProofsB

set_option maxHeartbeats 400000 in
/-- The geometric input for one link of the path recursion. It only compares the
current pair to the independent pair in the original scaled coordinates. -/
theorem sge_path_compare (e : SgePathStep) (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) {N : ℕ} (hN : 1 ≤ N)
    {Φ : ℝ → ℝ → Phase → Phase} {s t : ℝ} {z w y : Phase} {ε : ℝ}
    (hz : ‖y - scalePhase (signBPrime row N) (signH row N) (independentRel Φ s t z w)‖ ≤ ε)
    (hε : signBPrime row N * ε * (predictionP row + 1) ≤ e.radius row N / 2) :
    predictionMScaled row N (e.radius row N) (signBPrime row N) (signH row N) y ≤
      9 * predictionMAt row N (e.radius row N) Φ s t z w := by
  have hb := signBPrime_pos' row hN
  have hh := signH_pos' row hN
  have hl : 0 < e.radius row N := by
    cases e <;> first | exact signB_pos' row hN | exact hb
  have hle := signBPrime_le_signB_le_signH row hrow hN
  have hlh : e.radius row N ≤ signH row N := by
    cases e <;> first | exact hle.2 | exact hle.1.trans hle.2
  refine (predictionMScaled_le_of_close row hd hrow hN hl hlh hz hε).trans_eq ?_
  congr 1
  unfold predictionMScaled predictionMAt
  let v := independentRel Φ s t z w
  change predictionM row N (e.radius row N)
      (position (unscalePhase (signBPrime row N) (signH row N)
        (scalePhase (signBPrime row N) (signH row N) v)))
      (velocity (unscalePhase (signBPrime row N) (signH row N)
        (scalePhase (signBPrime row N) (signH row N) v))) =
    predictionM row N (e.radius row N) (position v) (velocity v)
  rw [unscalePhase_scalePhase hb.ne' hh.ne']

#print axioms sge_path_compare

end RieszChaos.ProofsB
