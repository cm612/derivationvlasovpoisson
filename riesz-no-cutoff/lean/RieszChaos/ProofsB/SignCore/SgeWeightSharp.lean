module

public import RieszChaos.ProofsB.SignCore.SgeWeightMajorant
public import RieszChaos.ProofsB.SignCore.SgeWeightFlow
public import RieszChaos.ProofsB.S5.S5Independent

/-! # A small relative change in the integrated row majorant -/

@[expose] public section

open MeasureTheory Set

namespace RieszChaos.ProofsB

theorem sge_link_H_sharp {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SgcPath α T f) (flow : IndependentVlasovFlow α T f)
    (row : ScalesRow) (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {s : ℝ} (hs : s ∈ Icc 0 T) {l : ℝ} (hl : IsS2Radius row N l)
    (Z W : Config N) (i j : Fin N) {ε : ℝ}
    (hε : ε * (predictionP row + 1) ≤ 1 / 9)
    (hclose : ∀ u ∈ Icc 0 (signH row N),
      ‖scalePhase (signBPrime row N) (signH row N) (independentRel flow.Φ s u (W i) (W j)) -
        scalePhase (signBPrime row N) (signH row N) (independentRel flow.Φ s u (Z i) (Z j))‖ ≤ ε) :
    predictionH row N l flow.Φ s i j W ≤ (3 / 2) * predictionH row N l flow.Φ s i j Z := by
  have hb := signBPrime_pos' row hN
  have hh := signH_pos' row hN
  have hsc := signBPrime_le_signB_le_signH row hrow hN
  have hhle := signH_le_one'' row hrow hN
  have hlp : 0 < l := hl.elim (fun e => e.symm ▸ signB_pos' row hN) (fun e => e.symm ▸ hb)
  have hlb : signBPrime row N ≤ l := hl.elim (fun e => e.symm ▸ hsc.1) (fun e => e.symm ▸ le_rfl)
  have hlh : l ≤ signH row N := hl.elim (fun e => e.symm ▸ hsc.2)
    (fun e => e.symm ▸ hsc.1.trans hsc.2)
  have hd : (row.d : ℝ) < 1 := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hε' : signBPrime row N * ε * (predictionP row + 1) ≤ l / 9 := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hε hb.le).trans (by linarith)
  have hi (V : Config N) : IntervalIntegrable
      (fun u => predictionMAt row N l flow.Φ s u (V i) (V j)) volume 0 (signH row N) := by
    exact (continuousOn_predictionMAt_ind flow.characteristic hs hf.hT.le hhle row N l hN hlp
      (V i) (V j)).intervalIntegrable_of_Icc hh.le
  have hpoint := fun u hu => sge_MScaled_le_close row hd hrow hN hlp hlh (hclose u hu) hε'
  have hint := intervalIntegral.integral_mono_on hh.le (hi W) ((hi Z).const_mul (3 / 2))
    (fun u hu => by
      simpa only [predictionMScaled_scalePhase row N l (signBPrime row N) (signH row N)
        hb.ne' hh.ne', predictionMAt, position, velocity] using hpoint u hu)
  rw [intervalIntegral.integral_const_mul] at hint
  unfold predictionH
  exact (mul_le_mul_of_nonneg_left hint (div_nonneg hh.le (Nat.cast_nonneg _))).trans_eq (by ring)

#print axioms sge_link_H_sharp

end RieszChaos.ProofsB
