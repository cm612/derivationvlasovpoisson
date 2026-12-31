module

public import RieszChaos.ProofsB.Cut.TreeStep
public import RieszChaos.ProofsB.S5.S5Background

/-! # Tested path contraction with the background held fixed -/

@[expose] public section

open Set

namespace RieszChaos.ProofsB

set_option maxHeartbeats 500000 in
theorem sge_det_path_step {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f) {s : ℝ} {N : ℕ} {Z : Config N}
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hN : 1 ≤ N) (hs : s ∈ Icc 0 T) (hgood : PredictionGoodRow 1 α T f χ row flow s N Z)
    (n : ℕ) (i j : Fin N) (hij : i ≠ j)
    (hQ : PredictionScaledForceDerivInput α χ row N (signB row N) 1)
    {ε : ℝ} (hε : signBPrime row N * ε * (predictionP row + 1) ≤ signB row N / 2) :
    let b := signBPrime row N
    let h := signH row N
    let P := fun t q => testedPath α χ row flow.Φ n s N i j j t q Z
    let B := fun k q => backgroundPath α χ row flow.Φ n s N i j n k q Z
    let I := fun k q => independentPath flow.Φ s q (Z k)
    (∀ t, ContinuousOn (P t) (Icc 0 h)) →
    (∀ k, ContinuousOn (B k) (Icc 0 h)) →
    (∀ t k, ∀ q ∈ Icc 0 h, ‖scalePhase b h (P t q - B k q) -
      scalePhase b h (I j q - I k q)‖ ≤ ε) →
    ∀ (t : ℕ) {d : ℝ}, 0 ≤ d →
      (∀ q ∈ Icc 0 h, ‖scalePhase b h (P (t + 1) q - P t q)‖ ≤ d) →
      ∀ q ∈ Icc 0 h,
      ‖scalePhase b h (P (t + 2) q - P (t + 1) q)‖ ≤
        9 * hQ.C 1 * predictionTarget row N 0 * d := by
  intro b h P B I hP hB hclose t d hd₀ hprev q hq
  have hS : predictionOmitIndex j i i = predictionIndexSet i j :=
    predictionOmitIndex_self_eq_predictionIndexSet (Or.inr rfl) (Or.inl rfl) hij.symm
  have hstep := cut_tree_array_step (Z := Z) (W := Z) flow hχ hrow hd hN hs hgood i i j 0
    (show PredictionScaledForceDerivInput α χ row N (predictionRadii row N 0) 1 from hQ)
    rfl (P (t + 1)) (P t) B B hq hd₀
    (by simpa only [predictionRadii_zero] using hε)
    (hP (t + 1)) (hP t) (fun k _ => hB k) (fun k _ => hB k)
    (fun k _ r hr => hclose (t + 1) k r hr) (fun k _ r hr => hclose t k r hr)
    (fun k _ r hr => by
      rw [← scalePhase_sub, sub_sub_sub_cancel_right]
      exact hprev r hr)
  dsimp only at hstep
  rw [hS] at hstep
  unfold P
  rw [show t + 2 = t + 1 + 1 by omega, testedPath_succ_eq, testedPath_succ_eq]
  simpa only [sub_self, sub_zero, predictionRadii_zero, b, h, P, B] using hstep

theorem sge_det_good_row {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f) {s : ℝ} {N : ℕ} {Z : Config N}
    (hN : 1 ≤ N) (hg : PredictionGoodRow 1 α T f χ row flow s N Z)
    {i j : Fin N} (hij : i ≠ j) :
    (∑ k ∈ predictionIndexSet i j, predictionHAt row N (signB row N) flow.Φ s (Z j) (Z k)) ≤
      predictionTarget row N 0 := by
  have h := hg 0 j i i 0 ⟨le_rfl, (signH_pos'' row hN).le⟩
  have hnonneg : 0 ≤ (signH row N / signB row N) *
      ‖predictionForceProcess α T χ f row flow s N (signB row N) j i i 0 Z‖ :=
    mul_nonneg (div_nonneg (signH_pos'' row hN).le (signB_pos' row hN).le) (norm_nonneg _)
  have hbound : predictionHSum row N (signB row N) flow.Φ s j i i Z ≤
      predictionTarget row N 0 := by
    have h' := le_trans (le_add_of_nonneg_right hnonneg) h
    simpa only [one_mul, predictionRadii_zero] using h'
  rw [predictionHSum,
    predictionOmitIndex_self_eq_predictionIndexSet (Or.inr rfl) (Or.inl rfl) hij.symm] at hbound
  exact hbound

#print axioms sge_det_path_step
#print axioms sge_det_good_row

end RieszChaos.ProofsB
