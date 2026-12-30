module

public import RieszChaos.ProofsB.S5.S5Majorant

@[expose] public section

namespace RieszChaos.ProofsB

open Set Metric

/-- The first-order force majorant controls the difference between any two
actual scaled pair states in the same comparison neighbourhood. The bound
uses their mutual separation, even when both differ from the reference. -/
theorem cut_tree_scaled_force_lipschitz
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {l : ℝ}
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) (hN : 1 ≤ N) (hl : 0 < l) (hlh : l ≤ signH row N)
    (hQ : PredictionScaledForceDerivInput α χ row N l 1)
    {p q q' : Phase} {ε : ℝ} (hε : signBPrime row N * ε * (predictionP row + 1) ≤ l / 2)
    (hq : ‖q - p‖ ≤ ε) (hq' : ‖q' - p‖ ≤ ε) :
    let F := scaledPredictionQ α χ row N l (signBPrime row N) (signH row N)
    ‖F q - F q'‖ ≤ 9 * (hQ.C 1) * signH row N *
      predictionMScaled row N l (signBPrime row N) (signH row N) p * ‖q - q'‖ := by
  intro F
  let b := signBPrime row N
  let h := signH row N
  have hQcd : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : Pos × Pos => predictionQ α χ row N l z.1 z.2) :=
    contDiff_predictionQ' hχ row hN hl
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun z : Phase => (b • z.1, (b / h : ℝ) • z.2)) := by fun_prop
  have hFcd : ContDiff ℝ (⊤ : ℕ∞) F := (hQcd.comp hlin).const_smul (h / b)
  have hFdiff : ∀ x : Phase, DifferentiableAt ℝ F x := hFcd.differentiable (by simp)
  have hball (x : Phase) (hx : x ∈ closedBall p ε) :
      ‖fderiv ℝ F x‖ ≤ 9 * (hQ.C 1) * h * predictionMScaled row N l b h p := by
    have hx' : ‖x - p‖ ≤ ε := by simpa [mem_closedBall, dist_eq_norm] using hx
    have hMx := predictionMScaled_le_of_close row hd hrow hN hl hlh hx' hε
    have hiter := hQ.deriv 1 le_rfl le_rfl x
    rw [norm_iteratedFDeriv_one] at hiter
    simp only [Nat.sub_self, pow_zero, mul_one] at hiter
    have hc := hQ.C_nonneg 1
    have hh : 0 ≤ h := (signH_pos'' row hN).le
    calc
      _ ≤ hQ.C 1 * h * predictionMScaled row N l b h x := hiter
      _ ≤ hQ.C 1 * h * (9 * predictionMScaled row N l b h p) := by gcongr
      _ = _ := by ring
  exact (convex_closedBall p ε).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hFdiff x) hball (by simpa [mem_closedBall, dist_eq_norm] using hq')
    (by simpa [mem_closedBall, dist_eq_norm] using hq)

end RieszChaos.ProofsB
