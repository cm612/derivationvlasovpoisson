module

public import RieszChaos.ProofsB.Cut.TreeForceIntegral
public import RieszChaos.ProofsB.Cut.RepRowContraction

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set

set_option maxHeartbeats 500000 in
/-- Put the scaled primitive back into physical units, including the 1/N
of one force summand. Both trial paths use the same reference edge. -/
theorem cut_chart_force {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f) {s l : ℝ} {N : ℕ} (Z : Config N) (c k : Fin N)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hN : 1 ≤ N) (hs : s ∈ Icc 0 T) (hl : 0 < l) (hlh : l ≤ signH row N)
    (hQ : PredictionScaledForceDerivInput α χ row N l 1)
    (γ γ' : ℝ → Phase) {ε δ u : ℝ} (hu : u ∈ Icc 0 (signH row N))
    (hδ : 0 ≤ δ) (hε : signBPrime row N * ε * (predictionP row + 1) ≤ l / 2) :
    let b := signBPrime row N
    let h := signH row N
    let I := Icc (0:ℝ) h
    let p := fun t => scalePhase b h (independentRel flow.Φ s t (Z c) (Z k))
    let Q := fun z : Phase => predictionQ α χ row N l (position z) (velocity z)
    ContinuousOn γ I → ContinuousOn γ' I →
    (∀ t ∈ I, ‖scalePhase b h (γ t) - p t‖ ≤ ε) →
    (∀ t ∈ I, ‖scalePhase b h (γ' t) - p t‖ ≤ ε) →
    (∀ t ∈ I, ‖scalePhase b h (γ t) - scalePhase b h (γ' t)‖ ≤ δ) →
    ‖∫ t in (0:ℝ)..u, ((N:ℝ)⁻¹ • Q (γ t) - (N:ℝ)⁻¹ • Q (γ' t))‖ ≤
      (b / h) * (9 * (hQ.C 1) * predictionH row N l flow.Φ s c k Z * δ) := by
  intro b h I p Q hc hc' hp hp' hdif
  have hb : 0 < b := lengthScale_pos _ hN
  have hh : 0 < h := lengthScale_pos _ hN
  let M := fun t => predictionMScaled row N l b h (p t)
  have hM : M = fun t => predictionMAt row N l flow.Φ s t (Z c) (Z k) := by
    funext t
    exact predictionMScaled_scalePhase row N l b h hb.ne' hh.ne' _
  have hm : ContinuousOn M I := by
    rw [hM]
    exact continuousOn_predictionMAt_ind flow.characteristic hs (hs.1.trans hs.2)
      (signH_le_one'' row hrow hN) row N l hN hl _ _
  let F := scaledPredictionQ α χ row N l b h
  let D := fun t => F (scalePhase b h (γ t)) - F (scalePhase b h (γ' t))
  have he (t : ℝ) : D t = (h/b) • (Q (γ t) - Q (γ' t)) := by
    unfold D F
    rw [scaledPredictionQ_scalePhase hb.ne' hh.ne',scaledPredictionQ_scalePhase hb.ne' hh.ne',
      smul_sub]
    rfl
  have hdcont : ContinuousOn D (Icc 0 u) := by
    simp_rw [show D = _ from funext he]
    apply continuousOn_smul_const_fun
    exact ((continuousOn_predictionQ_comp (α := α) (row := row) (N := N) (lval := l) hχ hc).sub
      (continuousOn_predictionQ_comp hχ hc')).mono (Icc_subset_Icc_right hu.2)
  have hraw : ‖∫ t in (0:ℝ)..u, D t‖ ≤
      9 * (hQ.C 1) * h * (∫ t in (0:ℝ)..h, M t) * δ :=
    cut_tree_scaled_force_integral hχ hrow hd hN hl hlh hQ
      (p := p) (q := fun t => scalePhase b h (γ t))
      (q' := fun t => scalePhase b h (γ' t)) hu hδ hε hp hp' hdif hm hdcont
  have heq : (fun t => (N:ℝ)⁻¹ • Q (γ t) - (N:ℝ)⁻¹ • Q (γ' t)) =
      fun t => ((b/h)*(N:ℝ)⁻¹) • D t := by
    funext t
    rw [he,smul_smul,show b / h * (N:ℝ)⁻¹ * (h / b) = (N:ℝ)⁻¹ by field_simp,smul_sub]
  rw [heq,intervalIntegral.integral_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left hraw (by positivity)).trans_eq ?_
  rw [hM,predictionH]
  unfold h
  ring

end RieszChaos.ProofsB
