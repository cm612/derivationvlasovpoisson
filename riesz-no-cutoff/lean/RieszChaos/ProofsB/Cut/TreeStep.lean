module

public import RieszChaos.ProofsB.Cut.ChartStep

@[expose] public section

namespace RieszChaos.ProofsB

open Set

/-- One step of a two-configuration comparison. Both path arrays may vary
in their background coordinates. -/
theorem cut_tree_array_step {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f) {s : ℝ} {N : ℕ} {Z W : Config N}
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hd : (row.d:ℝ) < 1)
    (hN : 1 ≤ N) (hs : s ∈ Icc 0 T) (hgood : PredictionGoodRow 1 α T f χ row flow s N Z)
    (a a' c : Fin N) (j : Fin 2)
    (hQ : PredictionScaledForceDerivInput α χ row N (predictionRadii row N j) 1)
    (hv : velocity (Z c) = velocity (W c))
    (P P' : ℝ → Phase) (B B' : Fin N → ℝ → Phase)
    {ε δ u : ℝ} (hu : u ∈ Icc 0 (signH row N)) (hδ : 0 ≤ δ)
    (hε : signBPrime row N * ε * (predictionP row + 1) ≤ predictionRadii row N j / 2) :
    let b := signBPrime row N
    let h := signH row N
    let I := Icc 0 h
    let S := predictionOmitIndex c a a'
    let p := fun k t => scalePhase b h (independentRel flow.Φ s t (Z c) (Z k))
    let Q := fun z : Phase => predictionQ α χ row N (predictionRadii row N j) (position z) (velocity z)
    let γ := fun k t => P t - B k t
    let γ' := fun k t => P' t - B' k t
    ContinuousOn P I → ContinuousOn P' I → (∀ k ∈ S, ContinuousOn (B k) I) →
    (∀ k ∈ S, ContinuousOn (B' k) I) →
    (∀ k ∈ S, ∀ t ∈ I, ‖scalePhase b h (γ k t) - p k t‖ ≤ ε) →
    (∀ k ∈ S, ∀ t ∈ I, ‖scalePhase b h (γ' k t) - p k t‖ ≤ ε) →
    (∀ k ∈ S, ∀ t ∈ I, ‖scalePhase b h (γ k t) - scalePhase b h (γ' k t)‖ ≤ δ) →
    ‖scalePhase b h
      (integralUpdate (fun r => (N:ℝ)⁻¹ • ∑ k ∈ S, Q (γ k r)) (Z c) u -
       integralUpdate (fun r => (N:ℝ)⁻¹ • ∑ k ∈ S, Q (γ' k r)) (W c) u - (Z c - W c))‖ ≤
      9 * (hQ.C 1) * predictionTarget row N j * δ := by
  intro b h I S p Q γ γ' hP hP' hB hB' hp hp' hdist
  have H := cut_chart_update flow hχ hrow hd hN hs hgood j hQ c a a' (Z c) γ γ' hu hδ hε
    (fun k hk => hP.sub (hB k hk)) (fun k hk => hP'.sub (hB' k hk)) hp hp' hdist
  rw [← sub_add_eq_sub_sub,
    ← show ∀ R : ℝ → Pos,
      integralUpdate R (Z c) u = integralUpdate R (W c) u + (Z c - W c) from fun R => by
      rw [← cut_chart_initial R (Z c) (W c) u hv, add_sub_cancel]]
  exact H

end RieszChaos.ProofsB
