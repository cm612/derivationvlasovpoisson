module

public import RieszChaos.ProofsB.S4.S4Step
public import RieszChaos.ProofsB.S4.S4Majorant

/-!
# `eq:links` on the good-event neighbourhood

Combines the neighbourhood persistence `majorantComparable_of_close` with
`prediction_eq_links_step`: in the scaled neighbourhood of the independent
relative path (closeness `≤ δ`, δ produced by the Lipschitz bound of
`predictionRadius`) the `eq:links` constant `K_M` can be taken to be `9`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff

namespace RieszChaos

theorem prediction_eq_links_step_of_scaled_close
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {lval : ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {j : ℕ} (hj : 1 ≤ j)
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N)
    (hlval : lval = signB row N ∨ lval = signBPrime row N)
    (hlh : lval ≤ signH row N)
    {γ₁ γ₂ : ℝ → Phase → Phase}
    (hQ : PredictionScaledForceDerivInput α χ row N lval j)
    (h₁ : ScaledPathDerivInput (signBPrime row N) (signH row N) lval γ₁ j)
    (h₂ : ScaledPathDerivInput (signBPrime row N) (signH row N) lval γ₂ j)
    {s u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
    (w₀ : Phase × Phase)
    (hMcont : ContinuousOn
      (fun r : ℝ => predictionMAt row N lval Φ s r
        (unscalePhase (signBPrime row N) (signH row N) w₀.1)
        (unscalePhase (signBPrime row N) (signH row N) w₀.2))
      (Set.Icc (0 : ℝ) (signH row N)))
    (hQsmooth : ContDiff ℝ (j : ℕ∞)
      (fun q : Phase =>
        scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N) q))
    (hQmeas : ∀ i, i ≤ j → ∀ w : Phase × Phase,
      ContinuousOn (fun r : ℝ =>
        iteratedFDeriv ℝ i
          (fun w' : Phase × Phase =>
            scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N)
              (scaledRelativePath (signBPrime row N) (signH row N) γ₁ γ₂ r w')) w)
        (Set.Icc (0 : ℝ) (signH row N)))
    (hVcontDiff : ∀ r ∈ Set.Icc (0 : ℝ) u, ContDiff ℝ (j : ℕ∞)
      (fun w : Phase × Phase =>
        scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
          γ₁ γ₂ r w))
    (hVmeas : ∀ i, i ≤ j → ∀ w : Phase × Phase,
      ContinuousOn (fun r : ℝ =>
        iteratedFDeriv ℝ i
          (fun w' : Phase × Phase =>
            scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
              γ₁ γ₂ r w') w)
        (Set.Icc (0 : ℝ) u)) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (_hclose : ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
        ‖scaledRelativePath (signBPrime row N) (signH row N) γ₁ γ₂ r w₀ -
          scaledRelativePath (signBPrime row N) (signH row N)
            (fun r z => independentPath Φ s r z)
            (fun r z => independentPath Φ s r z) r w₀‖ ≤ δ),
        ‖iteratedFDeriv ℝ j
            (fun w : Phase × Phase =>
              scaledSummandUpdate α χ row N lval (signBPrime row N) (signH row N)
                γ₁ γ₂ u w) w₀‖ ≤
          9 * predictionLinkConstant hQ h₁ h₂ *
            (signBPrime row N / lval) ^ (j - 1) *
            predictionHAt row N lval Φ s
              (unscalePhase (signBPrime row N) (signH row N) w₀.1)
              (unscalePhase (signBPrime row N) (signH row N) w₀.2) := by
  have hlpos : 0 < lval := by
    rcases hlval with hv | hv <;> rw [hv]
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  have hbsmall : signBPrime row N ≤ lval := by
    rcases hlval with hv | hv
    · rw [hv]; exact (signBPrime_le_signB_le_signH row hrow hN).1
    · rw [hv]
  obtain ⟨δ, hδpos, hδcomp⟩ := majorantComparable_of_close (α := α) (T := T) (f := f)
    (lval := lval) hd hrow hN
    hlpos hlh hbsmall
  refine ⟨δ, hδpos, ?_⟩
  intro hclose
  have hMcomp : MajorantComparable row N lval (signBPrime row N) (signH row N) 9
      Φ γ₁ γ₂ s w₀ := hδcomp γ₁ γ₂ s w₀ hclose
  exact prediction_eq_links_step (T := T) (f := f) hj hα hχ hrow hd hN hlval hlh hQ h₁ h₂
    (K_M := 9) (by norm_num) hu w₀ hMcomp hMcont hQsmooth hQmeas hVcontDiff hVmeas

end RieszChaos
