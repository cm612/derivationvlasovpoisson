module

public import RieszChaos.ProofsB.S5.Base.S5Neighbourhood
public import RieszChaos.ProofsB.S3.GoodBounds

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos

/-- Uniform majorant bound for `H(z₁,z₂)`: since `M^l ≤ 1 + l^{-3+d}`
globally, `H ≤ (h/N) * h * (1 + l^{-3+d})` for every pair of phases. -/
lemma predictionHAt_le_uniform
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) (hhle : signH row N ≤ 1)
    {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N)
    (z₁ z₂ : Phase) :
    predictionHAt row N lval Φ s z₁ z₂ ≤
      (signH row N / (N : ℝ)) *
        (signH row N * (1 + lval ^ (-3 + (row.d : ℝ)))) := by
  have hhpos : 0 < signH row N := signH_pos'' row hN
  have hMle : ∀ u : ℝ, predictionM row N lval
      (position (independentRel Φ s u z₁ z₂))
      (velocity (independentRel Φ s u z₁ z₂)) ≤
      1 + lval ^ (-3 + (row.d : ℝ)) := fun u =>
    predictionM_le row hrow hN hl hlh _ _
  have hcontM := continuousOn_predictionMAt_all hΦ hs hT hhle row N lval hN hl z₁ z₂
  have hcont : ContinuousOn (fun u : ℝ =>
      predictionM row N lval
        (position (independentRel Φ s u z₁ z₂))
        (velocity (independentRel Φ s u z₁ z₂)))
      (Set.Icc (0 : ℝ) (signH row N)) := by
    simpa [predictionMAt] using hcontM
  have hcont' : ContinuousOn (fun u : ℝ =>
      predictionM row N lval
        (position (independentRel Φ s u z₁ z₂))
        (velocity (independentRel Φ s u z₁ z₂)))
      (Set.uIcc (0 : ℝ) (signH row N)) := by
    rwa [Set.uIcc_of_le hhpos.le]
  have hint : IntervalIntegrable (fun u : ℝ =>
      predictionM row N lval
        (position (independentRel Φ s u z₁ z₂))
        (velocity (independentRel Φ s u z₁ z₂))) volume (0 : ℝ) (signH row N) :=
    hcont'.intervalIntegrable
  have hint_le : ∫ u in (0 : ℝ)..(signH row N),
      predictionM row N lval
        (position (independentRel Φ s u z₁ z₂))
        (velocity (independentRel Φ s u z₁ z₂)) ≤
      ∫ _u in (0 : ℝ)..(signH row N), (1 + lval ^ (-3 + (row.d : ℝ))) :=
    intervalIntegral.integral_mono_on hhpos.le hint intervalIntegrable_const
      (fun u _ => hMle u)
  have hconst : ∫ _u in (0 : ℝ)..(signH row N),
      (1 + lval ^ (-3 + (row.d : ℝ))) =
      signH row N * (1 + lval ^ (-3 + (row.d : ℝ))) := by
    rw [intervalIntegral.integral_const]
    simp [sub_eq_add_neg]
  have hint_bound : ∫ u in (0 : ℝ)..(signH row N),
      predictionM row N lval
        (position (independentRel Φ s u z₁ z₂))
        (velocity (independentRel Φ s u z₁ z₂)) ≤
      signH row N * (1 + lval ^ (-3 + (row.d : ℝ))) := by
    simpa [hconst] using hint_le
  unfold predictionHAt
  exact mul_le_mul_of_nonneg_left hint_bound
    (div_nonneg hhpos.le (Nat.cast_nonneg N))

lemma predictionHAt_nonneg
    (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z₁ z₂ : Phase) :
    0 ≤ predictionHAt row N lval Φ s z₁ z₂ := by
  have hhpos : 0 < signH row N := signH_pos'' row hN
  unfold predictionHAt
  refine mul_nonneg (div_nonneg hhpos.le (Nat.cast_nonneg N)) ?_
  exact intervalIntegral.integral_nonneg hhpos.le
    (fun u _ => predictionM_nonneg row hN hl _ _)

/-- An explicit global row bound for the `hRow` hypothesis of
`scaledPathDerivInput_sumUpdate`, obtained from the uniform majorant bound. -/
noncomputable def rowBoundUniform
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {lval : ℝ}
    {j : ℕ}
    {γ₁ : ℝ → Phase → Phase}
    (hQ : PredictionScaledForceDerivInput α χ row N lval j)
    (h₁ : ScaledPathDerivInput (signBPrime row N) (signH row N) lval γ₁ j)
    (S : Finset (Fin N)) :
    ℕ → ℝ :=
  fun m =>
    if hm : 1 ≤ m ∧ m ≤ j then
      ∑ _k ∈ S,
        predictionLinkConstant (forceDerivRestrict hQ hm.2) (pathDerivRestrict h₁ hm.2)
          (scaledPathDerivInput_const (fun _ => (0 : Phase))
            (signBPrime row N) (signH row N) lval m) *
        ((signH row N / (N : ℝ)) * (signH row N * (1 + lval ^ (-3 + (row.d : ℝ)))))
    else 0

lemma rowBoundUniform_nonneg
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {lval : ℝ}
    {j : ℕ} (hN : 1 ≤ N)
    (hl : 0 < lval)
    {γ₁ : ℝ → Phase → Phase}
    (hQ : PredictionScaledForceDerivInput α χ row N lval j)
    (h₁ : ScaledPathDerivInput (signBPrime row N) (signH row N) lval γ₁ j)
    (S : Finset (Fin N)) (m : ℕ) :
    0 ≤ rowBoundUniform hQ h₁ S m := by
  dsimp [rowBoundUniform]
  split_ifs with hm
  · refine Finset.sum_nonneg ?_
    intro _ _
    have hL : 0 ≤ predictionLinkConstant (forceDerivRestrict hQ hm.2)
        (pathDerivRestrict h₁ hm.2)
        (scaledPathDerivInput_const (fun _ => (0 : Phase))
          (signBPrime row N) (signH row N) lval m) :=
      predictionLinkConstant_nonneg (forceDerivRestrict hQ hm.2)
        (pathDerivRestrict h₁ hm.2) _
    have hhpos : 0 < signH row N := signH_pos'' row hN
    have hM0 : 0 ≤ 1 + lval ^ (-3 + (row.d : ℝ)) := by
      have hbase : 0 < lval := hl
      have := Real.rpow_nonneg hbase.le (-3 + (row.d : ℝ))
      linarith
    have hc : 0 ≤ (signH row N / (N : ℝ)) *
        (signH row N * (1 + lval ^ (-3 + (row.d : ℝ)))) := by
      have hdiv : 0 ≤ signH row N / (N : ℝ) :=
        div_nonneg hhpos.le (Nat.cast_nonneg N)
      positivity
    exact mul_nonneg hL hc
  · exact le_rfl

/-- The `hRow` hypothesis of `scaledPathDerivInput_sumUpdate` holds with the
explicit global bound `rowBoundUniform`, uniformly in the scaled initial
phase. -/
lemma rowBound_uniform
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ}
    {lval : ℝ} {Φ : ℝ → ℝ → Phase → Phase} {s : ℝ} {j : ℕ}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hhle : signH row N ≤ 1)
    (hl : 0 < lval) (hlh : lval ≤ signH row N)
    {γ₁ : ℝ → Phase → Phase}
    (hQ : PredictionScaledForceDerivInput α χ row N lval j)
    (h₁ : ScaledPathDerivInput (signBPrime row N) (signH row N) lval γ₁ j)
    (S : Finset (Fin N)) (w₂ : Fin N → Phase) :
    ∀ m, (hm1 : 1 ≤ m) → (hmj : m ≤ j) → ∀ z : Phase,
      (∑ k ∈ S,
        predictionLinkConstant (forceDerivRestrict hQ hmj) (pathDerivRestrict h₁ hmj)
          (scaledPathDerivInput_const (fun _ => (0 : Phase))
            (signBPrime row N) (signH row N) lval m) *
        predictionHAt row N lval Φ s
          (unscalePhase (signBPrime row N) (signH row N) z)
          (unscalePhase (signBPrime row N) (signH row N) (w₂ k))) ≤
      rowBoundUniform hQ h₁ S m := by
  intro m hm1 hmj z
  have hmem : 1 ≤ m ∧ m ≤ j := ⟨hm1, hmj⟩
  have hRval : rowBoundUniform hQ h₁ S m =
      ∑ k ∈ S,
        predictionLinkConstant (forceDerivRestrict hQ hmj) (pathDerivRestrict h₁ hmj)
          (scaledPathDerivInput_const (fun _ => (0 : Phase))
            (signBPrime row N) (signH row N) lval m) *
        ((signH row N / (N : ℝ)) * (signH row N * (1 + lval ^ (-3 + (row.d : ℝ))))) := by
    dsimp [rowBoundUniform]
    simp [hmem]
  rw [hRval]
  refine Finset.sum_le_sum ?_
  intro k hk
  have hL : 0 ≤ predictionLinkConstant (forceDerivRestrict hQ hmj)
      (pathDerivRestrict h₁ hmj)
      (scaledPathDerivInput_const (fun _ => (0 : Phase))
        (signBPrime row N) (signH row N) lval m) :=
    predictionLinkConstant_nonneg (forceDerivRestrict hQ hmj)
      (pathDerivRestrict h₁ hmj) _
  have hH := predictionHAt_le_uniform hΦ hs hT row hrow hN hhle hl hlh
    (unscalePhase (signBPrime row N) (signH row N) z)
    (unscalePhase (signBPrime row N) (signH row N) (w₂ k))
  exact mul_le_mul_of_nonneg_left hH hL

end RieszChaos
