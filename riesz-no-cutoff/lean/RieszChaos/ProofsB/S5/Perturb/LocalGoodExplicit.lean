module

public import RieszChaos.ProofsB.S5.Perturb.LocalExplicit
public import RieszChaos.ProofsB.S5.Local.S5LocalGoodChain
public import RieszChaos.ProofsB.S5.ForceDeriv.S5ForceDerivSmallness

/-!
# Explicit good-event local derivative perturbation

Instantiates `testedFamily_local_deriv_bounds_explicit` with the explicit
order-one force input `orderOneForceDerivInputSignB` (constant
`forceOrderOneMajorant`) and the `LocalSmallnessCore` bundle.  This is the
replacement for `testedFamily_local_deriv_bounds_of_good` that additionally
exports the free-transport derivative perturbation with explicit `δ`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos.S5Perturb

open RieszChaos

/-- Explicit derivative constant on the local scaled ball. -/
noncomputable def scaledLocalDstar
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile α T f)
    (row : ScalesRow) (N : ℕ) (C C1 : ℝ) : ℝ :=
  max (independentScaledDerivBoundExplicit (α := α) (T := T) (f := f) hf.toBaseProfile)
    (2 / (1 - 9 * C1 * ((C + 1) * predictionTarget row N 0)))

/-- Explicit free-transport derivative perturbation constant. -/
noncomputable def scaledLocalDelta
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile α T f)
    (row : ScalesRow) (N : ℕ) (C C1 : ℝ) : ℝ :=
  9 * C1 * scaledLocalDstar (α := α) (T := T) hf row N C C1 *
    ((C + 1) * predictionTarget row N 0)

set_option maxHeartbeats 600000 in
/-- **Explicit local derivative perturbation from the good event.**
On a ball `Metric.ball (scalePhase b' h (Z start)) ρ` around the scaled good
configuration, the tested iterates satisfy the explicit derivative bound
`≤ scaledLocalDstar` and, for every `1 ≤ t ≤ n`, the free-transport
perturbation bound `≤ scaledLocalDelta`. -/
theorem testedFamily_local_deriv_perturbation_explicit_of_good
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    {s C : ℝ} {N : ℕ} {Z : Config N}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hf : StrongProfile α T f)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α) (hN : 1 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (hC : 0 ≤ C) (hgood : PredictionGood C α T f χ flow s N Z)
    (n : ℕ) (i j start other : Fin N)
    (hstart : start = i ∨ start = j) (hother : other = i ∨ other = j)
    (hne : start ≠ other) (hn : 1 ≤ n)
    (hsmallcore : LocalSmallnessCore row N C
      (forceOrderOneMajorant α χ hχ row) (forceOrderOneMajorant α χ hχ row)) :
    ∃ ρ : ℝ, 0 < ρ ∧
      (∀ z ∈ Metric.ball (scalePhase (signBPrime row N) (signH row N) (Z start)) ρ,
        (∑ k ∈ predictionIndexSet i j,
          predictionHAt row N (signB row N) flow.Φ s
            (unscalePhase (signBPrime row N) (signH row N) z)
            (unscalePhase (signBPrime row N) (signH row N)
              (scalePhase (signBPrime row N) (signH row N) (Z k)))) ≤
          (C + 1) * predictionTarget row N 0) ∧
      (∀ t : ℕ, t ≤ n → ∀ q ∈ Set.Icc (0 : ℝ) (signH row N),
        ∀ z ∈ Metric.ball (scalePhase (signBPrime row N) (signH row N) (Z start)) ρ,
          ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
            (testedFamily α χ row flow.Φ n s N i j start Z t) q) z‖ ≤
            scaledLocalDstar (α := α) (T := T) hf row N C
              (forceOrderOneMajorant α χ hχ row)) ∧
      (∀ t : ℕ, 1 ≤ t → t ≤ n → ∀ q ∈ Set.Icc (0 : ℝ) (signH row N),
        ∀ z ∈ Metric.ball (scalePhase (signBPrime row N) (signH row N) (Z start)) ρ,
          ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
              (testedFamily α χ row flow.Φ n s N i j start Z t) q) z -
            freeScaledCLM (signH row N) q‖ ≤
            scaledLocalDelta (α := α) (T := T) hf row N C
              (forceOrderOneMajorant α χ hχ row)) := by
  let hQ0 : PredictionScaledForceDerivInput α χ row N (signB row N) 1 :=
    orderOneForceDerivInputSignB hα hχ row hrow hd hdα hN
  let hQ1 : PredictionScaledForceDerivInput α χ row N (signBPrime row N) 1 :=
    orderOneForceDerivInputSignBPrime hα hχ row hrow hd hdα hN
  have hC0 : hQ0.C 1 = forceOrderOneMajorant α χ hχ row :=
    (orderOneForceDerivInputs_C_one hα hχ row hrow hd hdα hN).1
  have hC1 : hQ1.C 1 = forceOrderOneMajorant α χ hχ row :=
    (orderOneForceDerivInputs_C_one hα hχ row hrow hd hdα hN).2
  have hT0pos : 0 < predictionTarget row N 0 := predictionTarget_pos row hrow hN 0
  have hclose_bundle := testedFamily_closeness_of_good (flow := flow)
    (s := s) (C := C) (N := N) (Z := Z) hα hχ hf hrow hd hN hs hT hC hgood
    hQ0 hQ1 hstart hother hne hn
    (by simpa [hC0] using hsmallcore.1)
    (by simpa [hC0] using hsmallcore.2.1)
    (by simpa [hC1] using hsmallcore.2.2.1)
    (by simpa [hC1] using hsmallcore.2.2.2.1)
    (by simpa [hC0] using hsmallcore.2.2.2.2.1)
    (by simpa [hC1] using hsmallcore.2.2.2.2.2.1)
  have hε₀0 : 0 ≤ 2 * (signB row N / signBPrime row N) *
      (C * predictionTarget row N 0) := by
    have hbc : 0 < signB row N := signB_pos' row hN
    have hbp : 0 < signBPrime row N := signBPrime_pos' row hN
    positivity
  have hsmall : 9 * (hQ0.C 1) * ((C + 1) * predictionTarget row N 0) < 1 := by
    simpa [hC0] using hsmallcore.2.2.2.2.2.2.1
  have hεsmall : signBPrime row N *
      (2 * (signB row N / signBPrime row N) * (C * predictionTarget row N 0) +
        2 * (C * predictionTarget row N 1)) * (predictionP row + 1) ≤
      signB row N / 4 := by
    simpa [hC1] using hsmallcore.2.2.2.2.2.2.2
  obtain ⟨ρ, hρpos, hrow, hderiv, hpert⟩ :=
    testedFamily_local_deriv_bounds_explicit (flow := flow) (s := s) (C := C)
      (N := N) (Z := Z) hα hχ hf hrow hd hdα hN hs hT hC hgood n i j start other
      hstart hother hne hQ0 hε₀0 hclose_bundle.1 hclose_bundle.2 hsmall hεsmall
  refine ⟨ρ, hρpos, hrow, ?_, ?_⟩
  · intro t ht q hq z hz
    have h := hderiv t ht q hq z hz
    simpa [scaledLocalDstar, hC0] using h
  · intro t ht1 ht q hq z hz
    have h := hpert t ht1 ht q hq z hz
    simpa [scaledLocalDelta, scaledLocalDstar, hC0] using h

end RieszChaos.S5Perturb
