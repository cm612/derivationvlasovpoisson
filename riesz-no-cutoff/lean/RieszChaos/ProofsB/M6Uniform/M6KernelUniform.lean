module

public import RieszChaos.ProofsB.S11.M2.M2Kernel
public import RieszChaos.ProofsB.S11.M2.M2ForceAux

/-!
# m6: uniform-in-`s` kernel and pair-kernel integration bounds

Uniform-in-`s` forms of the three basic integration bounds used by the
`row_background` proof:
`predictionJ` first and weighted `eq:J` estimates in integrated-kernel
form, and the uniform-in-`s` pair bound for `wbpKPair`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal

namespace RieszChaos.ProofsB.S11M6

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11.M2

/-- Uniform-in-`s` weighted `eq:J` in integrated-kernel form. -/
lemma m6_weighted_kernel_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd : (row.d : ℝ) ≤ 2 - α) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ lval : ℝ, IsS2Radius row N lval →
        ∀ z : Phase, ∀ ζ : Pos,
          (∫ z' : Phase, predictionJKernel row N lval flow.Φ s z z' *
              ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure f s)) ≤
            C * (N : ℝ) ^ η := by
  intro η hη
  have hS9 : RieszChaos.ProofsB.S10.RowS9.S9JInputRowUniform α T f χ row flow :=
    RieszChaos.ProofsB.S10.RowS9.s9JInputRowUniform_proved
      hbase hframe hχ hrow hα hd
  obtain ⟨C, hC0, hev⟩ := hS9.eqJ_weighted η hη
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hev] with N hN
  intro s hs lval hlval z ζ
  rw [← RieszChaos.ProofsB.S10.R1.integral_predictionJKernelOffDiag_mul_eq
    f s α row N lval flow.Φ z ζ]
  exact hN s hs lval hlval z ζ

/-- Uniform-in-`s` first `eq:J` in integrated-kernel form. -/
lemma m6_first_kernel_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd : (row.d : ℝ) ≤ 2 - α) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ lval : ℝ, IsS2Radius row N lval →
        ∀ z : Phase,
          (∫ z' : Phase, predictionJKernel row N lval flow.Φ s z z'
              ∂(vlasovMeasure f s)) ≤
            C * (N : ℝ) ^ η * (signH row N) ^ 2 := by
  intro η hη
  have hS9 : RieszChaos.ProofsB.S10.RowS9.S9JInputRowUniform α T f χ row flow :=
    RieszChaos.ProofsB.S10.RowS9.s9JInputRowUniform_proved
      hbase hframe hχ hrow hα hd
  obtain ⟨C, hC0, hev⟩ := hS9.eqJ_first η hη
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hev] with N hN
  intro s hs lval hlval z
  rw [← RieszChaos.ProofsB.S10.R1.integral_predictionJKernelOffDiag_eq
    f s row N lval flow.Φ z]
  exact hN s hs lval hlval z

/-- Uniform-in-`s` pair bound for `wbpKPair` against the one-particle law. -/
lemma m6_integral_wbpKPair_bound
    {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α) :
    ∃ Kr : ℝ, 0 ≤ Kr ∧ ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ ζ : Phase,
      Integrable (fun z : Phase => wbpKPair α ζ z) (oneParticleMeasure (f s)) ∧
        (∫ z : Phase, wbpKPair α ζ z ∂(oneParticleMeasure (f s))) ≤ Kr := by
  obtain ⟨Kr, hKr0, hKr⟩ := RieszChaos.Proofs.be_K_norm_bound hbase hα
  refine ⟨Kr, hKr0, ?_⟩
  intro s hs ζ
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  have hInt := (hKr s hsprof (position ζ)).1
  have h1 : Integrable (fun z : Phase => wbpKPair α ζ z)
      (oneParticleMeasure (f s)) := by
    refine hInt.congr ?_
    filter_upwards with z
    unfold wbpKPair
    have hsub : position ζ - position z = -(position z - position ζ) := by abel
    rw [hsub, rieszKernel_neg, norm_neg]
    simp [position]
  refine ⟨h1, ?_⟩
  have h2 := (hKr s hsprof (position ζ)).2
  have heq : (∫ z : Phase, wbpKPair α ζ z ∂(oneParticleMeasure (f s))) =
      ∫ z : Phase, ‖rieszKernel α (position z - position ζ)‖
        ∂(oneParticleMeasure (f s)) := by
    apply integral_congr_ae
    filter_upwards with z
    unfold wbpKPair
    have hsub : position ζ - position z = -(position z - position ζ) := by abel
    rw [hsub, rieszKernel_neg, norm_neg]
  rw [heq]
  simpa [vlasovMeasure, oneParticleMeasure, position] using h2

end RieszChaos.ProofsB.S11M6
