module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.M6Uniform.M6KernelUniform
public import RieszChaos.ProofsB.TwoLaw.ProofsBeApplyCent
public import RieszChaos.ProofsB.TwoLaw.S10R1R1S9Adapter
public import RieszChaos.ProofsB.TwoLaw.S9RowUniformAdapter

/-! Version for two laws of
`RieszChaos.ProofsB.M6Uniform.M6KernelUniform`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S11M6

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11.M2

lemma m6_weighted_kernel_le_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd : (row.d : ℝ) ≤ 2 - α) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ lval : ℝ, IsS2Radius row N lval →
        ∀ z : Phase, ∀ ζ : Pos,
          (∫ z' : Phase, predictionJKernel row N lval flow.Φ s z z' *
              ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure lawD s)) ≤
            C * (N : ℝ) ^ η := by
  intro η hη
  have hS9 : RieszChaos.ProofsB.S10.RowS9.S9JInputRowUniform_gen lawD α T f χ row flow :=
    RieszChaos.ProofsB.S10.RowS9.s9JInputRowUniform_proved_gen
      hbase hframe hχ hrow hα hd
  obtain ⟨C, hC0, hev⟩ := hS9.eqJ_weighted η hη
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hev] with N hN
  intro s hs lval hlval z ζ
  rw [← RieszChaos.ProofsB.S10.R1.integral_predictionJKernelOffDiag_mul_eq_gen s α row N lval flow.Φ z ζ]
  exact hN s hs lval hlval z ζ

lemma m6_first_kernel_le_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd : (row.d : ℝ) ≤ 2 - α) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ lval : ℝ, IsS2Radius row N lval →
        ∀ z : Phase,
          (∫ z' : Phase, predictionJKernel row N lval flow.Φ s z z'
              ∂(vlasovMeasure lawD s)) ≤
            C * (N : ℝ) ^ η * (signH row N) ^ 2 := by
  intro η hη
  have hS9 : RieszChaos.ProofsB.S10.RowS9.S9JInputRowUniform_gen lawD α T f χ row flow :=
    RieszChaos.ProofsB.S10.RowS9.s9JInputRowUniform_proved_gen
      hbase hframe hχ hrow hα hd
  obtain ⟨C, hC0, hev⟩ := hS9.eqJ_first η hη
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hev] with N hN
  intro s hs lval hlval z
  rw [← RieszChaos.ProofsB.S10.R1.integral_predictionJKernelOffDiag_eq_gen s row N lval flow.Φ z]
  exact hN s hs lval hlval z

lemma m6_integral_wbpKPair_bound_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : GPack α T f lawN lawD) (hα : IsRieszExponent α) :
    ∃ Kr : ℝ, 0 ≤ Kr ∧ ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ ζ : Phase,
      Integrable (fun z : Phase => wbpKPair α ζ z) (oneParticleMeasure (lawD s)) ∧
        (∫ z : Phase, wbpKPair α ζ z ∂(oneParticleMeasure (lawD s))) ≤ Kr := by
  obtain ⟨Kr, hKr0, hKr⟩ := RieszChaos.Proofs.be_K_norm_bound_gen hbase hα
  refine ⟨Kr, hKr0, ?_⟩
  intro s hs ζ
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  have hInt := (hKr s hsprof (position ζ)).1
  have h1 : Integrable (fun z : Phase => wbpKPair α ζ z)
      (oneParticleMeasure (lawD s)) := by
    refine hInt.congr ?_
    filter_upwards with z
    unfold wbpKPair
    have hsub : position ζ - position z = -(position z - position ζ) := by abel
    rw [hsub, rieszKernel_neg, norm_neg]
    simp [position]
  refine ⟨h1, ?_⟩
  have h2 := (hKr s hsprof (position ζ)).2
  have heq : (∫ z : Phase, wbpKPair α ζ z ∂(oneParticleMeasure (lawD s))) =
      ∫ z : Phase, ‖rieszKernel α (position z - position ζ)‖
        ∂(oneParticleMeasure (lawD s)) := by
    apply integral_congr_ae
    filter_upwards with z
    unfold wbpKPair
    have hsub : position ζ - position z = -(position z - position ζ) := by abel
    rw [hsub, rieszKernel_neg, norm_neg]
  rw [heq]
  simpa [vlasovMeasure, oneParticleMeasure, position] using h2

end RieszChaos.ProofsB.S11M6
