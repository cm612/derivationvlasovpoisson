module

public import RieszChaos.ProofsB.EcSCont
public import RieszChaos.ProofsB.EcQSup
public import RieszChaos.ProofsB.ECFullEnvelope

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB.EcS

open RieszChaos RieszChaos.ProofsB

/-- Measurability in `Z` of the truncated quadratic pair average at a fixed time. -/
lemma ecs_quad_pair_meas {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N) {s t : ℝ}
    (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0) :
    Measurable (fun Z : Config N =>
      pairKernelAverage (exactCoulombBackwardTruncatedQuadraticKernel D N s t) Z) := by
  have hK := measurable_exactCoulombBackwardTruncatedQuadraticKernel D hN hs ht
  have hpair : ∀ i j : Fin N, Measurable (fun Z : Config N =>
      if i < j then exactCoulombBackwardTruncatedQuadraticKernel D N s t (Z i) (Z j) else 0) := by
    intro i j
    by_cases hij : i < j
    · simp only [if_pos hij]
      have h2 : Measurable (fun Z : Config N => (Z i, Z j)) :=
        (measurable_pi_apply i).prodMk (measurable_pi_apply j)
      exact hK.comp h2
    · simp only [if_neg hij]
      exact measurable_const
  unfold pairKernelAverage
  exact measurable_const.mul (Finset.measurable_sum _ fun i _ =>
    Finset.measurable_sum _ fun j _ => hpair i j)

/-- **Task (3b)/(6) input**: measurability of the terminal supremum of the truncated quadratic
pair average, for all eventually large `N`. -/
theorem ecs_hQuadMeas {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      Measurable (fun y : Config N => ecQuadTruncSup D T N s y) := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro s hsT
  have hs0 : s ∈ softTimeInterval T0 := ⟨hsT.1, le_trans hsT.2 hT⟩
  have hmeas := ecq_sSup_window_measurable (X := Config N) s T
    (fun Z t => pairKernelAverage (exactCoulombBackwardTruncatedQuadraticKernel D N s t) Z)
    (fun Z => ecs_quad_pair_cont D hTpos hT hN hsT Z)
    (fun t ht => ecs_quad_pair_meas D hN hs0 ⟨le_trans hsT.1 ht.1, le_trans ht.2 hT⟩)
  exact hmeas

end RieszChaos.ProofsB.EcS
