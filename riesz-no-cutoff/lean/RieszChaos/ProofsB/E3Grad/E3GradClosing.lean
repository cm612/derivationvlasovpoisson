module

public import RieszChaos.ProofsB.E3Grad.FinalAssembly
public import RieszChaos.ProofsB.E3Grad.GradDiffFinal

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.E3

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.M6

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

theorem eq_softgrad_grad (hb : ExactCoulombBase σ T0 χ f) (hΦ : IsSoftVlasovFrameOn T0 f Φ)
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s T, ∀ t' ∈ Set.Icc t T,
        gradL2 (vlasovMeasure f 0) (qKernel hb hΦ N s t t') ≤
          C * (1 / softCutoffScale σ N) *
            min (Real.sqrt (t' - t))
              ((t' - t) / Real.sqrt (softCutoffScale σ N)) :=
  eq_softgrad_grad_of_qKernel_le hb hΦ hTpos hT
    (gradL2_canonP_diff_le hb hΦ hTpos hT)

theorem eq_softgrad_grad_Pkernel (D : ExactCoulombSetup σ T0 χ f)
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s T, ∀ t' ∈ Set.Icc t T,
        gradL2 (vlasovMeasure f 0) (qKernelD D N s t t') ≤
          C * (1 / softCutoffScale σ N) *
            min (Real.sqrt (t' - t))
              ((t' - t) / Real.sqrt (softCutoffScale σ N)) :=
  eq_softgrad_grad_Pkernel_of_qKernel_le D hTpos hT
    (gradL2_canonP_diff_le D.base D.frame hTpos hT)

theorem eq_softgrad_grad_log_closed (hb : ExactCoulombBase σ T0 χ f) (hΦ : IsSoftVlasovFrameOn T0 f Φ)
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s T, ∀ t' ∈ Set.Icc t T,
        gradL2 (vlasovMeasure f 0) (qKernel hb hΦ N s t t') ≤
          C * Real.sqrt (1 + Real.log (1 / softCutoffScale σ N)) /
              softCutoffScale σ N *
            min (Real.sqrt (t' - t))
              ((t' - t) / Real.sqrt (softCutoffScale σ N)) :=
  eq_softgrad_grad_log_of_gradL2_canonP_diff_le hb hΦ hTpos hT
    (gradL2_canonP_diff_le hb hΦ hTpos hT)

end RieszChaos.ProofsB.E3
