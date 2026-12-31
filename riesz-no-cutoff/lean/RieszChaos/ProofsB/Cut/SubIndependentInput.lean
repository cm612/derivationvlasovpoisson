module

public import RieszChaos.ProofsB.Cut.SubShellRates
public import RieszChaos.ProofsB.Cut.CutMicroRows

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory
open scoped Topology

noncomputable def cut_sub_middle_count (N : ℕ) : ℕ :=
  cut_shell_count (signRstar scalesRowSubcritical N) ((N:ℝ)^(-(17:ℝ)/100))

noncomputable def cut_sub_middle_radius (N : ℕ) : ℝ :=
  cut_shell_top (signRstar scalesRowSubcritical N) ((N:ℝ)^(-(17:ℝ)/100))

noncomputable def cut_sub_regular_kernel (D : CutTrial) (N : ℕ) (r : ℝ) :=
  bKernel (regularisedLinearisedKernel D.α D.χ r (D.F N))

noncomputable def cut_sub_outer_kernel (D : CutTrial) (R : ℝ) (N : ℕ) (s : ℝ) (z w : Phase) : ℝ :=
  cut_sub_regular_kernel D N (cut_sub_middle_radius N) s z w - cut_sub_regular_kernel D N R s z w

noncomputable def cut_sub_stage_error (D : CutTrial) (N : ℕ) (P : ConfigObservable N)
    (Q : ℝ → Phase → Phase → ℝ) (s : ℝ) : ℝ :=
  configSupNorm (P s) + configL1Norm (D.F N) s (fun Z =>
    particleTransportDerivative D.T (D.S N) P s Z + pairKernelAverage (Q s) Z)

/-- Independent dyadic shells and the remaining fractional annulus. -/
def cut_sub_independent_input (D : CutTrial) : Prop :=
  ∃ P : (N : ℕ) → ℝ → ConfigObservable N, ∃ B : ℝ → ℝ,
    Tendsto B (𝓝[>] 0) (𝓝 0) ∧ ∀ᶠ R : ℝ in 𝓝[>] 0, ∀ᶠ N : ℕ in atTop,
      SmoothSymmetricCorrection D.T (D.S N) (P N R) ∧ ∀ s ∈ Icc 0 D.T,
        MicroIntegrable D.T (D.F N) (D.S N) (P N R) (cut_sub_outer_kernel D R N) s ∧
        cut_sub_stage_error D N (P N R) (cut_sub_outer_kernel D R N) s ≤ B R

end RieszChaos.ProofsB
