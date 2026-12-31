module

public import RieszChaos.ProofsB.Cut.SubIndependentInput
public import RieszChaos.ProofsB.Cut.ScoreFamily

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory
open scoped Topology

noncomputable def cut_sub_small_kernel (D : CutTrial) (N : ℕ) (s : ℝ) (z w : Phase) : ℝ :=
  bKernel (linearisedKernel D.α (D.F N)) s z w -
    cut_sub_regular_kernel D N (signRstar scalesRowSubcritical N) s z w

noncomputable def cut_sub_middle_kernel (D : CutTrial) (N : ℕ) (s : ℝ) (z w : Phase) : ℝ :=
  cut_sub_regular_kernel D N (signRstar scalesRowSubcritical N) s z w -
    cut_sub_regular_kernel D N (cut_sub_middle_radius N) s z w

def cut_sub_decaying_stage (D : CutTrial) (Q : ℕ → ℝ → Phase → Phase → ℝ) : Prop :=
  ∃ P : (N : ℕ) → ConfigObservable N,
    (∀ᶠ N : ℕ in atTop, SmoothSymmetricCorrection D.T (D.S N) (P N) ∧
      ∀ s ∈ Icc 0 D.T, MicroIntegrable D.T (D.F N) (D.S N) (P N) (Q N) s) ∧
    ∀ ε > (0:ℝ), ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, cut_sub_stage_error D N (P N) (Q N) s ≤ ε

def cut_sub_ready (D : CutTrial) : Prop :=
  (∀ N s, s ∈ Icc 0 D.T → ∀ᵐ Z ∂productLaw (D.F N) s N, IsCollisionFree Z) ∧
  ∀ N R s, 0 < R → s ∈ Icc 0 D.T →
    Integrable (fun Z : Config N => pairKernelAverage (fun z w =>
      bKernel (linearisedKernel D.α (D.F N)) s z w - cut_sub_regular_kernel D N R s z w) Z)
      (productLaw (D.F N) s N)

def cut_sub_family_at (α T : ℝ) (F : ℕ → ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (S : (N : ℕ) → ℝ → Config N → Config N) : Prop :=
  ∃ P : (N : ℕ) → ℝ → ConfigObservable N,
    (∀ N R, 0 < R → SmoothSymmetricCorrection T (S N) (P N R)) ∧
    (∀ N R s, 0 < R → s ∈ Icc 0 T → MicroIntegrable T (F N) (S N) (P N R)
      (fun r z w => bKernel (linearisedKernel α (F N)) r z w -
        bKernel (regularisedLinearisedKernel α χ R (F N)) r z w) s) ∧
    ∃ B : ℝ → ℝ, Tendsto B (𝓝[>] 0) (𝓝 0) ∧ ∀ᶠ R : ℝ in 𝓝[>] 0,
      ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 T,
        microSubcriticalError α T (F N) χ (S N) (P N R) R s ≤ B R

end RieszChaos.ProofsB
