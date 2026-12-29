module

public import RieszChaos.ProofsB.VarSup.ProcessGradM3
public import RieszChaos.ProofsB.VarSup.ProcessGradPoint

/-! # Microscopic control below the short-proof threshold (TeX 900–943) -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter
open scoped ENNReal Topology

theorem varSup_micro_below {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h1 : 1 < α) (ha : α < shortProofThreshold)
    (hf : BaseProfile α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (S : (N : ℕ) → ℝ → Config N → Config N) (hS : ∀ N, IsRieszParticleFlow α (S N)) :
    ∃ P : (N : ℕ) → ℝ → ConfigObservable N,
      (∀ N R, 0 < R → SmoothSymmetricCorrection T (S N) (P N R)) ∧
      (∀ N R s, 0 < R → s ∈ Set.Icc (0 : ℝ) T →
        MicroIntegrable T f (S N) (P N R)
          (fun r z z' => bKernel (linearisedKernel α f) r z z' -
            bKernel (regularisedLinearisedKernel α χ R f) r z z') s) ∧
      Tendsto (fun R : ℝ => limsup
        (fun N : ℕ => microSubcriticalSupremum α T f χ S P N R) atTop)
        (𝓝[>] 0) (𝓝 0) := by
  have hα : IsRieszExponent α := ⟨h1,by
    rw [shortProofThreshold_eq] at ha
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 51 by norm_num), Real.sqrt_nonneg 51]⟩
  exact varSup_micro_gradient h1 ha hf hχ S hS fun Φ hΦ =>
    varSup_grad_deriv hf hα hχ hΦ (varSup_grad_point hf hα hχ hΦ)

end RieszChaos.ProofsB
