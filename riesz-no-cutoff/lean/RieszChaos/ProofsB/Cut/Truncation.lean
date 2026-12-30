module

public import RieszChaos.ProofsB.Cut.TruncPower
public import RieszChaos.ProofsB.MicTruncLambda

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory

/-- Conditional E8a. The residual cost of truncating a predicted correction
uses its 64th norm and the second norm of the initial pair average. -/
theorem cut_truncation_conditional {α T s : ℝ} {f : ℝ → Phase → ℝ} {N : ℕ}
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow α S) (hT : 0 < T)
    (hN : 1 ≤ N) (P : ConfigObservable N) (Q : ℝ → Phase → Phase → ℝ)
    (hs : s ∈ profileTimeInterval T) (hfs : Measurable (f s))
    [IsFiniteMeasure (productLaw f s N)] (hP : TransportDifferentiable T S P)
    (hPm : Measurable (Function.uncurry P)) (hint : MicroIntegrable T f S P Q s)
    {e A B η : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h64 : eLpNorm (P s) 64 (productLaw f s N) ≤
      ENNReal.ofReal (A * (N : ℝ) ^ (η - 3 / 100)))
    (h2 : MemLp (fun Z : Config N => pairKernelAverage (Q s) Z) 2 (productLaw f s N))
    (h2b : eLpNorm (fun Z : Config N => pairKernelAverage (Q s) Z) 2 (productLaw f s N) ≤
      ENNReal.ofReal (B * (N : ℝ) ^ ((49 : ℝ) / 100)))
    (he : configL1Norm f s (fun Z => particleTransportDerivative T S P s Z +
      pairKernelAverage (Q s) Z) ≤ e) :
    let R := micTruncObs micLambda (cut_threshold N) P
    Measurable (Function.uncurry R) ∧ TransportDifferentiable T S R ∧
      (∀ Z : Config N, |R s Z| ≤ 2 * cut_threshold N) ∧
      MicroIntegrable T f S R Q s ∧
      configL1Norm f s (fun Z => particleTransportDerivative T S R s Z +
        pairKernelAverage (Q s) Z) ≤ e + B * A^32 * (N : ℝ) ^ (32 * η - 31 / 100) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hl : 0 < cut_threshold N := by unfold cut_threshold; positivity
  have hδ := indc_markov (productLaw f s N) (P s) (l := 32) (by decide)
    (M := A * (N : ℝ) ^ (η - 3 / 100)) (by positivity) hl (by
      norm_num
      exact h64)
  have hΛ : ContDiff ℝ 1 micLambda := micLambda_contDiff.of_le (by simp)
  have hΛ1 (x : ℝ) (hx : |x| ≤ 1) : deriv micLambda x = 1 :=
    by rw [micLambda_deriv, micPhi_eq_one hx]
  have hΛd (x : ℝ) : 0 ≤ deriv micLambda x ∧ deriv micLambda x ≤ 1 :=
    by rw [micLambda_deriv]; exact ⟨micPhi_nonneg _, micPhi_le_one _⟩
  rw [← cut_trunc_power hN A B η hA]
  exact mic_trunc_observable hS hT hΛ hΛ1 micLambda_abs_le_two hΛd hl P Q hs hfs
    hP hPm hint e _ _ (by positivity) h2 h2b he hδ

end RieszChaos.ProofsB
