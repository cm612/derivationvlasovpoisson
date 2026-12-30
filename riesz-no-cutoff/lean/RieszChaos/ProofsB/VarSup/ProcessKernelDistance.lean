module

public import RieszChaos.ProofsB.VarSup.ProcessKernelCross
public import RieszChaos.ProofsB.VarSup.ProcessKernelParseval

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory
open scoped InnerProductSpace

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f}

/-- The squared distance to the finite spectral kernel is determined by the
kernel norm and the retained operator matrix entries. -/
theorem varSup_kernel_distance (P : VarSupExperiment hf) (t : processTimeInterval T)
    (k : ℕ) {K : Phase → Phase → ℝ} (hm : Measurable (Function.uncurry K))
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, |K x y| ≤ C)
    {A : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)}
    (hrep : RepresentsIntegralOperator K A) :
    let res := varSupProcessRes P t
    let μ := vlasovMeasure f 0
    (∫ p, (K p.1 p.2 - varSupProcKernel P t k p.1 p.2)^2 ∂μ.prod μ) =
      (∫ p, (K p.1 p.2)^2 ∂μ.prod μ) -
        2 * (∑ i ∈ thresholdFinset res k, res.lam i * inner ℝ (res.b i) (A (res.b i))) +
        ∑ i ∈ thresholdFinset res k, (res.lam i)^2 := by
  intro res μ
  let _ : IsFiniteMeasure μ := P.D.finiteMeasure
  let u (p : Phase × Phase) := K p.1 p.2
  let v (p : Phase × Phase) := varSupProcKernel P t k p.1 p.2
  have hu : MemLp u 2 (μ.prod μ) := by
    obtain ⟨C, _, hC⟩ := hb
    exact MemLp.of_bound hm.aestronglyMeasurable C
      (ae_of_all _ fun p => by simpa only [u, Real.norm_eq_abs] using hC p.1 p.2)
  have hv : MemLp v 2 (μ.prod μ) := (varSup_process_kernel_l2 P t k).2.1
  have hcross := varSup_kernel_cross P t k hm hb hrep
  have hnorm := varSup_kernel_parseval P t k
  have h₁ : Integrable (fun p => u p ^ 2) (μ.prod μ) := hu.integrable_sq
  have h₂ : Integrable (fun p => 2 * (u p * v p)) (μ.prod μ) :=
    (hu.integrable_mul hv).const_mul 2
  have h₃ : Integrable (fun p => v p ^ 2) (μ.prod μ) := hv.integrable_sq
  change (∫ p, (u p - v p)^2 ∂μ.prod μ) = _
  calc
    _ = ∫ p, (u p ^ 2 - 2 * (u p * v p)) + v p ^ 2 ∂μ.prod μ :=
      integral_congr_ae (ae_of_all _ fun p => by ring)
    _ = (∫ p, u p ^ 2 ∂μ.prod μ) - 2 * (∫ p, u p * v p ∂μ.prod μ) +
          ∫ p, v p ^ 2 ∂μ.prod μ := by
      have hs : Integrable (fun p => u p ^ 2 - 2 * (u p * v p)) (μ.prod μ) := h₁.sub h₂
      rw [integral_add hs h₃, integral_sub h₁ h₂, integral_const_mul]
    _ = _ := by
      change (∫ p, u p ^ 2 ∂μ.prod μ) -
          2 * (∫ p, K p.1 p.2 * varSupProcKernel P t k p.1 p.2
            ∂(vlasovMeasure f 0).prod (vlasovMeasure f 0)) +
          (∫ p, (varSupProcKernel P t k p.1 p.2)^2
            ∂(vlasovMeasure f 0).prod (vlasovMeasure f 0)) = _
      rw [hcross, hnorm]

end RieszChaos.ProofsB
