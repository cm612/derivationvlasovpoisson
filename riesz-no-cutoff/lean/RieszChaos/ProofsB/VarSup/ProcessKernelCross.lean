module

public import RieszChaos.ProofsB.VarSup.ProcessKernelL2
public import RieszChaos.Proofs.KernelHS

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace RieszChaos.ProofsB

/-- The cross integral with a finite spectral kernel is the corresponding
finite weighted sum of matrix entries of the represented operator. -/
theorem varSup_kernel_cross {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f}
    (P : VarSupExperiment hf) (t : processTimeInterval T) (k : ℕ)
    {K : Phase → Phase → ℝ} (hm : Measurable (Function.uncurry K))
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, |K x y| ≤ C)
    {A : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)}
    (hrep : RepresentsIntegralOperator K A) :
    let res := varSupProcessRes P t
    (∫ p, K p.1 p.2 * varSupProcKernel P t k p.1 p.2
      ∂(vlasovMeasure f 0).prod (vlasovMeasure f 0)) =
      ∑ i ∈ thresholdFinset res k, res.lam i * inner ℝ (res.b i) (A (res.b i)) := by
  intro res
  let μ := vlasovMeasure f 0
  let _ : IsFiniteMeasure μ := P.D.finiteMeasure
  let F := thresholdFinset res k
  obtain ⟨C, _, hC⟩ := hb
  have hHS : IsHilbertSchmidtKernel μ K := by
    exact MemLp.of_bound hm.aestronglyMeasurable C
      (ae_of_all _ (fun p => by simpa only [Function.uncurry, Real.norm_eq_abs] using hC p.1 p.2))
  let Q (i : res.ι) (p : Phase × Phase) := K p.1 p.2 * res.b i p.2 * res.b i p.1
  have hQ (i : res.ι) : Integrable (Q i) (μ.prod μ) :=
    Proofs.op_integrable_kernel_mul hHS (res.b i) (res.b i)
  have hsum (p : Phase × Phase) :
      K p.1 p.2 * varSupProcKernel P t k p.1 p.2 = ∑ i ∈ F, res.lam i * Q i p := by
    change K p.1 p.2 * (∑ i ∈ F, res.lam i * (res.b i p.1 * res.b i p.2)) = _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [Q]
    ring
  change (∫ p, K p.1 p.2 * varSupProcKernel P t k p.1 p.2 ∂μ.prod μ) =
    ∑ i ∈ F, res.lam i * inner ℝ (res.b i) (A (res.b i))
  simp_rw [hsum]
  rw [integral_finsetSum F (fun i _ => (hQ i).const_mul _)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul]
  exact congrArg (fun u : ℝ => res.lam i * u)
    ((Proofs.op_inner_eq_integral hrep (res.b i) (res.b i) (hQ i)).symm.trans
      (real_inner_comm _ _))

end RieszChaos.ProofsB
