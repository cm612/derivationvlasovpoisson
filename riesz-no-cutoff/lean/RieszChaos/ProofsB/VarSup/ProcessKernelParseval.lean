module

public import RieszChaos.ProofsB.VarSup.ProcessKernelL2

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory
open scoped InnerProductSpace

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f}

/-- The squared kernel norm of a finite spectral truncation is the sum of
the squared retained eigenvalues. -/
theorem varSup_kernel_parseval (P : VarSupExperiment hf) (t : processTimeInterval T) (k : ℕ) :
    (∫ p, (varSupProcKernel P t k p.1 p.2)^2
      ∂(vlasovMeasure f 0).prod (vlasovMeasure f 0)) =
        ∑ i ∈ thresholdFinset (varSupProcessRes P t) k, ((varSupProcessRes P t).lam i)^2 := by
  classical
  let μ := vlasovMeasure f 0
  let _ : IsFiniteMeasure μ := P.D.finiteMeasure
  let res := varSupProcessRes P t
  let F := thresholdFinset res k
  let K (i : res.ι) (z : Phase × Phase) := res.lam i * (res.b i z.1 * res.b i z.2)
  let B (i j : res.ι) (x : Phase) := res.b i x * res.b j x
  have hB (i j : res.ι) : Integrable (B i j) μ :=
    (Lp.memLp (res.b i)).integrable_mul (Lp.memLp (res.b j))
  have hprod (i j : res.ι) (z : Phase × Phase) :
      K i z * K j z = (res.lam i * res.lam j) * (B i j z.1 * B i j z.2) := by
    dsimp [K, B]
    ring
  have hi (i j : res.ι) : Integrable (fun z => K i z * K j z) (μ.prod μ) := by
    simp_rw [hprod]
    exact ((hB i j).mul_prod (hB i j)).const_mul _
  have horth (i j : res.ι) : (∫ x, B i j x ∂μ) = if i = j then 1 else 0 := by
    have h := (orthonormal_iff_ite.mp res.b.orthonormal) i j
    rw [L2.inner_def] at h
    simpa only [B, RCLike.inner_apply, RCLike.conj_to_real, mul_comm (res.b j _) (res.b i _)] using h
  have hcross (i j : res.ι) : (∫ z, K i z * K j z ∂μ.prod μ) =
      if i = j then res.lam i ^ 2 else 0 := by
    simp_rw [hprod, integral_const_mul, integral_prod_mul, horth]
    split_ifs with hij <;> simp [hij, pow_two]
  have hexpand (z : Phase × Phase) :
      (varSupProcKernel P t k z.1 z.2)^2 = ∑ i ∈ F, ∑ j ∈ F, K i z * K j z := by
    change (∑ i ∈ F, K i z)^2 = _
    rw [pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
  have hinner (i : res.ι) : (∫ z, ∑ j ∈ F, K i z * K j z ∂μ.prod μ) =
      ∑ j ∈ F, if i = j then res.lam i ^ 2 else 0 := by
    rw [integral_finsetSum F (fun j _ => hi i j)]
    simp only [hcross]
  change (∫ p, (varSupProcKernel P t k p.1 p.2)^2 ∂μ.prod μ) =
    ∑ i ∈ F, res.lam i ^ 2
  calc
    _ = ∫ z, ∑ i ∈ F, ∑ j ∈ F, K i z * K j z ∂μ.prod μ := by
      simp_rw [hexpand]
    _ = ∑ i ∈ F, ∑ j ∈ F, if i = j then res.lam i ^ 2 else 0 := by
      rw [integral_finsetSum F (fun i _ => integrable_finsetSum F (fun j _ => hi i j))]
      simp only [hinner]
    _ = _ := by
      refine Finset.sum_congr rfl fun i hiF => ?_
      simp [Finset.sum_ite_eq, hiF]

end RieszChaos.ProofsB
