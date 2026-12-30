module

public import RieszChaos.ProofsB.ZeroSub.ZscDiag
public import RieszChaos.ProofsB.I1Compare.Trunc
public import RieszChaos.ProofsB.Lead.KrnHS

/-! # The finite spectral likelihood kernel represents the threshold truncation -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

theorem zsc_spectral_kernel_rep (D : LinearisedData α T f)
    (rs : ∀ t, t ∈ profileTimeInterval T → HasSpectralResolution (A_t D.Ufam t))
    (t : processTimeInterval T) (k : ℕ) :
    RepresentsIntegralOperator (zsc_spectral_kernel D rs t k) (I1.truncOp (zsc_res D rs t) k) := by
  classical
  intro x
  let μ := vlasovMeasure f 0
  let r := zsc_res D rs t
  let I := ↥(thresholdFinset r k)
  let b (i : I) : Lp ℝ 2 μ := r.b i
  let c (i : I) := r.lam i * ⟪b i,x⟫_ℝ
  have he : I1.truncOp r k x = ∑ i : I, c i • b i := by
    rw [I1.truncOp, I1.finiteOp_apply]
    simp only [c, b, smul_smul]
    rfl
  rw [he]
  have hc : ∀ᵐ z ∂μ, ∀ i : I, ((c i • b i : Lp ℝ 2 μ) : Phase → ℝ) z =
      c i * b i z := ae_all_iff.mpr fun i => Lp.coeFn_smul (c i) (b i)
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i : I => c i • b i), hc]
    with z hz hz' 
  have hk (y : Phase) : zsc_spectral_kernel D rs t k z y * x y =
      ∑ i : I, (r.lam i * b i z) * (b i y * x y) := by
    rw [show zsc_spectral_kernel D rs t k z y =
        ∑ i : I, r.lam i * (b i z * b i y) from (Finset.sum_coe_sort _ _).symm,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hi (i : I) : Integrable (fun y => (r.lam i * b i z) * (b i y * x y)) μ :=
    ((Lp.memLp (b i)).integrable_mul (Lp.memLp x)).const_mul _
  simp_rw [hk]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  change (↑(∑ i : I, c i • b i) : Phase → ℝ) z = _
  rw [hz]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hz' i]
  have hj : (∫ y, b i y * x y ∂μ) = ⟪b i,x⟫_ℝ := by
    rw [L2.inner_def]
    simp only [RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
  rw [integral_const_mul, hj]
  change (r.lam i * ⟪b i,x⟫_ℝ) * b i z = _
  ring

theorem zsc_spectral_kernel_mem (D : LinearisedData α T f)
    (rs : ∀ t, t ∈ profileTimeInterval T → HasSpectralResolution (A_t D.Ufam t))
    (t : processTimeInterval T) (k : ℕ) :
    IsHilbertSchmidtKernel (vlasovMeasure f 0) (zsc_spectral_kernel D rs t k) := by
  classical
  let μ := vlasovMeasure f 0
  let r := zsc_res D rs t
  let b (i : r.ι) : Lp ℝ 2 μ := r.b i
  let K (i : r.ι) (p : Phase × Phase) := b i p.1 * b i p.2
  have hm (i : r.ι) : Measurable (K i) :=
    (((Lp.stronglyMeasurable (b i)).measurable.comp measurable_fst).mul
      ((Lp.stronglyMeasurable (b i)).measurable.comp measurable_snd))
  have h2 (i : r.ι) : MemLp (K i) 2 (μ.prod μ) := by
    apply (memLp_two_iff_integrable_sq (hm i).aestronglyMeasurable).mpr
    simp only [K, mul_pow]
    exact (Lp.memLp (b i)).integrable_sq.mul_prod (Lp.memLp (b i)).integrable_sq
  change MemLp (fun p => ∑ i ∈ thresholdFinset r k, r.lam i * K i p) 2 (μ.prod μ)
  exact memLp_finsetSum _ (fun i _ => (h2 i).const_mul _)

#print axioms zsc_spectral_kernel_rep
#print axioms zsc_spectral_kernel_mem

end RieszChaos.ProofsB
