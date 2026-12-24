module

public import RieszChaos.Infra.Schatten
public import RieszChaos.Proofs.KernelHS

/-!
# Norm comparison for integral operators and their kernels

`Proofs/KernelHS.lean` proves that a bounded operator represented by a
Hilbert--Schmidt kernel is Hilbert--Schmidt, but does not record the norm
bound. This module adds the quantitative bound
`‖T‖_HS ≤ ‖K‖_{L²(μ×μ)}`, which is needed to transfer the shell
kernel bound of TeX 440--460 to the Hilbert--Schmidt norm hypothesis of the
abstract Volterra theorem.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped InnerProduct InnerProductSpace ENNReal

namespace RieszChaos.ProofsB

open RieszChaos
open RieszChaos.Proofs

universe u

section KernelNorm

private lemma kernelNorm_hsNorm_eq_sqrt_tsum_along {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ι : Type*} (b : HilbertBasis ι ℝ E) (A : E →L[ℝ] E) (hA : IsHilbertSchmidt A)
    (hb : Summable fun i => ‖A (b i)‖ ^ 2) :
    hsNorm A hA = Real.sqrt (∑' i, ‖A (b i)‖ ^ 2) := by
  rw [hsNorm, hsNormSq]
  congr 1
  exact hsNormSqAlong_eq_of_basis (hsBasis A hA) b A (hsBasis_summable A hA) hb

variable {X : Type*} [MeasurableSpace X]

/-- Norm form of the kernel-to-operator Hilbert--Schmidt bridge: a bounded
operator represented by a Hilbert--Schmidt kernel has Hilbert--Schmidt norm
at most the kernel `L²(μ × μ)` norm. -/
theorem hsNorm_le_kernelHSNorm_of_representsIntegralOperator
    {μ : Measure X} [SFinite μ] {K : X → X → ℝ} (hK : IsHilbertSchmidtKernel μ K)
    {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hT : RepresentsIntegralOperator K T)
    (hHS : IsHilbertSchmidt T) :
    hsNorm T hHS ≤ kernelHSNorm μ K := by
  classical
  obtain ⟨w, b, -⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := Lp ℝ 2 μ)
  have hK2 : Integrable (fun p : X × X => K p.1 p.2 ^ 2) (μ.prod μ) := by
    simpa [Function.uncurry] using hK.integrable_sq
  have hint : Integrable (fun x : X => ∫ y, K x y ^ 2 ∂μ) μ :=
    hK2.integral_prod_left
  have hsumle : ∀ s : Finset w, ∑ i ∈ s, ‖T (b i)‖ ^ 2 ≤ kernelHSNormSq μ K := by
    intro s
    have hf : ∀ i ∈ s, Integrable (fun x => ((T (b i) : X → ℝ) x) ^ 2) μ :=
      fun i _ => (Lp.memLp (T (b i))).integrable_sq
    have hnorm : ∀ i, ‖T (b i)‖ ^ 2 = ∫ x, ((T (b i) : X → ℝ) x) ^ 2 ∂μ := by
      intro i
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards with x
      simp [sq]
    rw [Finset.sum_congr rfl (fun i _ => hnorm i), ← integral_finsetSum s hf,
      kernelHSNormSq_eq_iterated K hK]
    apply integral_mono_ae (integrable_finsetSum s hf) hint
    have hae1 : ∀ᵐ x ∂μ, MemLp (K x) 2 μ := op_ae_memLp_section hK
    have hae2 : ∀ᵐ x ∂μ, ∀ i ∈ s,
        (T (b i) : X → ℝ) x = ∫ y, K x y * (b i : X → ℝ) y ∂μ :=
      (Filter.eventually_all_finset s).2 (fun i _ => hT (b i))
    filter_upwards [hae1, hae2] with x hx1 hx2
    exact op_sum_sq_le_of_section b.orthonormal s x hx1
      (fun i => (T (b i) : X → ℝ) x) hx2
  have hsummL : Summable fun i => ‖T (b i)‖ ^ 2 :=
    summable_of_sum_le (c := kernelHSNormSq μ K) (fun i => sq_nonneg _) hsumle
  have htsum_le : (∑' i, ‖T (b i)‖ ^ 2) ≤ kernelHSNormSq μ K :=
    Real.tsum_le_of_sum_le (f := fun i => ‖T (b i)‖ ^ 2)
      (c := kernelHSNormSq μ K) (fun i => sq_nonneg _) hsumle
  have hnorm_eq : hsNorm T hHS = Real.sqrt (∑' i, ‖T (b i)‖ ^ 2) :=
    kernelNorm_hsNorm_eq_sqrt_tsum_along b T hHS hsummL
  rw [hnorm_eq, kernelHSNorm]
  exact Real.sqrt_le_sqrt htsum_le

end KernelNorm

end RieszChaos.ProofsB
