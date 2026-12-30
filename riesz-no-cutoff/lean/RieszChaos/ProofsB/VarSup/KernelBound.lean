module

public import RieszChaos.Proofs.KernelHS

/-! # Quantitative kernel-to-operator Hilbert–Schmidt bound -/

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory RieszChaos.Proofs

/-- The squared norm of a represented operator is bounded by the squared
`L²` norm of its kernel. -/
theorem varSup_kernel_bound {X : Type} [MeasurableSpace X] {μ : Measure X}
    [SFinite μ] {K : X → X → ℝ} (hK : IsHilbertSchmidtKernel μ K)
    {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hT : RepresentsIntegralOperator K T) (ht : IsHilbertSchmidt T) :
    hsNormSq T ht ≤ kernelHSNormSq μ K := by
  rw [hsNormSq_eq_tsum]
  apply (hsBasis_summable T ht).tsum_le_of_sum_le
  let b := hsBasis T ht
  have hK2 : Integrable (fun p : X × X => K p.1 p.2 ^ 2) (μ.prod μ) := by
    simpa [Function.uncurry] using hK.integrable_sq
  have hint : Integrable (fun x : X => ∫ y, K x y ^ 2 ∂μ) μ :=
    hK2.integral_prod_left
  intro s
  change ∑ i ∈ s, ‖T (b i)‖ ^ 2 ≤ _
  have hf : ∀ i ∈ s, Integrable (fun x => ((T (b i) : X → ℝ) x) ^ 2) μ :=
    fun i _ => (Lp.memLp (T (b i))).integrable_sq
  have hnorm (i) : ‖T (b i)‖ ^ 2 = ∫ x, ((T (b i) : X → ℝ) x) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards with x
    simp [sq]
  rw [Finset.sum_congr rfl (fun i _ => hnorm i), ← integral_finsetSum s hf,
    kernelHSNormSq_eq_iterated K hK]
  apply integral_mono_ae (integrable_finsetSum s hf) hint
  have hae : ∀ᵐ x ∂μ, ∀ i ∈ s,
      (T (b i) : X → ℝ) x = ∫ y, K x y * (b i : X → ℝ) y ∂μ :=
    (Filter.eventually_all_finset s).2 (fun i _ => hT (b i))
  filter_upwards [op_ae_memLp_section hK, hae] with x hx hc
  exact op_sum_sq_le_of_section b.orthonormal s x hx (fun i => (T (b i) : X → ℝ) x) hc

end RieszChaos.ProofsB
