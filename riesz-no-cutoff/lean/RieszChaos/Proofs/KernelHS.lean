module

public import RieszChaos.Infra.Schatten

/-!
# Proof of the kernel-to-Hilbert–Schmidt bridge (task 1)

Proves `isHilbertSchmidt_of_representsIntegralOperator_proof`, the proof of the
frozen statement `isHilbertSchmidt_of_representsIntegralOperator` of
`RieszChaos/Infra/Schatten.lean`. Route: a Hilbert basis `b` of `L²(μ)`;
for a.e. `x` the section `K x ·` lies in `L²(μ)`, and `(T b_i)(x)` is the
inner product of `b_i` with that section. Bessel's inequality for finite sets
of indices, integrated in `x`, bounds every finite partial sum of `‖T b_i‖²`
by `∫∫ K²`.
-/

@[expose] public section

namespace RieszChaos.Proofs

open MeasureTheory Filter

variable {X : Type*} [MeasurableSpace X]

/-- For a Hilbert–Schmidt kernel, the section `K x ·` lies in `L²(μ)` for
`μ`-almost every `x`. -/
theorem op_ae_memLp_section {μ : Measure X} [SFinite μ] {K : X → X → ℝ}
    (hK : IsHilbertSchmidtKernel μ K) :
    ∀ᵐ x ∂μ, MemLp (K x) 2 μ := by
  have hsq : Integrable (fun p : X × X => K p.1 p.2 ^ 2) (μ.prod μ) := by
    simpa [Function.uncurry] using hK.integrable_sq
  have hmeas : AEStronglyMeasurable (fun p : X × X => K p.1 p.2) (μ.prod μ) :=
    hK.aestronglyMeasurable
  filter_upwards [hsq.prod_right_ae, hmeas.prodMk_left] with x hx1 hx2
  exact (memLp_two_iff_integrable_sq hx2).2 hx1

/-- Bessel's inequality for one section. If `v` is orthonormal in `L²(μ)`, the
section `K x ·` is in `L²(μ)`, and `c i` is the integral `∫ K x y * v i y`,
then `∑_{i ∈ s} (c i)² ≤ ∫ K x y²`. -/
theorem op_sum_sq_le_of_section {μ : Measure X} {K : X → X → ℝ}
    {ι : Type*} {v : ι → Lp ℝ 2 μ} (hv : Orthonormal ℝ v) (s : Finset ι) (x : X)
    (hx : MemLp (K x) 2 μ) (c : ι → ℝ)
    (hc : ∀ i ∈ s, c i = ∫ y, K x y * (v i : X → ℝ) y ∂μ) :
    ∑ i ∈ s, c i ^ 2 ≤ ∫ y, K x y ^ 2 ∂μ := by
  set v0 : Lp ℝ 2 μ := hx.toLp (K x) with hv0
  have hinner : ∀ i, inner ℝ (v i) v0 = ∫ y, K x y * (v i : X → ℝ) y ∂μ := by
    intro i
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hx.coeFn_toLp] with y hy
    rw [hy]
    simp
  have hB : ∑ i ∈ s, ‖inner ℝ (v i) v0‖ ^ 2 ≤ ‖v0‖ ^ 2 := Orthonormal.sum_inner_products_le v0 hv
  have hnorm : ‖v0‖ ^ 2 = ∫ y, K x y ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hx.coeFn_toLp] with y hy
    rw [hy]
    simp [sq]
  calc ∑ i ∈ s, c i ^ 2 = ∑ i ∈ s, ‖inner ℝ (v i) v0‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hinner i, ← hc i hi, Real.norm_eq_abs, sq_abs]
    _ ≤ ‖v0‖ ^ 2 := hB
    _ = ∫ y, K x y ^ 2 ∂μ := hnorm

/-- **Task 1 proof.** If `K` is a Hilbert–Schmidt kernel on `μ.prod μ` and `T`
is a bounded operator on `L²(μ)` represented by `K`, then `T` is
Hilbert–Schmidt. -/
theorem isHilbertSchmidt_of_representsIntegralOperator_proof {μ : Measure X} [SFinite μ]
    {K : X → X → ℝ} (hK : IsHilbertSchmidtKernel μ K)
    {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hT : RepresentsIntegralOperator K T) :
    IsHilbertSchmidt T := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := Lp ℝ 2 μ)
  refine ⟨w, b, ?_⟩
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
    exact op_sum_sq_le_of_section b.orthonormal s x hx1 (fun i => (T (b i) : X → ℝ) x) hx2
  exact summable_of_sum_le (fun i => sq_nonneg _) hsumle

/-- A product of a Hilbert–Schmidt kernel with `f(y) g(x)`, `f, g ∈ L²(μ)`, is
integrable on `μ.prod μ` (Hölder with exponents `2, 2`). -/
theorem op_integrable_kernel_mul {μ : Measure X} [SFinite μ] {K : X → X → ℝ}
    (hK : IsHilbertSchmidtKernel μ K) (f g : Lp ℝ 2 μ) :
    Integrable (fun p : X × X => K p.1 p.2 * f p.2 * g p.1) (μ.prod μ) := by
  have : ENNReal.HolderTriple 2 2 1 := by
    have h := ENNReal.HolderTriple.of (2 : ENNReal) 2
    rwa [ENNReal.inv_two_add_inv_two, inv_one] at h
  have hKm : MemLp (fun p : X × X => K p.1 p.2) 2 (μ.prod μ) := hK
  have hH : MemLp (fun p : X × X => f p.2 * g p.1) 2 (μ.prod μ) := by
    have hm : AEStronglyMeasurable (fun p : X × X => (f : X → ℝ) p.2 * (g : X → ℝ) p.1)
        (μ.prod μ) :=
      (Lp.aestronglyMeasurable f).comp_snd.mul (Lp.aestronglyMeasurable g).comp_fst
    rw [memLp_two_iff_integrable_sq hm]
    have h := (Lp.memLp g).integrable_sq.mul_prod (Lp.memLp f).integrable_sq
    exact h.congr (ae_of_all _ fun p => by dsimp only; ring)
  have hmul := hKm.integrable_mul hH
  exact hmul.congr (ae_of_all _ fun p => by simp only [Pi.mul_apply]; ring)

/-- Fubini identity for an integral operator: if the kernel integrand
`K(x,y) f(y) g(x)` is integrable on `μ.prod μ`, then
`⟪T f, g⟫ = ∫∫ K(x,y) f(y) g(x)`. -/
theorem op_inner_eq_integral {μ : Measure X} [SFinite μ] {K : X → X → ℝ}
    {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hT : RepresentsIntegralOperator K T)
    (f g : Lp ℝ 2 μ)
    (hint : Integrable (fun p : X × X => K p.1 p.2 * f p.2 * g p.1) (μ.prod μ)) :
    inner ℝ (T f) g = ∫ p, K p.1 p.2 * f p.2 * g p.1 ∂(μ.prod μ) := by
  rw [L2.inner_def, integral_prod _ hint]
  apply integral_congr_ae
  filter_upwards [hT f] with x hx
  rw [hx, integral_mul_const]
  simp [mul_comm]

/-- **Task 2 proof.** A symmetric Hilbert–Schmidt kernel represents a
self-adjoint operator. -/
theorem isSelfAdjoint_of_representsIntegralOperator_proof {μ : Measure X} [SFinite μ]
    {K : X → X → ℝ} (hK : IsHilbertSchmidtKernel μ K) (hKsym : IsSymmetricKernel μ K)
    {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hT : RepresentsIntegralOperator K T) :
    IsSelfAdjoint T := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro f g
  have hint := op_integrable_kernel_mul hK f g
  rw [op_inner_eq_integral hT f g hint, ← real_inner_comm f (T g),
    op_inner_eq_integral hT g f (op_integrable_kernel_mul hK g f)]
  have h1 := integral_prod_swap (μ := μ) (ν := μ)
    (fun z : X × X => K z.1 z.2 * f z.2 * g z.1)
  have h2 : ∫ z : X × X, K z.2 z.1 * f z.1 * g z.2 ∂(μ.prod μ)
      = ∫ z : X × X, K z.1 z.2 * f z.1 * g z.2 ∂(μ.prod μ) :=
    integral_congr_ae (by
      filter_upwards [hKsym] with p hp
      rw [hp])
  exact h1.symm.trans (h2.trans (integral_congr_ae (ae_of_all _ fun p => by ring)))

end RieszChaos.Proofs
