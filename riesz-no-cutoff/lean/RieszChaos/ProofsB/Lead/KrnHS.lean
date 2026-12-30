module

public import RieszChaos.Proofs.KernelHS
public import RieszChaos.ProofsB.SchattenReduction
public import RieszChaos.ProofsB.SigmaReduction
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.Topology.Bases
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Normed.Group.Real

/-! # Kernel Hilbert–Schmidt norm equals the kernel L² norm (Theorem 1)

For a probability (more generally `SFinite`) measure `μ` on a countably generated
measurable space, a kernel `K` with `MemLp (uncurry K) 2 (μ.prod μ)` representing a
Hilbert–Schmidt operator `T` on `L²(μ)` satisfies `hsNorm T ^ 2 = ∫ K²`.
The inequality `≤` is `varSup_kernel_bound`; the equality is proved here by Parseval
in the basis, integrated against `μ`, using countability of Hilbert bases of `L²(μ)`. -/

@[expose] public section

open MeasureTheory Filter
open scoped InnerProduct

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

variable {X : Type*} [MeasurableSpace X]

/-- `L²(μ)` is separable when `X` is countably generated and `μ` is `SFinite`. -/
theorem krn_separable_Lp (μ : Measure X) [SFinite μ]
    [MeasurableSpace.CountablyGenerated X] :
    TopologicalSpace.SeparableSpace (Lp ℝ 2 μ) := by
  haveI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  haveI : IsSeparable μ := inferInstance
  haveI : SecondCountableTopology (Lp ℝ 2 μ) := Lp.SecondCountableTopology
  exact inferInstance

/-- Every Hilbert basis of `L²(μ)` is countable. -/
theorem krn_countable_index {μ : Measure X} [SFinite μ]
    [MeasurableSpace.CountablyGenerated X] {ι : Type*}
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) : Countable ι := by
  haveI := krn_separable_Lp μ
  refine Pairwise.countable_of_isOpen_disjoint
    (s := fun i => Metric.ball (b i : Lp ℝ 2 μ) (1 / 2))
    ?_ (fun i => Metric.isOpen_ball) (fun i => ⟨b i, Metric.mem_ball_self (by norm_num)⟩)
  intro i j hij
  have hinner : inner ℝ (b i : Lp ℝ 2 μ) (b j) = 0 := b.orthonormal.2 hij
  have hsq : ‖(b i : Lp ℝ 2 μ) - b j‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real, b.orthonormal.1 i, b.orthonormal.1 j, hinner]
    norm_num
  have hge : 1 ≤ ‖(b i : Lp ℝ 2 μ) - b j‖ := by
    nlinarith [norm_nonneg ((b i : Lp ℝ 2 μ) - b j)]
  exact Metric.ball_disjoint_ball (by rw [dist_eq_norm]; linarith)

/-- Norm of a section of the kernel viewed in `L²(μ)`. -/
theorem krn_norm_section {μ : Measure X} {K : X → X → ℝ} {x : X} (hx : MemLp (K x) 2 μ) :
    ‖hx.toLp (K x)‖ ^ 2 = ∫ y, K x y ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hx.coeFn_toLp] with y hy
  rw [hy]
  simp [sq]

/-- Inner product of a basis vector with a kernel section. -/
theorem krn_inner_section {μ : Measure X} {K : X → X → ℝ} {x : X} (hx : MemLp (K x) 2 μ)
    (e : Lp ℝ 2 μ) :
    inner ℝ e (hx.toLp (K x)) = ∫ y, K x y * (e : X → ℝ) y ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hx.coeFn_toLp] with y hy
  rw [hy]
  simp

/-- Exact tsum identity for an arbitrary Hilbert basis of `L²(μ)`:
`∑ᵢ ‖T bᵢ‖² = ∫∫ K²`, under summability of the squared norms. -/
theorem krn_tsum_sq_eq {μ : Measure X} [SFinite μ] [MeasurableSpace.CountablyGenerated X]
    {K : X → X → ℝ} (hK : IsHilbertSchmidtKernel μ K)
    {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hT : RepresentsIntegralOperator K T)
    {ι : Type*} (b : HilbertBasis ι ℝ (Lp ℝ 2 μ))
    (hs : Summable fun i => ‖T (b i)‖ ^ 2) :
    ∑' i, ‖T (b i)‖ ^ 2 = ∫ p, K p.1 p.2 ^ 2 ∂(μ.prod μ) := by
  haveI : Countable ι := krn_countable_index b
  have hK2 : Integrable (fun p : X × X => K p.1 p.2 ^ 2) (μ.prod μ) := by
    simpa [Function.uncurry] using hK.integrable_sq
  have hae1 : ∀ᵐ x ∂μ, MemLp (K x) 2 μ := op_ae_memLp_section hK
  have hae2 : ∀ᵐ x ∂μ, ∀ i, (T (b i) : X → ℝ) x = ∫ y, K x y * (b i : X → ℝ) y ∂μ :=
    ae_all_iff.2 fun i => hT (b i)
  have hpt : ∀ᵐ x ∂μ, ∑' i, ((T (b i) : X → ℝ) x) ^ 2 = ∫ y, K x y ^ 2 ∂μ := by
    filter_upwards [hae1, hae2] with x hx1 hx2
    have hfun : ∀ i, ((T (b i) : X → ℝ) x) ^ 2 =
        inner ℝ (hx1.toLp (K x)) (b i) * inner ℝ (b i) (hx1.toLp (K x)) := by
      intro i
      rw [hx2 i, ← krn_inner_section hx1 (b i), real_inner_comm (b i) (hx1.toLp (K x))]
      ring
    rw [tsum_congr hfun, b.tsum_inner_mul_inner, real_inner_self_eq_norm_sq,
      krn_norm_section hx1]
  have hnorm : ∀ i, ‖T (b i)‖ ^ 2 = ∫ x, ((T (b i) : X → ℝ) x) ^ 2 ∂μ := by
    intro i
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards with x
    simp [sq]
  have hintF : ∀ i, Integrable (fun x => ((T (b i) : X → ℝ) x) ^ 2) μ :=
    fun i => (Lp.memLp (T (b i))).integrable_sq
  have hmeas : ∀ i, AEStronglyMeasurable (fun x => ((T (b i) : X → ℝ) x) ^ 2) μ :=
    fun i => (hintF i).aestronglyMeasurable
  have hfin : ∀ i, ∫⁻ x, ‖((T (b i) : X → ℝ) x) ^ 2‖ₑ ∂μ = ENNReal.ofReal (‖T (b i)‖ ^ 2) := by
    intro i
    rw [hnorm i, ofReal_integral_eq_lintegral_ofReal (hintF i)
      (ae_of_all _ fun x => sq_nonneg _)]
    exact lintegral_congr fun x => Real.eNorm_eq_ofReal (sq_nonneg _)
  have hsum : ∑' i, ∫⁻ x, ‖((T (b i) : X → ℝ) x) ^ 2‖ₑ ∂μ ≠ ⊤ := by
    simp only [hfin]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) hs]
    exact ENNReal.ofReal_ne_top
  have hmain : ∫ x, ∑' i, ((T (b i) : X → ℝ) x) ^ 2 ∂μ = ∑' i, ‖T (b i)‖ ^ 2 := by
    rw [integral_tsum hmeas hsum]
    exact tsum_congr fun i => (hnorm i).symm
  rw [← hmain, integral_congr_ae hpt]
  exact (kernelHSNormSq_eq_iterated K hK).symm

/-- **Theorem 1 (equality).** For a kernel `K` in `L²(μ × μ)` representing a
Hilbert–Schmidt operator `T` on `L²(μ)`, the squared Hilbert–Schmidt norm of `T` equals
`∫∫ K(x,y)² dμ(x) dμ(y)`. -/
theorem krn_hsNorm_sq_eq {μ : Measure X} [SFinite μ] [MeasurableSpace.CountablyGenerated X]
    {K : X → X → ℝ} (hK : MemLp (Function.uncurry K) 2 (μ.prod μ))
    {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hT : RepresentsIntegralOperator K T)
    (h : IsHilbertSchmidt T) :
    hsNorm T h ^ 2 = ∫ p, (K p.1 p.2) ^ 2 ∂(μ.prod μ) := by
  rw [hsNorm_sq, hsNormSq_eq_tsum]
  exact krn_tsum_sq_eq hK hT (hsBasis T h) (hsBasis_summable T h)

/-- Diagonal Hilbert–Schmidt inner product along an arbitrary basis. -/
theorem krn_hsInner_self {μ : Measure X} [SFinite μ] [MeasurableSpace.CountablyGenerated X]
    {K : X → X → ℝ} (hK : IsHilbertSchmidtKernel μ K)
    {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hT : RepresentsIntegralOperator K T)
    {ι : Type*} (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (hU : IsHilbertSchmidt T) :
    hsInner b T T = ∫ p, K p.1 p.2 ^ 2 ∂(μ.prod μ) :=
  (tsum_congr fun i => real_inner_self_eq_norm_sq _).trans
    (krn_tsum_sq_eq hK hT b (ps_IsHilbertSchmidt_summable_along hU b))

/-- Symmetry of the Hilbert–Schmidt inner product. -/
theorem krn_hsInner_comm {μ : Measure X} {ι : Type*} (b : HilbertBasis ι ℝ (Lp ℝ 2 μ))
    (U V : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) :
    hsInner b U V = hsInner b V U :=
  tsum_congr fun i => (real_inner_comm _ _).symm

/-- Integrability of `K₁(x,y) f(y)` in `y`, for a.e. `x`. -/
theorem krn_section_integrable {μ : Measure X} [SFinite μ] {K : X → X → ℝ}
    (hK : IsHilbertSchmidtKernel μ K) (f : Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, Integrable (fun y => K x y * (f : X → ℝ) y) μ := by
  have : ENNReal.HolderTriple 2 2 1 := by
    have h := ENNReal.HolderTriple.of (2 : ENNReal) 2
    rwa [ENNReal.inv_two_add_inv_two, inv_one] at h
  filter_upwards [op_ae_memLp_section hK] with x hx
  exact MemLp.integrable_mul hx (Lp.memLp f)

/-- Integrability of the product of two kernels on `μ × μ`. -/
theorem krn_integrable_mul_kernel {μ : Measure X} [SFinite μ] {K₁ K₂ : X → X → ℝ}
    (hK₁ : IsHilbertSchmidtKernel μ K₁) (hK₂ : IsHilbertSchmidtKernel μ K₂) :
    Integrable (fun p : X × X => K₁ p.1 p.2 * K₂ p.1 p.2) (μ.prod μ) := by
  have : ENNReal.HolderTriple 2 2 1 := by
    have h := ENNReal.HolderTriple.of (2 : ENNReal) 2
    rwa [ENNReal.inv_two_add_inv_two, inv_one] at h
  have h1 : MemLp (fun p : X × X => K₁ p.1 p.2) 2 (μ.prod μ) := hK₁
  have h2 : MemLp (fun p : X × X => K₂ p.1 p.2) 2 (μ.prod μ) := hK₂
  exact h1.integrable_mul h2

/-- The sum of two represented operators is represented by the sum of kernels. -/
theorem krn_represents_add {μ : Measure X} [SFinite μ] {K₁ K₂ : X → X → ℝ}
    (hK₁ : IsHilbertSchmidtKernel μ K₁) (hK₂ : IsHilbertSchmidtKernel μ K₂)
    {T₁ T₂ : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hT₁ : RepresentsIntegralOperator K₁ T₁)
    (hT₂ : RepresentsIntegralOperator K₂ T₂) :
    RepresentsIntegralOperator (fun x y => K₁ x y + K₂ x y) (T₁ + T₂) := by
  intro f
  filter_upwards [hT₁ f, hT₂ f, krn_section_integrable hK₁ f, krn_section_integrable hK₂ f,
    Lp.coeFn_add (T₁ f) (T₂ f)] with x h1 h2 i1 i2 h3
  rw [show (T₁ + T₂) f = T₁ f + T₂ f from rfl, h3, Pi.add_apply, h1, h2, ← integral_add i1 i2]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  show K₁ x y * (f : X → ℝ) y + K₂ x y * (f : X → ℝ) y = (K₁ x y + K₂ x y) * (f : X → ℝ) y
  ring

/-- **Polarised form.** For Hilbert–Schmidt operators represented by kernels in
`L²(μ × μ)`, the Hilbert–Schmidt inner product along any Hilbert basis is
`∫∫ K₁ K₂`. -/
theorem krn_hsInner_eq {μ : Measure X} [SFinite μ] [MeasurableSpace.CountablyGenerated X]
    {K₁ K₂ : X → X → ℝ} (hK₁ : IsHilbertSchmidtKernel μ K₁)
    (hK₂ : IsHilbertSchmidtKernel μ K₂)
    {T₁ T₂ : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hT₁ : RepresentsIntegralOperator K₁ T₁)
    (hT₂ : RepresentsIntegralOperator K₂ T₂) {ι : Type*}
    (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (h₁ : IsHilbertSchmidt T₁) (h₂ : IsHilbertSchmidt T₂) :
    hsInner b T₁ T₂ = ∫ p, K₁ p.1 p.2 * K₂ p.1 p.2 ∂(μ.prod μ) := by
  have hK₃ : IsHilbertSchmidtKernel μ (fun x y => K₁ x y + K₂ x y) :=
    MemLp.add hK₁ hK₂
  have hT₃ := krn_represents_add hK₁ hK₂ hT₁ hT₂
  have h₃ : IsHilbertSchmidt (T₁ + T₂) := isHilbertSchmidt_of_representsIntegralOperator_proof
    hK₃ hT₃
  have hA : hsInner b T₁ T₁ = ∫ p, K₁ p.1 p.2 ^ 2 ∂(μ.prod μ) := krn_hsInner_self hK₁ hT₁ b h₁
  have hB : hsInner b T₂ T₂ = ∫ p, K₂ p.1 p.2 ^ 2 ∂(μ.prod μ) := krn_hsInner_self hK₂ hT₂ b h₂
  have hC : hsInner b (T₁ + T₂) (T₁ + T₂) =
      ∫ p, (K₁ p.1 p.2 + K₂ p.1 p.2) ^ 2 ∂(μ.prod μ) :=
    krn_hsInner_self hK₃ hT₃ b h₃
  have e1 : hsInner b (T₁ + T₂) (T₁ + T₂) =
      hsInner b T₁ T₁ + hsInner b T₁ T₂ + (hsInner b T₂ T₁ + hsInner b T₂ T₂) := by
    rw [hsInner_add_left b h₁ h₂ h₃, hsInner_add_right b h₁ h₁ h₂,
      hsInner_add_right b h₂ h₁ h₂]
  have e2 : hsInner b T₂ T₁ = hsInner b T₁ T₂ := krn_hsInner_comm b T₂ T₁
  have i1 : Integrable (fun p : X × X => K₁ p.1 p.2 ^ 2) (μ.prod μ) := by
    simpa [Function.uncurry] using hK₁.integrable_sq
  have i2 : Integrable (fun p : X × X => K₂ p.1 p.2 ^ 2) (μ.prod μ) := by
    simpa [Function.uncurry] using hK₂.integrable_sq
  have i3 := krn_integrable_mul_kernel hK₁ hK₂
  have hsq : ∫ p, (K₁ p.1 p.2 + K₂ p.1 p.2) ^ 2 ∂(μ.prod μ) =
      ∫ p, K₁ p.1 p.2 ^ 2 ∂(μ.prod μ) + 2 * ∫ p, K₁ p.1 p.2 * K₂ p.1 p.2 ∂(μ.prod μ)
        + ∫ p, K₂ p.1 p.2 ^ 2 ∂(μ.prod μ) := by
    have hpt : (fun p : X × X => (K₁ p.1 p.2 + K₂ p.1 p.2) ^ 2) =
        fun p => (K₁ p.1 p.2 ^ 2 + 2 * (K₁ p.1 p.2 * K₂ p.1 p.2)) + K₂ p.1 p.2 ^ 2 := by
      funext p
      ring
    have j1 : Integrable (fun p : X × X => K₁ p.1 p.2 ^ 2 + 2 * (K₁ p.1 p.2 * K₂ p.1 p.2))
        (μ.prod μ) := i1.add (i3.const_mul 2)
    rw [hpt, integral_add j1 i2, integral_add i1 (i3.const_mul 2), integral_const_mul]
  linarith [e1, e2, hA, hB, hC, hsq]

end RieszChaos.ProofsB
