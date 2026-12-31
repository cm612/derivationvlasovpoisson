module

public import RieszChaos.Proofs.HSkernel
public import RieszChaos.Proofs.KernelHS
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space

/-! # zsp_3: Hilbert–Schmidt calculus for kernels with a square-integrable majorant

The kernels of the regularised backward data are not uniformly bounded (they carry the weights
`F_0^{-l}`), so the bounded-kernel lemmas of `Proofs/HSkernel` do not apply. Here a kernel `k`
with `|k z w| ≤ G(z,w)` and `G² ∈ L¹(μ ⊗ μ)` is handled directly:

* `zsp3_kernel_L2`, `zsp3_isHS`: the kernel is an `L²(μ⊗μ)` kernel and the operator is
  Hilbert–Schmidt;
* `zsp3_inner`: `⟪J T, J S⟫ = ∫∫ k l` (copy of `hk_inner` with the sections given);
* `zsp3_hlJ_continuousOn`: `s ↦ J(T_s)` is continuous by dominated convergence applied to
  `⟪J T_a, J T_b⟫ = ∫∫ k_a k_b`. -/

@[expose] public section

open MeasureTheory Filter Set RieszChaos.Proofs
open scoped ENNReal Topology InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

variable {μ : Measure Phase} [IsProbabilityMeasure μ]

/-- A kernel dominated by a square-integrable majorant is an `L²(μ ⊗ μ)` kernel. -/
theorem zsp3_kernel_L2 {k : Phase → Phase → ℝ} {G : Phase × Phase → ℝ}
    (hkm : Measurable (Function.uncurry k)) (hG : Integrable (fun p => G p ^ 2) (μ.prod μ))
    (hkG : ∀ p, |k p.1 p.2| ≤ G p) : IsHilbertSchmidtKernel μ k := by
  unfold IsHilbertSchmidtKernel
  rw [memLp_two_iff_integrable_sq hkm.aestronglyMeasurable]
  refine hG.mono' (hkm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  have h0 : 0 ≤ G p := (abs_nonneg _).trans (hkG p)
  show ‖Function.uncurry k p ^ 2‖ ≤ G p ^ 2
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h := hkG p
  have : |Function.uncurry k p| ≤ G p := h
  calc Function.uncurry k p ^ 2 = |Function.uncurry k p| ^ 2 := (sq_abs _).symm
    _ ≤ G p ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2

/-- An operator represented by a kernel with a square-integrable majorant is Hilbert–Schmidt. -/
theorem zsp3_isHS {k : Phase → Phase → ℝ} {G : Phase × Phase → ℝ}
    (hkm : Measurable (Function.uncurry k)) (hG : Integrable (fun p => G p ^ 2) (μ.prod μ))
    (hkG : ∀ p, |k p.1 p.2| ≤ G p) {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hT : RepresentsIntegralOperator k T) : IsHilbertSchmidt T :=
  isHilbertSchmidt_of_representsIntegralOperator_proof (zsp3_kernel_L2 hkm hG hkG) hT

/-- **Inner product formula** for kernels with square-integrable majorants whose sections lie in
`L²(μ)`: `⟪J T, J S⟫ = ∫ z, ∫ z', k z z' * l z z'`. (Copy of `hk_inner`.) -/
theorem zsp3_inner {ι : Type*} [Countable ι] (e : HilbertBasis ι ℝ (Lp ℝ 2 μ))
    {k l : Phase → Phase → ℝ} {G H : Phase × Phase → ℝ}
    (hkm : Measurable (Function.uncurry k)) (hG : Integrable (fun p => G p ^ 2) (μ.prod μ))
    (hkG : ∀ p, |k p.1 p.2| ≤ G p) (hk : ∀ z, MemLp (k z) 2 μ)
    (hlm : Measurable (Function.uncurry l)) (hH : Integrable (fun p => H p ^ 2) (μ.prod μ))
    (hlH : ∀ p, |l p.1 p.2| ≤ H p) (hl : ∀ z, MemLp (l z) 2 μ)
    {T S : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hT : RepresentsIntegralOperator k T)
    (hS : RepresentsIntegralOperator l S) :
    inner ℝ (hlJ e T) (hlJ e S) = ∫ z, ∫ z', k z z' * l z z' ∂μ ∂μ := by
  have hTH := zsp3_isHS hkm hG hkG hT
  have hSH := zsp3_isHS hlm hH hlH hS
  set F : ι → Phase → ℝ := fun i z => inner ℝ ((T (e i)) z) ((S (e i)) z) with hF
  have hF_int : ∀ i, Integrable (F i) μ := fun i => L2.integrable_inner (T (e i)) (S (e i))
  -- the pointwise Parseval identity, almost everywhere in `z`
  have hpt : ∀ᵐ z ∂μ, ∀ i, F i z =
      inner ℝ (hk_vec k hk z) (e i) * inner ℝ (e i) (hk_vec l hl z) := by
    filter_upwards [ae_all_iff.2 (fun i => hT (e i)), ae_all_iff.2 (fun i => hS (e i))]
      with z h1 h2 i
    simp only [hF]
    rw [h1 i, h2 i, ← hk_inner_vec k hk z (e i), ← hk_inner_vec l hl z (e i),
      hk_inner_real, real_inner_comm (e i) (hk_vec k hk z)]
  -- the integrand is dominated in `L¹` by summable terms (Cauchy–Schwarz via AM–GM)
  have hF_sum : Summable fun i => ∫ z, ‖F i z‖ ∂μ := by
    have hbound : Summable fun i => (‖(T (e i))‖ ^ 2 + ‖(S (e i))‖ ^ 2) / 2 :=
      ((hl_summable hTH e).add (hl_summable hSH e)).div_const 2
    refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun z => norm_nonneg _)
      (fun i => ?_) hbound
    have hsq1 : Integrable (fun z => (T (e i) : Phase → ℝ) z ^ 2) μ :=
      (Lp.memLp (T (e i))).integrable_sq
    have hsq2 : Integrable (fun z => (S (e i) : Phase → ℝ) z ^ 2) μ :=
      (Lp.memLp (S (e i))).integrable_sq
    calc ∫ z, ‖F i z‖ ∂μ
        ≤ ∫ z, ((T (e i) : Phase → ℝ) z ^ 2 + (S (e i) : Phase → ℝ) z ^ 2) / 2 ∂μ := by
          refine integral_mono (hF_int i).norm (((hsq1.add hsq2)).div_const 2) (fun z => ?_)
          simp only [F, hk_inner_real, Real.norm_eq_abs, abs_mul]
          nlinarith [sq_nonneg (|(T (e i) : Phase → ℝ) z| - |(S (e i) : Phase → ℝ) z|),
            sq_abs ((T (e i) : Phase → ℝ) z), sq_abs ((S (e i) : Phase → ℝ) z)]
      _ = (‖(T (e i))‖ ^ 2 + ‖(S (e i))‖ ^ 2) / 2 := by
          rw [integral_div, integral_add hsq1 hsq2, ← hk_norm_L2, ← hk_norm_L2]
  have hsum_eq : ∑' i, inner ℝ (T (e i)) (S (e i)) = ∫ z, ∑' i, F i z ∂μ := by
    rw [← (hasSum_integral_of_summable_integral_norm hF_int hF_sum).tsum_eq]
    exact tsum_congr fun i => (L2.inner_def _ _).symm
  rw [hl_inner_eq_tsum hTH hSH e, hsum_eq]
  refine integral_congr_ae ?_
  filter_upwards [hpt] with z hz
  rw [tsum_congr hz, HilbertBasis.tsum_inner_mul_inner, hk_inner_vec2 k l hk hl z]

/-- **Continuity of `s ↦ J(T_s)`** for kernels `k_s` with a common square-integrable majorant
`G`, continuous in `s` pointwise. The squared distance `‖J T_a - J T_b‖²` is the expansion
`Φ a a - 2 Φ a b + Φ b b` of the dominated integrals `Φ a b = ∫∫ k_a k_b`. -/
theorem zsp3_hlJ_continuousOn {ι : Type*} [Countable ι] (e : HilbertBasis ι ℝ (Lp ℝ 2 μ))
    {S : Set ℝ} {Top : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} {kk : ℝ → Phase → Phase → ℝ}
    {G : Phase × Phase → ℝ} (hG : Integrable (fun p => G p ^ 2) (μ.prod μ))
    (hkm : ∀ s ∈ S, Measurable (Function.uncurry (kk s)))
    (hkG : ∀ s ∈ S, ∀ p, |kk s p.1 p.2| ≤ G p)
    (hsec : ∀ s ∈ S, ∀ z, MemLp (kk s z) 2 μ)
    (hT : ∀ s ∈ S, RepresentsIntegralOperator (kk s) (Top s))
    (hcont : ∀ z w, ContinuousOn (fun s => kk s z w) S) :
    ContinuousOn (fun s => hlJ e (Top s)) S := by
  intro s0 hs0
  set Φ : ℝ → ℝ → ℝ := fun a b => ∫ p, kk a p.1 p.2 * kk b p.1 p.2 ∂(μ.prod μ) with hΦ
  -- the product of two majorised kernels is integrable
  have hbd : ∀ a ∈ S, ∀ b ∈ S, ∀ p, ‖kk a p.1 p.2 * kk b p.1 p.2‖ ≤ G p ^ 2 := by
    intro a ha b hb p
    have h0 : 0 ≤ G p := (abs_nonneg _).trans (hkG a ha p)
    rw [Real.norm_eq_abs, abs_mul, sq]
    exact mul_le_mul (hkG a ha p) (hkG b hb p) (abs_nonneg _) h0
  have hmeas : ∀ a ∈ S, ∀ b ∈ S,
      AEStronglyMeasurable (fun p : Phase × Phase => kk a p.1 p.2 * kk b p.1 p.2) (μ.prod μ) :=
    fun a ha b hb => ((hkm a ha).mul (hkm b hb)).aestronglyMeasurable
  have hint : ∀ a ∈ S, ∀ b ∈ S,
      Integrable (fun p : Phase × Phase => kk a p.1 p.2 * kk b p.1 p.2) (μ.prod μ) :=
    fun a ha b hb => hG.mono' (hmeas a ha b hb) (Eventually.of_forall fun p => hbd a ha b hb p)
  -- inner products of the Hilbert–Schmidt images
  have hinner : ∀ a ∈ S, ∀ b ∈ S, inner ℝ (hlJ e (Top a)) (hlJ e (Top b)) = Φ a b := by
    intro a ha b hb
    rw [zsp3_inner e (hkm a ha) hG (hkG a ha) (hsec a ha) (hkm b hb) hG (hkG b hb) (hsec b hb)
      (hT a ha) (hT b hb)]
    exact (integral_prod _ (hint a ha b hb)).symm
  -- dominated convergence in the first argument, the second one fixed
  have hΦc : ∀ b ∈ S, Tendsto (fun a => Φ a b) (𝓝[S] s0) (𝓝 (Φ s0 b)) := by
    intro b hb
    refine tendsto_integral_filter_of_dominated_convergence (fun p => G p ^ 2)
      (eventually_nhdsWithin_of_forall fun a ha => hmeas a ha b hb)
      (eventually_nhdsWithin_of_forall fun a ha => Eventually.of_forall fun p => hbd a ha b hb p)
      hG (Eventually.of_forall fun p => ?_)
    exact ((hcont p.1 p.2 s0 hs0).mul continuousWithinAt_const)
  -- dominated convergence on the diagonal
  have hΦd : Tendsto (fun a => Φ a a) (𝓝[S] s0) (𝓝 (Φ s0 s0)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun p => G p ^ 2)
      (eventually_nhdsWithin_of_forall fun a ha => hmeas a ha a ha)
      (eventually_nhdsWithin_of_forall fun a ha => Eventually.of_forall fun p => hbd a ha a ha p)
      hG (Eventually.of_forall fun p => ?_)
    exact ((hcont p.1 p.2 s0 hs0).mul (hcont p.1 p.2 s0 hs0))
  -- the squared distance is a combination of `Φ`
  have key : ∀ a ∈ S, ‖hlJ e (Top a) - hlJ e (Top s0)‖ ^ 2 = Φ a a - 2 * Φ a s0 + Φ s0 s0 := by
    intro a ha
    have h1 := hinner a ha a ha
    have h2 := hinner a ha s0 hs0
    have h3 := hinner s0 hs0 s0 hs0
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_comm (hlJ e (Top a)) (hlJ e (Top s0)), h1, h2, h3]
    ring
  have hsq : Tendsto (fun a => ‖hlJ e (Top a) - hlJ e (Top s0)‖ ^ 2) (𝓝[S] s0) (𝓝 0) := by
    have hlim : Tendsto (fun a => Φ a a - 2 * Φ a s0 + Φ s0 s0) (𝓝[S] s0)
        (𝓝 (Φ s0 s0 - 2 * Φ s0 s0 + Φ s0 s0)) :=
      ((hΦd.sub ((hΦc s0 hs0).const_mul 2)).add tendsto_const_nhds)
    have hz : Φ s0 s0 - 2 * Φ s0 s0 + Φ s0 s0 = 0 := by ring
    rw [hz] at hlim
    exact hlim.congr' (eventually_nhdsWithin_of_forall fun a ha => (key a ha).symm)
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr' (eventually_nhdsWithin_of_forall fun a _ => Real.sqrt_sq (norm_nonneg _))

end RieszChaos.ProofsB
