module

public import RieszChaos.ProofsB.SoftReverse.SdoDefs
public import RieszChaos.ProofsB.SoftReverse.SdyDefs
public import RieszChaos.ProofsB.Lead.KrnHS
public import RieszChaos.Infra.TraceLog
public import RieszChaos.Proofs.KernelHS

/-! # The deterministic mean term (prefix `sdsc_`, item (6), part c3)

For `t ≤ T₁(C₁)` and the operator `A_t = A_t_R U t = -P_{0,t}` (with `‖A_t‖ ≤ 1/2`):
`0 ≤ m(A_t) ≤ ‖A_t‖²_HS ≤ R t (1 + ℓ)`, where `R` is the row constant of `P` (hypothesis `hrow`).
Proof: the spectral series of `m` has nonnegative terms, bounded by `2 λ_i²` for `|λ_i| ≤ 1/2`; the sum of
`λ_i²` is the squared Hilbert–Schmidt norm, which is the iterated integral `∫∫ P²` of the kernel. -/

@[expose] public section

open MeasureTheory Set

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs


/-- Negation of a represented operator (copy of the negation lemma of the mass file). -/
lemma sdsc_rep_neg {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K : Phase → Phase → ℝ} {B : ℝ}
    (hKm : Measurable (Function.uncurry K)) (hKb : ∀ x y, |K x y| ≤ B)
    {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hT : RepresentsIntegralOperator K T) :
    RepresentsIntegralOperator (fun x y => -K x y) (-T) := by
  intro f
  have hf : Integrable (fun y => (f : Phase → ℝ) y) μ := (Lp.memLp f).integrable one_le_two
  have hi : ∀ x, Integrable (fun y => K x y * (f : Phase → ℝ) y) μ := fun x =>
    hf.bdd_mul ((hKm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hKb x y)
  have hneg : ∀ᵐ x ∂μ, (((-T) f : Lp ℝ 2 μ) : Phase → ℝ) x = -((T f : Lp ℝ 2 μ) : Phase → ℝ) x := by
    filter_upwards [Lp.coeFn_neg (T f)] with x hx
    have e1 : (-T) f = -(T f) := rfl
    rw [e1, hx, Pi.neg_apply]
  filter_upwards [hT f, hneg] with x h1 h2
  rw [h2, h1, ← integral_neg]
  congr 1
  funext y
  simp only [neg_mul]


/-- The iterated integral of the squared kernel is the squared HS norm (copy of the file-level identity). -/
theorem sdsc_kernel_sq_eq_hsNorm {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K : Phase → Phase → ℝ} {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hmem : MemLp (Function.uncurry K) 2 (μ.prod μ)) (hT : RepresentsIntegralOperator K T)
    (h : IsHilbertSchmidt T) :
    hsNorm T h ^ 2 = ∫ x, ∫ y, (K x y) ^ 2 ∂μ ∂μ := by
  rw [krn_hsNorm_sq_eq hmem hT h]
  have hint : Integrable (fun p : Phase × Phase => (K p.1 p.2) ^ 2) (μ.prod μ) := by
    simpa [Function.uncurry] using hmem.integrable_sq
  exact integral_prod _ hint

/-- **Item (6), mean term.** `T₁` depends only on `C₁`; the bound on `m` uses only the row constant `R`. -/
theorem sdsc_mean (C₁ : ℝ) (hC₁ : 0 ≤ C₁) :
    ∃ T₁ : ℝ, 0 < T₁ ∧ ∀ (C d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
      (h : SdyData C d T χ g Φ) (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ)) (R : ℝ),
      (∀ a ∈ softTimeInterval T, ∀ b ∈ softTimeInterval T, a ≤ b → ∀ z : Phase,
          ∫ z', (O.P a b z z') ^ 2 ∂(vlasovMeasure g 0) ≤ R * (b - a) * (1 + Real.log (1 / d))) →
      ∀ t ∈ softTimeInterval T, t ≤ T₁ →
        0 ≤ RieszChaos.m (A_t_R O.U t) ∧
          RieszChaos.m (A_t_R O.U t) ≤ R * t * (1 + Real.log (1 / d)) := by
  refine ⟨1 / (2 * (C₁ + 1)), by positivity, ?_⟩
  intro C d T χ g Φ h O R hrow t ht htT
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, h.T_pos.le⟩
  haveI : IsProbabilityMeasure (vlasovMeasure g 0) := h.prob 0 h0
  have ht0 : 0 ≤ t := ht.1
  -- the operator norm `‖A_t‖ ≤ C₁ t ≤ 1/2`
  have hC1 : C₁ * t ≤ 1 / 2 := by
    have h1 : C₁ * t ≤ C₁ * (1 / (2 * (C₁ + 1))) := mul_le_mul_of_nonneg_left htT hC₁
    have h2 : C₁ * (1 / (2 * (C₁ + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hnorm : ‖A_t_R O.U t‖ ≤ 1 / 2 := by
    have h1 := O.P_op 0 h0 t ht
    have e : A_t_R O.U t = -P_R O.U 0 t := rfl
    rw [e, norm_neg]
    calc ‖P_R O.U 0 t‖ ≤ C₁ * |t - 0| := h1
      _ = C₁ * t := by rw [sub_zero, abs_of_nonneg ht0]
      _ ≤ 1 / 2 := hC1
  set A := A_t_R O.U t with hAdef
  have res := O.spectral t ht
  -- the eigenvalues are bounded by `1/2`
  have hsq : ∀ i, ‖A (res.b i)‖ ^ 2 = res.lam i ^ 2 := by
    intro i
    have e1 : ‖A (res.b i)‖ = |res.lam i| := by
      rw [res.eigen i, norm_smul, Real.norm_eq_abs, res.b.orthonormal.1 i, mul_one]
    rw [e1, sq_abs]
  have hlam : ∀ i, |res.lam i| ≤ 1 / 2 := by
    intro i
    have e1 : ‖A (res.b i)‖ = |res.lam i| := by
      rw [res.eigen i, norm_smul, Real.norm_eq_abs, res.b.orthonormal.1 i, mul_one]
    have h2 : ‖A (res.b i)‖ ≤ ‖A‖ * ‖res.b i‖ := ContinuousLinearMap.le_opNorm _ _
    rw [res.b.orthonormal.1 i, mul_one] at h2
    rw [← e1]
    exact h2.trans hnorm
  -- the scalar series bounds
  have hterm_nn : ∀ i, 0 ≤ res.lam i - Real.log (1 + res.lam i) := fun i => res.term_nonneg i
  have hterm_le : ∀ i, res.lam i - Real.log (1 + res.lam i) ≤ 2 * res.lam i ^ 2 := fun i =>
    (le_abs_self _).trans (RieszChaos.abs_spectralLogTerm_le_two_mul_sq
      (by linarith [res.one_add_pos i]) (hlam i))
  have hsum2 : Summable (fun i => 2 * res.lam i ^ 2) := res.summable_sq.mul_left 2
  have hS_le : ∑' i, (res.lam i - Real.log (1 + res.lam i)) ≤ ∑' i, 2 * res.lam i ^ 2 :=
    Summable.tsum_le_tsum hterm_le res.summable_logTerm hsum2
  have hS_nn : 0 ≤ ∑' i, (res.lam i - Real.log (1 + res.lam i)) := tsum_nonneg hterm_nn
  have hsum_lam : ∑' i, 2 * res.lam i ^ 2 = 2 * ∑' i, res.lam i ^ 2 := tsum_mul_left
  -- the spectral sum of squares is the Hilbert–Schmidt norm squared
  have hPrep := O.P_rep 0 h0 t ht
  have hKm0 : Measurable (Function.uncurry (fun x y => O.P 0 t x y)) :=
    (O.P_C1 0 h0 t ht).continuous.measurable
  have hKb0 : ∀ x y, |O.P 0 t x y| ≤ C₁ / d := fun x y => O.P_sup 0 h0 t ht x y
  have hKm : Measurable (Function.uncurry (fun x y => -O.P 0 t x y)) :=
    ((O.P_C1 0 h0 t ht).continuous.neg).measurable
  have hKb : ∀ x y, |-O.P 0 t x y| ≤ C₁ / d := fun x y => by
    rw [abs_neg]; exact O.P_sup 0 h0 t ht x y
  have hmem : MemLp (Function.uncurry (fun x y => -O.P 0 t x y)) 2
      ((vlasovMeasure g 0).prod (vlasovMeasure g 0)) :=
    MemLp.of_bound hKm.aestronglyMeasurable (C₁ / d) (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs]; exact hKb p.1 p.2)
  have hK : IsHilbertSchmidtKernel (vlasovMeasure g 0) (fun x y => -O.P 0 t x y) := by
    unfold IsHilbertSchmidtKernel
    exact hmem
  have hT : RepresentsIntegralOperator (fun x y => -O.P 0 t x y) A :=
    sdsc_rep_neg (μ := vlasovMeasure g 0) hKm0 hKb0 hPrep
  have hHS : IsHilbertSchmidt A := isHilbertSchmidt_of_representsIntegralOperator_proof hK hT
  have hsq_eq : RieszChaos.hsNorm A hHS ^ 2 = ∫ x, ∫ y, (O.P 0 t x y) ^ 2 ∂(vlasovMeasure g 0)
      ∂(vlasovMeasure g 0) := by
    rw [sdsc_kernel_sq_eq_hsNorm hmem hT hHS]
    simp only [neg_sq]
  -- the iterated integral is bounded by the row bound
  have hrow_int : ∫ x, ∫ y, (O.P 0 t x y) ^ 2 ∂(vlasovMeasure g 0) ∂(vlasovMeasure g 0)
      ≤ R * t * (1 + Real.log (1 / d)) := by
    have hpt : ∀ x, ∫ y, (O.P 0 t x y) ^ 2 ∂(vlasovMeasure g 0) ≤ R * t * (1 + Real.log (1 / d)) :=
      fun x => by
        have := hrow 0 h0 t ht ht0 x
        rw [sub_zero] at this
        exact this
    have hc : ∫ _x : Phase, R * t * (1 + Real.log (1 / d)) ∂(vlasovMeasure g 0)
        = R * t * (1 + Real.log (1 / d)) := by simp
    rw [← hc]
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => integral_nonneg fun y => sq_nonneg _)
      (integrable_const _) (Filter.Eventually.of_forall hpt)
  -- Hilbert–Schmidt norm along the eigenbasis `res.b` equals the spectral sum
  have hsumA : Summable fun i => ‖A (res.b i)‖ ^ 2 := res.summable_sq.congr (fun i => (hsq i).symm)
  have hbasis := hsNormSqAlong_eq_of_basis res.b (hsBasis A hHS) A hsumA (hsBasis_summable A hHS)
  have hSigma : ∑' i, res.lam i ^ 2 = RieszChaos.hsNormSq A hHS := by
    have e1 : RieszChaos.hsNormSqAlong res.b A = ∑' i, res.lam i ^ 2 :=
      tsum_congr fun i => hsq i
    rw [← e1, hbasis]
    rfl
  have hHSsq : RieszChaos.hsNormSq A hHS = RieszChaos.hsNorm A hHS ^ 2 := by
    unfold RieszChaos.hsNorm
    rw [Real.sq_sqrt (hsNormSq_nonneg A hHS)]
  -- assemble: `m = (1/2) * S`, `0 ≤ S ≤ 2 ∑ λ²`
  have hm : RieszChaos.m A = (1 / 2) * ∑' i, (res.lam i - Real.log (1 + res.lam i)) := by
    rw [RieszChaos.m_eq_spectralLogMass res]
    rfl
  rw [hm]
  constructor
  · positivity
  · have hfin : ∑' i, res.lam i ^ 2 ≤ R * t * (1 + Real.log (1 / d)) := by
      rw [hSigma, hHSsq, hsq_eq]
      exact hrow_int
    nlinarith [hS_le, hsum_lam, hfin]
