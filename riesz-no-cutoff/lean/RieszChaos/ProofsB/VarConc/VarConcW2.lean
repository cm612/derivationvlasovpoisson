module

public import RieszChaos.Setting.Measures
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! # W2: Lévy-type convergence for product test functions on `Config k`

If the integrals of all products `∏ i, φ i (Z i)` (with `‖φ i‖ ≤ 1`) converge along a sequence
of probability measures, then the integrals of every bounded continuous function converge.
The proof uses characteristic functions: the characteristic function of a linear image of
`Config k` is a product of the complex exponentials of one-particle functionals. -/

@[expose] public section
open MeasureTheory Filter Set Topology
open scoped BoundedContinuousFunction RealInnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

variable {k : ℕ}

/-- The selection `φ^A_i = a_i` if `i ∈ A` and `b_i` otherwise. -/
noncomputable def concw_sel (a b : Fin k → Phase →ᵇ ℝ) (A : Finset (Fin k)) (i : Fin k) :
    Phase →ᵇ ℝ :=
  if i ∈ A then a i else b i

lemma concw_sel_apply (a b : Fin k → Phase →ᵇ ℝ) (A : Finset (Fin k)) (i : Fin k) (z : Phase) :
    concw_sel a b A i z = if i ∈ A then a i z else b i z := by
  unfold concw_sel
  split_ifs <;> rfl

lemma concw_sel_norm {a b : Fin k → Phase →ᵇ ℝ} (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1)
    (A : Finset (Fin k)) (i : Fin k) : ‖concw_sel a b A i‖ ≤ 1 := by
  unfold concw_sel
  split_ifs
  · exact ha i
  · exact hb i

/-- Expansion of a product of sums in `ℂ`, after grouping by the set `A` of factors taken
from `a`. -/
lemma concw_prod_expand (a b : Fin k → Phase →ᵇ ℝ) (Z : Config k) :
    ∏ i, ((a i (Z i) : ℂ) + (b i (Z i) : ℂ) * Complex.I)
      = ∑ A ∈ (Finset.univ : Finset (Fin k)).powerset,
          Complex.I ^ (Finset.univ \ A).card *
            ((∏ i, concw_sel a b A i (Z i) : ℝ) : ℂ) := by
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun A _ => ?_
  have hsplit : (∏ i, concw_sel a b A i (Z i)) =
      (∏ i ∈ A, a i (Z i)) * ∏ i ∈ Finset.univ \ A, b i (Z i) := by
    simp only [concw_sel_apply]
    rw [Finset.prod_ite]
    congr 1
    · congr 1
      ext i
      simp
    · congr 1
      ext i
      simp
  rw [hsplit]
  push_cast
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  ring

lemma concw_prod_bdd {ψ : Fin k → Phase →ᵇ ℝ} (hψ : ∀ i, ‖ψ i‖ ≤ 1) (Z : Config k) :
    ‖∏ i, ψ i (Z i)‖ ≤ 1 := by
  rw [norm_prod]
  calc ∏ i, ‖ψ i (Z i)‖ ≤ ∏ _i : Fin k, (1 : ℝ) :=
        Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
          (fun i _ => ((ψ i).norm_coe_le_norm (Z i)).trans (hψ i))
    _ = 1 := by simp

lemma concw_prod_integrable {ψ : Fin k → Phase →ᵇ ℝ} (hψ : ∀ i, ‖ψ i‖ ≤ 1)
    (ρ : Measure (Config k)) [IsFiniteMeasure ρ] :
    Integrable (fun Z : Config k => ∏ i, ψ i (Z i)) ρ := by
  refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun Z => concw_prod_bdd hψ Z)
  exact (continuous_finsetProd _ fun i _ => (ψ i).continuous.comp (continuous_apply i)).aestronglyMeasurable

/-- Integral of the complex product in terms of the integrals of the real selections. -/
lemma concw_integral_expand (a b : Fin k → Phase →ᵇ ℝ) {ρ : Measure (Config k)}
    [IsFiniteMeasure ρ] (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1) :
    ∫ Z, ∏ i, ((a i (Z i) : ℂ) + (b i (Z i) : ℂ) * Complex.I) ∂ρ
      = ∑ A ∈ (Finset.univ : Finset (Fin k)).powerset,
          Complex.I ^ (Finset.univ \ A).card *
            ((∫ Z, ∏ i, concw_sel a b A i (Z i) ∂ρ : ℝ) : ℂ) := by
  simp_rw [concw_prod_expand]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun A _ => ?_
    rw [integral_const_mul, integral_complex_ofReal]
  · intro A _
    refine Integrable.const_mul ?_ _
    have hI := (concw_prod_integrable (concw_sel_norm ha hb A) ρ).ofReal (𝕜 := ℂ)
    exact hI

/-- Convergence of the complex products `∏ i, (a i + b i * I)` along a sequence of
probability measures, from the convergence of the real products. -/
lemma concw_complex_tendsto {μ : ℕ → Measure (Config k)} [∀ j, IsProbabilityMeasure (μ j)]
    {ν : Measure (Config k)} [IsProbabilityMeasure ν]
    (h : ∀ φ : Fin k → Phase →ᵇ ℝ, (∀ i, ‖φ i‖ ≤ 1) →
      Tendsto (fun j => ∫ Z, ∏ i, φ i (Z i) ∂μ j) atTop (𝓝 (∫ Z, ∏ i, φ i (Z i) ∂ν)))
    (a b : Fin k → Phase →ᵇ ℝ) (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1) :
    Tendsto (fun j => ∫ Z, ∏ i, ((a i (Z i) : ℂ) + (b i (Z i) : ℂ) * Complex.I) ∂μ j) atTop
      (𝓝 (∫ Z, ∏ i, ((a i (Z i) : ℂ) + (b i (Z i) : ℂ) * Complex.I) ∂ν)) := by
  rw [show (∫ Z, ∏ i, ((a i (Z i) : ℂ) + (b i (Z i) : ℂ) * Complex.I) ∂ν)
      = ∑ A ∈ (Finset.univ : Finset (Fin k)).powerset,
          Complex.I ^ (Finset.univ \ A).card *
            ((∫ Z, ∏ i, concw_sel a b A i (Z i) ∂ν : ℝ) : ℂ) from
    concw_integral_expand a b ha hb]
  refine Tendsto.congr (fun j => (concw_integral_expand (ρ := μ j) a b ha hb).symm) ?_
  refine tendsto_finsetSum _ fun A _ => ?_
  refine Tendsto.const_mul _ ?_
  exact (Complex.continuous_ofReal.tendsto _).comp (h _ (concw_sel_norm ha hb A))

/-- The exponential of a real linear combination as a product of cosines and sines. -/
lemma concw_exp_sum (r : Fin k → ℝ) :
    Complex.exp (((∑ i, r i : ℝ) : ℂ) * Complex.I)
      = ∏ i, ((Real.cos (r i) : ℂ) + (Real.sin (r i) : ℂ) * Complex.I) := by
  rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- The characteristic function of the image of the measure under a linear equivalence. -/
lemma concw_charFun_tendsto {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : ℕ → Measure (Config k)} [∀ j, IsProbabilityMeasure (μ j)]
    {ν : Measure (Config k)} [IsProbabilityMeasure ν]
    (h : ∀ φ : Fin k → Phase →ᵇ ℝ, (∀ i, ‖φ i‖ ≤ 1) →
      Tendsto (fun j => ∫ Z, ∏ i, φ i (Z i) ∂μ j) atTop (𝓝 (∫ Z, ∏ i, φ i (Z i) ∂ν)))
    (e : Config k ≃L[ℝ] E) (ξ : E) :
    Tendsto (fun j => charFun ((μ j).map e) ξ) atTop (𝓝 (charFun (ν.map e) ξ)) := by
  have hmap : ∀ ρ : Measure (Config k), IsProbabilityMeasure ρ →
      IsProbabilityMeasure (ρ.map e) := fun ρ hρ =>
    (Measure.isProbabilityMeasure_map_iff e.continuous.measurable.aemeasurable).2 hρ
  have hcf : ∀ ρ : Measure (Config k), charFun (ρ.map e) ξ
      = ∫ z, Complex.exp ((⟪e z, ξ⟫ : ℝ) * Complex.I) ∂ρ := by
    intro ρ
    rw [charFun_apply, integral_map e.continuous.aemeasurable]
    exact (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
        continuous_const)).aestronglyMeasurable
  let ℓ : Config k →L[ℝ] ℝ := (innerSL ℝ ξ).comp (e : Config k →L[ℝ] E)
  let ℓi : Fin k → Phase →L[ℝ] ℝ := fun i =>
    ℓ.comp (ContinuousLinearMap.single ℝ (fun _ : Fin k => Phase) i)
  have hℓ : ∀ z : Config k, ⟪e z, ξ⟫ = ∑ i, ℓi i (z i) := by
    intro z
    have h1 : ℓ z = ⟪e z, ξ⟫ := by
      show innerSL ℝ ξ (e z) = _
      rw [innerSL_apply_apply, real_inner_comm]
    have h2 := ContinuousLinearMap.sum_comp_single (R := ℝ) (φ := fun _ : Fin k => Phase) ℓ z
    rw [← h1]
    exact h2.symm
  let a : Fin k → Phase →ᵇ ℝ := fun i =>
    BoundedContinuousFunction.ofNormedAddCommGroup (fun p => Real.cos (ℓi i p))
      (Real.continuous_cos.comp (ℓi i).continuous) 1
      (fun p => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  let b : Fin k → Phase →ᵇ ℝ := fun i =>
    BoundedContinuousFunction.ofNormedAddCommGroup (fun p => Real.sin (ℓi i p))
      (Real.continuous_sin.comp (ℓi i).continuous) 1
      (fun p => by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
  have ha : ∀ i, ‖a i‖ ≤ 1 := fun i => by
    show ‖(BoundedContinuousFunction.ofNormedAddCommGroup _ _ 1 _ : Phase →ᵇ ℝ)‖ ≤ 1
    exact (BoundedContinuousFunction.norm_le zero_le_one).2 fun p => by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  have hb : ∀ i, ‖b i‖ ≤ 1 := fun i => by
    show ‖(BoundedContinuousFunction.ofNormedAddCommGroup _ _ 1 _ : Phase →ᵇ ℝ)‖ ≤ 1
    exact (BoundedContinuousFunction.norm_le zero_le_one).2 fun p => by
      rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _
  have hpt : ∀ z : Config k, Complex.exp ((⟪e z, ξ⟫ : ℝ) * Complex.I)
      = ∏ i, ((a i (z i) : ℂ) + (b i (z i) : ℂ) * Complex.I) := by
    intro z
    rw [hℓ z, concw_exp_sum (fun i => ℓi i (z i))]
    simp [a, b]
  have hν : IsProbabilityMeasure (ν.map e) := hmap ν inferInstance
  simp only [hcf]
  simp_rw [hpt]
  exact concw_complex_tendsto h a b ha hb


/-- Lévy convergence on a finite-dimensional inner product space, transported to `Config k`. -/
lemma concw_levy_of_equiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : ℕ → Measure (Config k)} [∀ j, IsProbabilityMeasure (μ j)]
    {ν : Measure (Config k)} [IsProbabilityMeasure ν]
    (h : ∀ φ : Fin k → Phase →ᵇ ℝ, (∀ i, ‖φ i‖ ≤ 1) →
      Tendsto (fun j => ∫ Z, ∏ i, φ i (Z i) ∂μ j) atTop (𝓝 (∫ Z, ∏ i, φ i (Z i) ∂ν)))
    (e : Config k ≃L[ℝ] E) (Ψ : Config k →ᵇ ℝ) :
    Tendsto (fun j => ∫ Z, Ψ Z ∂μ j) atTop (𝓝 (∫ Z, Ψ Z ∂ν)) := by
  have hmap : ∀ ρ : Measure (Config k), IsProbabilityMeasure ρ →
      IsProbabilityMeasure (ρ.map e) := fun ρ hρ =>
    (Measure.isProbabilityMeasure_map_iff e.continuous.measurable.aemeasurable).2 hρ
  let P : ℕ → ProbabilityMeasure E := fun j => ⟨(μ j).map e, hmap (μ j) inferInstance⟩
  let Pν : ProbabilityMeasure E := ⟨ν.map e, hmap ν inferInstance⟩
  have hL : Tendsto P atTop (𝓝 Pν) :=
    ProbabilityMeasure.tendsto_of_tendsto_charFun (fun ξ => concw_charFun_tendsto h e ξ)
  let g : E →ᵇ ℝ := Ψ.compContinuous ⟨⇑e.symm, e.symm.continuous⟩
  have hg := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hL) g
  have key : ∀ ρ : Measure (Config k), ∫ x, g x ∂(ρ.map e) = ∫ Z, Ψ Z ∂ρ := by
    intro ρ
    rw [integral_map e.continuous.aemeasurable g.continuous.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun Z => ?_)
    simp [g]
  have hfun : (fun j => ∫ Z, Ψ Z ∂μ j) = fun j => ∫ x, g x ∂((P j : ProbabilityMeasure E) : Measure E) :=
    funext fun j => (key (μ j)).symm
  rw [hfun, show (∫ Z, Ψ Z ∂ν) = ∫ x, g x ∂((Pν : ProbabilityMeasure E) : Measure E) from
    (key ν).symm]
  exact hg

/-- Lévy convergence for product test functions: the integrals of every bounded continuous
function converge along a sequence of probability measures on `Config k`. -/
theorem concw_levy {μ : ℕ → Measure (Config k)} [∀ j, IsProbabilityMeasure (μ j)]
    {ν : Measure (Config k)} [IsProbabilityMeasure ν]
    (h : ∀ φ : Fin k → Phase →ᵇ ℝ, (∀ i, ‖φ i‖ ≤ 1) →
      Tendsto (fun j => ∫ Z, ∏ i, φ i (Z i) ∂μ j) atTop (𝓝 (∫ Z, ∏ i, φ i (Z i) ∂ν)))
    (Ψ : Config k →ᵇ ℝ) :
    Tendsto (fun j => ∫ Z, Ψ Z ∂μ j) atTop (𝓝 (∫ Z, Ψ Z ∂ν)) :=
  concw_levy_of_equiv h
    (((Module.finBasis ℝ (Config k)).equivFun.toContinuousLinearEquiv).trans
      (EuclideanSpace.equiv (Fin (Module.finrank ℝ (Config k))) ℝ).symm) Ψ

end RieszChaos.ProofsB
