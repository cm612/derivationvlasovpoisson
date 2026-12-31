module

public import RieszChaos.Proofs.Mass
public import RieszChaos.Proofs.BeKernel
public import RieszChaos.Setting.ProfileDefs
public import RieszChaos.Setting.Measures
public import Mathlib.Probability.Moments.Variance

/-! # Generic auxiliaries for `zsp_7_self` (L7): centring, pointwise score identity and
the L² law of large numbers for a centred MemLp observable -/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos.Proofs

/-- Pointwise identity: `g ⟨∇_v log g, G⟩ = ∇_v g · (0, G)` for a positive differentiable `g`. -/
theorem zsp7_pw {f : ℝ → Phase → ℝ} {t : ℝ} (hd : Differentiable ℝ (f t)) (z : Phase)
    (hpos : 0 < f t z) (G : Pos) :
    f t z * ⟪velocityScore f t z, G⟫_ℝ = fderiv ℝ (f t) z (0, G) := by
  obtain ⟨x, v⟩ := z
  have hg : HasFDerivAt (fun w : Pos => f t (x, w))
      ((fderiv ℝ (f t) (x, v)).comp (ContinuousLinearMap.inr ℝ Pos Pos)) v := by
    have h1 : HasFDerivAt (fun w : Pos => ((x, w) : Phase)) (ContinuousLinearMap.inr ℝ Pos Pos) v :=
      (hasFDerivAt_const x v).prodMk (hasFDerivAt_id v)
    exact (hd (x, v)).hasFDerivAt.comp v h1
  have hlog := hg.log hpos.ne'
  unfold velocityScore
  rw [if_neg hpos.ne', gradient, InnerProductSpace.toDual_symm_apply, hlog.fderiv]
  change f t (x, v) * ((f t (x, v))⁻¹ * (fderiv ℝ (f t) (x, v)) (0, G)) = _
  rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

/-- Integrability of a nonnegative measurable function from a finite lower integral. -/
theorem zsp7_integrable_of_lintegral {μ : Measure Phase} {g : Phase → ℝ}
    (hm : Measurable g) (hg0 : ∀ z, 0 ≤ g z)
    (h : ∫⁻ z, ENNReal.ofReal (g z) ∂μ < ⊤) : Integrable g μ := by
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hg0)]
  exact h

/-- Expansion of a continuous linear form on the velocity variable in the standard basis. -/
theorem zsp7_clm_expand (L : Pos →L[ℝ] ℝ) (w : Pos) :
    L w = ∑ i : Fin 3, w i * L (EuclideanSpace.single i 1) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr w]
  simp only [map_sum, map_smul, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr,
    smul_eq_mul]

/-- Velocity centring of the score against a bounded field `G(x)`, under the density
`f t` (positive, `C¹`, integrable, with integrable derivative): `∫ ⟨∇_v log f_t, G(x)⟩ f_t = 0`. -/
theorem zsp7_centre {f : ℝ → Phase → ℝ} {t : ℝ} (hC1 : ContDiff ℝ 1 (f t))
    (hpos : ∀ z, 0 < f t z) (hint : Integrable (f t))
    (hfd : Integrable (fun z => ‖fderiv ℝ (f t) z‖))
    {G : Pos → Pos} (hGm : Measurable G) {CG : ℝ} (hCG : 0 ≤ CG) (hGb : ∀ x, ‖G x‖ ≤ CG) :
    ∫ z, ⟪velocityScore f t z, G z.1⟫_ℝ ∂(volume.withDensity fun z => ENNReal.ofReal (f t z)) = 0 := by
  have hD : Differentiable ℝ (f t) := hC1.differentiable one_ne_zero
  have hcD : Continuous (fderiv ℝ (f t)) := hC1.continuous_fderiv one_ne_zero
  have hmeasF : Measurable (f t) := hC1.continuous.measurable
  have hmG : ∀ i : Fin 3, Measurable (fun z : Phase => (G z.1) i) := fun i =>
    (EuclideanSpace.proj i : Pos →L[ℝ] ℝ).continuous.measurable.comp (hGm.comp measurable_fst)
  rw [integral_withDensity_eq_integral_toReal_smul₀ (f := fun z => ENNReal.ofReal (f t z))
    hmeasF.ennreal_ofReal.aemeasurable (Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
  have hpt : ∀ z : Phase, (ENNReal.ofReal (f t z)).toReal • ⟪velocityScore f t z, G z.1⟫_ℝ =
      ∑ i : Fin 3, (G z.1) i * fderiv ℝ (f t) z (0, EuclideanSpace.single i 1) := by
    intro z
    rw [ENNReal.toReal_ofReal (hpos z).le, smul_eq_mul, zsp7_pw hD z (hpos z) (G z.1)]
    have := zsp7_clm_expand ((fderiv ℝ (f t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)) (G z.1)
    simpa using this
  simp_rw [hpt]
  have hint1 : ∀ i : Fin 3, Integrable (fun z : Phase => (G z.1) i * f t z) := by
    intro i
    refine (hint.const_mul CG).mono' ((hmG i).mul hmeasF).aestronglyMeasurable ?_
    refine Eventually.of_forall fun z => ?_
    rw [norm_mul, Real.norm_of_nonneg (hpos z).le]
    have h1 : ‖(G z.1) i‖ ≤ CG := (PiLp.norm_apply_le _ _).trans (hGb z.1)
    exact mul_le_mul_of_nonneg_right h1 (hpos z).le
  have hint2 : ∀ i : Fin 3, Integrable (fun z : Phase =>
      (G z.1) i * fderiv ℝ (f t) z (0, EuclideanSpace.single i 1)) := by
    intro i
    set K := ‖((0 : Pos), (EuclideanSpace.single i (1 : ℝ) : Pos))‖ with hKdef
    refine (hfd.const_mul (CG * K)).mono' ((hmG i).mul
      ((hcD.clm_apply continuous_const).measurable)).aestronglyMeasurable ?_
    refine Eventually.of_forall fun z => ?_
    have h1 : ‖(G z.1) i‖ ≤ CG := (PiLp.norm_apply_le _ _).trans (hGb z.1)
    have h2 : ‖fderiv ℝ (f t) z (0, EuclideanSpace.single i 1)‖ ≤ ‖fderiv ℝ (f t) z‖ * K :=
      (ContinuousLinearMap.le_opNorm _ _)
    rw [norm_mul]
    calc ‖(G z.1) i‖ * ‖fderiv ℝ (f t) z (0, EuclideanSpace.single i 1)‖
        ≤ CG * (‖fderiv ℝ (f t) z‖ * K) := mul_le_mul h1 h2 (norm_nonneg _) hCG
      _ = CG * K * ‖fderiv ℝ (f t) z‖ := by ring
  rw [integral_finsetSum Finset.univ (fun i _ => hint2 i)]
  refine Finset.sum_eq_zero fun i _ => ?_
  exact pr_integral_coeff_lineDeriv (μ := volume) (F := f t) (c := fun z => (G z.1) i)
    (dir := (0, EuclideanSpace.single i 1)) hD
    (fun z s => by simp) (hint1 i) (hint2 i)

/-- The `L²` law of large numbers for a centred observable `a` in `L²(μ)` under the product
law: `∫ (N⁻¹ ∑ a(Z i))² dμ^{⊗N} = N⁻¹ ∫ a² dμ`. -/
theorem zsp7_iid {μ : Measure Phase} [IsProbabilityMeasure μ] {N : ℕ} (hN : 1 ≤ N)
    {a : Phase → ℝ} (ham : Measurable a) (hmem : MemLp a 2 μ) (hmean : ∫ z, a z ∂μ = 0) :
    ∫ Z : Config N, ((N : ℝ)⁻¹ * ∑ i : Fin N, a (Z i)) ^ 2 ∂(Measure.pi fun _ : Fin N => μ) =
      (N : ℝ)⁻¹ * ∫ z, a z ^ 2 ∂μ := by
  haveI : IsProbabilityMeasure (Measure.pi fun _ : Fin N => μ) :=
    Measure.pi.instIsProbabilityMeasure _
  have hmemN : ∀ i : Fin N, MemLp (fun Z : Config N => a (Z i)) 2 (Measure.pi fun _ : Fin N => μ) :=
    fun i => hmem.comp_measurePreserving (measurePreserving_eval (fun _ : Fin N => μ) i)
  have hmeas_eval : ∀ i : Fin N, Measurable (fun Z : Config N => a (Z i)) :=
    fun i => ham.comp (measurable_pi_apply i)
  have hint_eval : ∀ i : Fin N, ∫ Z : Config N, a (Z i) ∂(Measure.pi fun _ : Fin N => μ) = 0 := by
    intro i
    have hmp := measurePreserving_eval (fun _ : Fin N => μ) i
    calc ∫ Z : Config N, a (Z i) ∂(Measure.pi fun _ : Fin N => μ)
        = ∫ z, a z ∂(Measure.map (fun Z : Config N => Z i) (Measure.pi fun _ : Fin N => μ)) := by
          rw [integral_map (measurable_pi_apply i).aemeasurable ham.aestronglyMeasurable]
      _ = ∫ z, a z ∂μ := by rw [hmp.map_eq]
      _ = 0 := hmean
  have hmean_sum : ∫ Z : Config N, (∑ i : Fin N, a (Z i)) ∂(Measure.pi fun _ : Fin N => μ) = 0 := by
    rw [integral_finsetSum Finset.univ (fun i _ => (hmemN i).integrable one_le_two)]
    simp [hint_eval]
  have hmemS : MemLp (fun Z : Config N => ∑ i : Fin N, a (Z i)) 2 (Measure.pi fun _ : Fin N => μ) :=
    memLp_finsetSum Finset.univ fun i _ => hmemN i
  have hvar_sum : ProbabilityTheory.variance (fun Z : Config N => ∑ i : Fin N, a (Z i))
      (Measure.pi fun _ : Fin N => μ) = ∫ Z : Config N, (∑ i : Fin N, a (Z i)) ^ 2
        ∂(Measure.pi fun _ : Fin N => μ) :=
    ProbabilityTheory.variance_of_integral_eq_zero
      (Finset.measurable_sum Finset.univ (fun i _ => hmeas_eval i)).aemeasurable hmean_sum
  have hsumvar := ProbabilityTheory.variance_sum_pi (ι := Fin N)
    (Ω := fun _ : Fin N => Phase) (μ := fun _ : Fin N => μ)
    (X := fun _ : Fin N => a) (fun _ => hmem)
  have hfun_eq : (∑ i : Fin N, fun ω : Config N => a (ω i)) =
      (fun Z : Config N => ∑ i : Fin N, a (Z i)) := by
    funext Z
    simp [Finset.sum_apply]
  have hvar_a : ProbabilityTheory.variance a μ = ∫ z, a z ^ 2 ∂μ :=
    ProbabilityTheory.variance_of_integral_eq_zero ham.aemeasurable hmean
  have hcard : (Finset.univ : Finset (Fin N)).card = N := by simp
  have hsum_eq : ∫ Z : Config N, (∑ i : Fin N, a (Z i)) ^ 2 ∂(Measure.pi fun _ : Fin N => μ)
      = (N : ℝ) * ∫ z, a z ^ 2 ∂μ := by
    rw [← hvar_sum, ← hfun_eq, hsumvar]
    simp only [hvar_a, Finset.sum_const, hcard, nsmul_eq_mul]
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  calc ∫ Z : Config N, ((N : ℝ)⁻¹ * ∑ i : Fin N, a (Z i)) ^ 2 ∂(Measure.pi fun _ : Fin N => μ)
      = (N : ℝ)⁻¹ ^ 2 * ∫ Z : Config N, (∑ i : Fin N, a (Z i)) ^ 2
          ∂(Measure.pi fun _ : Fin N => μ) := by
        rw [← integral_const_mul]
        congr 1
        funext Z
        ring
    _ = (N : ℝ)⁻¹ * ∫ z, a z ^ 2 ∂μ := by
        rw [hsum_eq]
        field_simp

end RieszChaos.ProofsB
