module

public import RieszChaos.ProofsB.E4Inc.E4IncPhysicalEstimates
public import RieszChaos.ProofsB.E4Inc.E4IncPhysicalTriple
public import RieszChaos.ProofsB.E4Inc.E4IncForceRowL2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.E4Inc

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E3

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

/-- The scalar pairing kernel `⟨g,L⟩` has squared `L²(μ ⊗ μ)` norm at
most `Mg² · Arow`, using only a sup bound on `g` and a row `L²` bound on
`L`.  This is the sharp replacement for `ML² · Rg` in the repeated-pair
residual estimate: the sup bound on `g` is what carries the `d⁻³`
behaviour, while the row bound on `L` carries `a⁻¹ᐟ²`. -/
lemma dot_sq_integral_le_of_sup_mul_row {μ : Measure Phase} [IsProbabilityMeasure μ]
    {g L : Phase → Phase → Pos}
    (hgm : Measurable (Function.uncurry g)) (hLm : Measurable (Function.uncurry L))
    {Mg ML Arow : ℝ} (hMg0 : 0 ≤ Mg) (hML0 : 0 ≤ ML) (hArow0 : 0 ≤ Arow)
    (hg_bd : ∀ x y : Phase, ‖g x y‖ ≤ Mg)
    (hL_bd : ∀ x y : Phase, ‖L x y‖ ≤ ML)
    (hL_row : ∀ x : Phase, ∫ y : Phase, ‖L x y‖ ^ 2 ∂μ ≤ Arow) :
    ∫ p : Phase × Phase,
        (inner ℝ (g p.1 p.2) (L p.1 p.2)) ^ 2 ∂(μ.prod μ) ≤
      Mg ^ 2 * Arow := by
  haveI hprod : IsProbabilityMeasure (μ.prod μ) := inferInstance
  let h : Phase × Phase → ℝ := fun p => inner ℝ (g p.1 p.2) (L p.1 p.2)
  have hhm : Measurable h :=
    continuous_inner.measurable.comp (hgm.prodMk hLm)
  have hL2_meas : Measurable (fun p : Phase × Phase => ‖L p.1 p.2‖ ^ 2) :=
    (hLm.norm).pow_const 2
  have hL2_int : Integrable (fun p : Phase × Phase => ‖L p.1 p.2‖ ^ 2)
      (μ.prod μ) := by
    refine Integrable.of_bound hL2_meas.aestronglyMeasurable (ML ^ 2) ?_
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hL_bd p.1 p.2) 2
  have hpt : ∀ p : Phase × Phase, (h p) ^ 2 ≤ Mg ^ 2 * ‖L p.1 p.2‖ ^ 2 := by
    intro p
    have h1 := abs_real_inner_le_norm (g p.1 p.2) (L p.1 p.2)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, mul_pow] at hsq
    have hg2 : ‖g p.1 p.2‖ ^ 2 ≤ Mg ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hg_bd p.1 p.2) 2
    calc (h p) ^ 2 = (inner ℝ (g p.1 p.2) (L p.1 p.2)) ^ 2 := rfl
      _ ≤ ‖g p.1 p.2‖ ^ 2 * ‖L p.1 p.2‖ ^ 2 := hsq
      _ ≤ Mg ^ 2 * ‖L p.1 p.2‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hg2 (sq_nonneg _)
  have hh2_int : Integrable (fun p : Phase × Phase => (h p) ^ 2) (μ.prod μ) := by
    refine (hL2_int.const_mul (Mg ^ 2)).mono'
      (hhm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpt p
  have hmono : ∫ p : Phase × Phase, (h p) ^ 2 ∂(μ.prod μ) ≤
      ∫ p : Phase × Phase, Mg ^ 2 * ‖L p.1 p.2‖ ^ 2 ∂(μ.prod μ) :=
    integral_mono hh2_int (hL2_int.const_mul (Mg ^ 2)) hpt
  have hL2_val : ∫ p : Phase × Phase, ‖L p.1 p.2‖ ^ 2 ∂(μ.prod μ) =
      ∫ x : Phase, ∫ y : Phase, ‖L x y‖ ^ 2 ∂μ ∂μ :=
    integral_prod (fun p : Phase × Phase => ‖L p.1 p.2‖ ^ 2) hL2_int
  have houter_int : Integrable (fun x : Phase =>
      ∫ y : Phase, ‖L x y‖ ^ 2 ∂μ) μ :=
    hL2_int.integral_prod_left
  have houter_le : ∫ x : Phase, ∫ y : Phase, ‖L x y‖ ^ 2 ∂μ ∂μ ≤ Arow := by
    have h := integral_mono houter_int (integrable_const Arow) hL_row
    simpa [integral_const, probReal_univ] using h
  calc ∫ p : Phase × Phase,
        (inner ℝ (g p.1 p.2) (L p.1 p.2)) ^ 2 ∂(μ.prod μ)
      = ∫ p : Phase × Phase, (h p) ^ 2 ∂(μ.prod μ) := rfl
    _ ≤ ∫ p : Phase × Phase, Mg ^ 2 * ‖L p.1 p.2‖ ^ 2 ∂(μ.prod μ) := hmono
    _ = Mg ^ 2 * ∫ p : Phase × Phase, ‖L p.1 p.2‖ ^ 2 ∂(μ.prod μ) :=
        integral_const_mul _ _
    _ = Mg ^ 2 * ∫ x : Phase, ∫ y : Phase, ‖L x y‖ ^ 2 ∂μ ∂μ := by
        rw [hL2_val]
    _ ≤ Mg ^ 2 * Arow :=
        mul_le_mul_of_nonneg_left houter_le (sq_nonneg Mg)

/-- **Sharp repeated-pair residual estimate.**  The doubly centred ordered-pair
residual of `⟨g,L⟩` has squared `L²` norm at most
`80 N⁻² Mg² Arow`, where `Mg` bounds `g` pointwise and `Arow` bounds the row
`L²` norms of `L`.  With `Mg ≤ C d⁻³` and `Arow ≤ C₀ a⁻¹` this is
`N⁻² d⁻⁶ a⁻¹`, i.e. the squared second term of `exactCoulombErrorFactor`. -/
theorem forceRepeatedPairSum_residual_sq_le_of_Lrow {N : ℕ} (hN : 2 ≤ N)
    {μ : Measure Phase} [IsProbabilityMeasure μ]
    (g L : Phase → Phase → Pos)
    (hgm : Measurable (Function.uncurry g)) (hLm : Measurable (Function.uncurry L))
    {Mg ML Arow : ℝ} (hMg0 : 0 ≤ Mg) (hML0 : 0 ≤ ML) (hArow0 : 0 ≤ Arow)
    (hg_bd : ∀ x y : Phase, ‖g x y‖ ≤ Mg)
    (hL_bd : ∀ x y : Phase, ‖L x y‖ ≤ ML)
    (hL_row : ∀ x : Phase, ∫ y : Phase, ‖L x y‖ ^ 2 ∂μ ≤ Arow) :
    ∫ W : Fin N → Phase,
        (forceRepeatedPairSum g L N W -
          (((N : ℝ) - 1) / (N : ℝ)) *
            ((N : ℝ)⁻¹ * ∑ i : Fin N,
                pairRowMean μ (fun x y : Phase => inner ℝ (g x y) (L x y)) (W i) +
              (N : ℝ)⁻¹ * ∑ i : Fin N,
                pairColMean μ (fun x y : Phase => inner ℝ (g x y) (L x y)) (W i) +
              pairOverallMean μ (fun x y : Phase => inner ℝ (g x y) (L x y)))) ^ 2
        ∂(Measure.pi fun _ : Fin N => μ) ≤
      (N : ℝ)⁻¹ ^ 2 * (80 * Mg ^ 2 * Arow) := by
  let h : Phase → Phase → ℝ := fun x y => inner ℝ (g x y) (L x y)
  have hhm : Measurable (Function.uncurry h) := by
    have hh : Measurable (fun p : Phase × Phase => inner ℝ (g p.1 p.2) (L p.1 p.2)) :=
      continuous_inner.measurable.comp (hgm.prodMk hLm)
    change Measurable (fun p : Phase × Phase => inner ℝ (g p.1 p.2) (L p.1 p.2))
    exact hh
  have hhb : ∀ x y : Phase, |h x y| ≤ Mg * ML := by
    intro x y
    have h1 := abs_real_inner_le_norm (g x y) (L x y)
    have h2 : ‖g x y‖ * ‖L x y‖ ≤ Mg * ML :=
      mul_le_mul (hg_bd x y) (hL_bd x y) (norm_nonneg _) hMg0
    exact h1.trans h2
  have hdot : ∫ p : Phase × Phase, (h p.1 p.2) ^ 2 ∂(μ.prod μ) ≤
      Mg ^ 2 * Arow :=
    dot_sq_integral_le_of_sup_mul_row hgm hLm hMg0 hML0 hArow0 hg_bd hL_bd hL_row
  have hbase := orderedPair_residual_sq_le (N := N) hN μ h hhm hhb
  have hbase' : ∫ W : Fin N → Phase,
        (forceRepeatedPairSum g L N W -
          (((N : ℝ) - 1) / (N : ℝ)) *
            ((N : ℝ)⁻¹ * ∑ i : Fin N, pairRowMean μ h (W i) +
              (N : ℝ)⁻¹ * ∑ i : Fin N, pairColMean μ h (W i) +
              pairOverallMean μ h)) ^ 2
        ∂(Measure.pi fun _ : Fin N => μ) ≤
      (N : ℝ)⁻¹ ^ 2 * (80 * ∫ p : Phase × Phase, (h p.1 p.2) ^ 2 ∂(μ.prod μ)) := by
    simpa [forceRepeatedPairSum] using hbase
  calc ∫ W : Fin N → Phase,
        (forceRepeatedPairSum g L N W -
          (((N : ℝ) - 1) / (N : ℝ)) *
            ((N : ℝ)⁻¹ * ∑ i : Fin N,
                pairRowMean μ (fun x y : Phase => inner ℝ (g x y) (L x y)) (W i) +
              (N : ℝ)⁻¹ * ∑ i : Fin N,
                pairColMean μ (fun x y : Phase => inner ℝ (g x y) (L x y)) (W i) +
              pairOverallMean μ (fun x y : Phase => inner ℝ (g x y) (L x y)))) ^ 2
        ∂(Measure.pi fun _ : Fin N => μ)
      ≤ (N : ℝ)⁻¹ ^ 2 *
          (80 * ∫ p : Phase × Phase, (h p.1 p.2) ^ 2 ∂(μ.prod μ)) := hbase'
    _ ≤ (N : ℝ)⁻¹ ^ 2 * (80 * (Mg ^ 2 * Arow)) := by
        gcongr
    _ = (N : ℝ)⁻¹ ^ 2 * (80 * Mg ^ 2 * Arow) := by ring

/-- Physical sharp repeated-pair residual estimate for the centred
regularised force kernel at cutoff `a ∈ (0,1]`: the squared `L²` norm is
at most `C N⁻² Mg² a⁻¹`.  Notice there is no `a⁻²` factor: the `L∞` bound
`2 a⁻²` has been replaced by the row `L²` bound `C₀ a⁻¹`. -/
theorem physIncrement_forceRepeatedPair_regularised_residual_sq_le
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 2 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {s t t' : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (ht' : t' ∈ softTimeInterval T0) {Mg : ℝ} (hMg0 : 0 ≤ Mg)
    (hQg_bd : ∀ z z', ‖beG (physIncrementKernel D N s t t') z z'‖ ≤ Mg) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 0 < a → a ≤ 1 →
      ∫ W : Fin N → Phase,
        (forceRepeatedPairSum (beG (physIncrementKernel D N s t t'))
            (fun x y : Phase => regularisedForceKernel 2 χ a f s x y) N W -
          (((N : ℝ) - 1) / (N : ℝ)) *
            ((N : ℝ)⁻¹ * ∑ i : Fin N,
                pairRowMean (vlasovMeasure f s)
                  (fun x y : Phase =>
                    inner ℝ (beG (physIncrementKernel D N s t t') x y)
                      (regularisedForceKernel 2 χ a f s x y)) (W i) +
              (N : ℝ)⁻¹ * ∑ i : Fin N,
                pairColMean (vlasovMeasure f s)
                  (fun x y : Phase =>
                    inner ℝ (beG (physIncrementKernel D N s t t') x y)
                      (regularisedForceKernel 2 χ a f s x y)) (W i) +
              pairOverallMean (vlasovMeasure f s)
                (fun x y : Phase =>
                  inner ℝ (beG (physIncrementKernel D N s t t') x y)
                    (regularisedForceKernel 2 χ a f s x y)))) ^ 2
        ∂(Measure.pi fun _ : Fin N => vlasovMeasure f s) ≤
      C * (N : ℝ)⁻¹ ^ 2 * Mg ^ 2 * a ^ (-1 : ℝ) := by
  haveI hprobs : IsProbabilityMeasure (vlasovMeasure f s) := by
    have hmap := (D.frame.pushes_measure s hs).map_eq
    rw [← hmap]
    infer_instance
  obtain ⟨C0, hC00, hrow⟩ :=
    regularisedForceKernel_row_sq_le D.base.limiting D.base.hT0 D.base.cutoff
  refine ⟨80 * C0, by positivity, fun a ha ha1 => ?_⟩
  let g : Phase → Phase → Pos := beG (physIncrementKernel D N s t t')
  let L : Phase → Phase → Pos :=
    fun x y : Phase => regularisedForceKernel 2 χ a f s x y
  have hgm : Measurable (Function.uncurry g) := by
    change Measurable (fun p : Phase × Phase =>
      beG (physIncrementKernel D N s t t') p.1 p.2)
    exact beG_physIncrementKernel_measurable D hs ht ht'
  have hLm : Measurable (Function.uncurry L) := by
    simpa only [L] using regularisedForceKernel_measurable D hs ha
  have hML0 : 0 ≤ 2 * a ^ (-2 : ℝ) := by positivity
  have hL_bd : ∀ x y : Phase, ‖L x y‖ ≤ 2 * a ^ (-2 : ℝ) := by
    intro x y
    simpa only [L] using regularisedForceKernel_norm_le D hs ha x y
  have hArow0 : 0 ≤ C0 * a ^ (-1 : ℝ) :=
    mul_nonneg hC00 (Real.rpow_nonneg ha.le _)
  have hL_row : ∀ x : Phase,
      ∫ y : Phase, ‖L x y‖ ^ 2 ∂(vlasovMeasure f s) ≤ C0 * a ^ (-1 : ℝ) := by
    intro x
    simpa only [L] using hrow a ha ha1 s hs x
  have hmain := forceRepeatedPairSum_residual_sq_le_of_Lrow (N := N)
    (μ := vlasovMeasure f s) hN g L hgm hLm hMg0 hML0 hArow0
    (by simpa only [g] using hQg_bd) hL_bd hL_row
  refine hmain.trans ?_
  have hEq : (N : ℝ)⁻¹ ^ 2 * (80 * Mg ^ 2 * (C0 * a ^ (-1 : ℝ))) =
      (80 * C0) * (N : ℝ)⁻¹ ^ 2 * Mg ^ 2 * a ^ (-1 : ℝ) := by ring
  rw [hEq]

end RieszChaos.ProofsB.E4Inc
