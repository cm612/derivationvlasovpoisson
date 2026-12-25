module

public import RieszChaos.ProofsB.E4Inc.E4IncConditionedPair
public import RieszChaos.ProofsB.E4Inc.E4IncForceBridge
public import RieszChaos.ProofsB.E4Inc.E4IncTripleKernel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.E4Inc

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

lemma truncatedForceKernel_norm_le
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {a : ℝ} (ha : 0 < a) (z z' : Phase) :
    ‖truncatedForceKernel χ a z z'‖ ≤ a ^ (-2 : ℝ) := by
  have hα : IsRieszExponent (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  exact pr_regKernel_bound hα hχ ha (position z - position z')

lemma truncatedForceKernel_measurable
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {a : ℝ} (ha : 0 < a) :
    Measurable (Function.uncurry (truncatedForceKernel χ a)) := by
  have hK : Measurable (regularisedKernel 2 χ a) := pr_regKernel_measurable hχ ha
  have hpos1 : Measurable (fun p : Phase × Phase => (p.1).1) :=
    measurable_fst.comp measurable_fst
  have hpos2 : Measurable (fun p : Phase × Phase => (p.2).1) :=
    measurable_fst.comp measurable_snd
  have h := hK.comp (hpos1.sub hpos2)
  change Measurable (fun p : Phase × Phase =>
    regularisedKernel 2 χ a (position p.1 - position p.2))
  exact h

/-- Pointwise inner-product square bound for two vector kernels. -/
lemma kernel_dot_sq_integral_le {μ : Measure Phase} [IsProbabilityMeasure μ]
    {g L : Phase → Phase → Pos}
    (hgm : Measurable (Function.uncurry g)) (hLm : Measurable (Function.uncurry L))
    {ML Rg : ℝ} (hML0 : 0 ≤ ML)
    (hL_bd : ∀ x y, ‖L x y‖ ≤ ML)
    (hg_int : Integrable (fun p : Phase × Phase => ‖g p.1 p.2‖ ^ 2) (μ.prod μ))
    (hg_le : ∫ p : Phase × Phase, ‖g p.1 p.2‖ ^ 2 ∂(μ.prod μ) ≤ Rg) :
    ∫ p : Phase × Phase, (inner ℝ (g p.1 p.2) (L p.1 p.2)) ^ 2 ∂(μ.prod μ) ≤
      ML ^ 2 * Rg := by
  let h : Phase × Phase → ℝ := fun p => inner ℝ (g p.1 p.2) (L p.1 p.2)
  have hhmeas : Measurable h :=
    continuous_inner.measurable.comp (hgm.prodMk hLm)
  have hh2meas : Measurable (fun p : Phase × Phase => (h p) ^ 2) := hhmeas.pow_const 2
  have hgn2_int : Integrable (fun p : Phase × Phase => ML ^ 2 * ‖g p.1 p.2‖ ^ 2)
      (μ.prod μ) := hg_int.const_mul (ML ^ 2)
  have hpt : ∀ p : Phase × Phase, (h p) ^ 2 ≤ ML ^ 2 * ‖g p.1 p.2‖ ^ 2 := by
    intro p
    have h1 := abs_real_inner_le_norm (g p.1 p.2) (L p.1 p.2)
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, mul_pow] at h2
    have hL2 : ‖L p.1 p.2‖ ^ 2 ≤ ML ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hL_bd p.1 p.2) 2
    have hg2 : 0 ≤ ‖g p.1 p.2‖ ^ 2 := sq_nonneg _
    change (inner ℝ (g p.1 p.2) (L p.1 p.2)) ^ 2 ≤ ML ^ 2 * ‖g p.1 p.2‖ ^ 2
    calc (inner ℝ (g p.1 p.2) (L p.1 p.2)) ^ 2
        ≤ ‖g p.1 p.2‖ ^ 2 * ‖L p.1 p.2‖ ^ 2 := h2
      _ ≤ ‖g p.1 p.2‖ ^ 2 * ML ^ 2 := mul_le_mul_of_nonneg_left hL2 hg2
      _ = ML ^ 2 * ‖g p.1 p.2‖ ^ 2 := by ring
  have hh2_int : Integrable (fun p : Phase × Phase => (h p) ^ 2) (μ.prod μ) := by
    refine hgn2_int.mono' hh2meas.aestronglyMeasurable ?_
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpt p
  have hmono := integral_mono hh2_int hgn2_int (fun p => hpt p)
  have hmono' : ∫ p : Phase × Phase, (h p) ^ 2 ∂(μ.prod μ) ≤
      ML ^ 2 * ∫ p : Phase × Phase, ‖g p.1 p.2‖ ^ 2 ∂(μ.prod μ) := by
    have hEq : ∫ p : Phase × Phase, ML ^ 2 * ‖g p.1 p.2‖ ^ 2 ∂(μ.prod μ) =
        ML ^ 2 * ∫ p : Phase × Phase, ‖g p.1 p.2‖ ^ 2 ∂(μ.prod μ) :=
      integral_const_mul _ _
    rwa [hEq] at hmono
  exact hmono'.trans (mul_le_mul_of_nonneg_left hg_le (sq_nonneg ML)) |>.trans_eq rfl

/-- **Repeated-pair centred residual estimate.**  For vector kernels `g, L` with
`‖L‖ ≤ ML`, `‖g‖` bounded and `‖g‖₂² ≤ Rg`, the ordered off-diagonal pair
average of `⟨g, L⟩`, after removing its two one-particle projections and the
overall mean, has squared `L²` norm at most `80 N⁻² ML² Rg`. -/
theorem forceRepeatedPairSum_residual_sq_le {N : ℕ} (hN : 2 ≤ N)
    {μ : Measure Phase} [IsProbabilityMeasure μ]
    (g L : Phase → Phase → Pos)
    (hgm : Measurable (Function.uncurry g)) (hLm : Measurable (Function.uncurry L))
    {Mg ML Rg : ℝ} (hMg0 : 0 ≤ Mg) (hML0 : 0 ≤ ML)
    (hg_bd : ∀ x y, ‖g x y‖ ≤ Mg) (hL_bd : ∀ x y, ‖L x y‖ ≤ ML)
    (hg_int : Integrable (fun p : Phase × Phase => ‖g p.1 p.2‖ ^ 2) (μ.prod μ))
    (hg_le : ∫ p : Phase × Phase, ‖g p.1 p.2‖ ^ 2 ∂(μ.prod μ) ≤ Rg) :
    ∫ W : Fin N → Phase,
        (forceRepeatedPairSum g L N W -
          (((N : ℝ) - 1) / (N : ℝ)) *
            ((N : ℝ)⁻¹ * ∑ i : Fin N,
                pairRowMean μ (fun x y : Phase => inner ℝ (g x y) (L x y)) (W i) +
              (N : ℝ)⁻¹ * ∑ i : Fin N,
                pairColMean μ (fun x y : Phase => inner ℝ (g x y) (L x y)) (W i) +
              pairOverallMean μ (fun x y : Phase => inner ℝ (g x y) (L x y)))) ^ 2
        ∂(Measure.pi fun _ : Fin N => μ) ≤
      (N : ℝ)⁻¹ ^ 2 * (80 * ML ^ 2 * Rg) := by
  let h : Phase → Phase → ℝ := fun x y => inner ℝ (g x y) (L x y)
  have hhm : Measurable (Function.uncurry h) := by
    have hhmeas : Measurable (fun p : Phase × Phase => inner ℝ (g p.1 p.2) (L p.1 p.2)) :=
      continuous_inner.measurable.comp (hgm.prodMk hLm)
    change Measurable (fun p : Phase × Phase => inner ℝ (g p.1 p.2) (L p.1 p.2))
    exact hhmeas
  have hhb : ∀ x y : Phase, |h x y| ≤ Mg * ML := by
    intro x y
    have h1 := abs_real_inner_le_norm (g x y) (L x y)
    have h2 := mul_le_mul (hg_bd x y) (hL_bd x y) (norm_nonneg _) hMg0
    exact h1.trans h2
  have hdot := kernel_dot_sq_integral_le hgm hLm (ML := ML) (Rg := Rg)
    hML0 hL_bd hg_int hg_le
  have hdot' : ∫ p : Phase × Phase, (h p.1 p.2) ^ 2 ∂(μ.prod μ) ≤ ML ^ 2 * Rg := by
    change ∫ p : Phase × Phase, (inner ℝ (g p.1 p.2) (L p.1 p.2)) ^ 2 ∂(μ.prod μ) ≤ ML ^ 2 * Rg
    exact hdot
  have hbase := orderedPair_residual_sq_le hN μ h hhm hhb
  have hbase' : ∫ W : Fin N → Phase,
        (forceRepeatedPairSum g L N W -
          (((N : ℝ) - 1) / (N : ℝ)) *
            ((N : ℝ)⁻¹ * ∑ i : Fin N,
                pairRowMean μ (fun x y : Phase => inner ℝ (g x y) (L x y)) (W i) +
              (N : ℝ)⁻¹ * ∑ i : Fin N,
                pairColMean μ (fun x y : Phase => inner ℝ (g x y) (L x y)) (W i) +
              pairOverallMean μ (fun x y : Phase => inner ℝ (g x y) (L x y)))) ^ 2
        ∂(Measure.pi fun _ : Fin N => μ) ≤
      (N : ℝ)⁻¹ ^ 2 * (80 * ML ^ 2 * Rg) := by
    have hbase2 : ∫ W : Fin N → Phase,
        (forceRepeatedPairSum g L N W -
          (((N : ℝ) - 1) / (N : ℝ)) *
            ((N : ℝ)⁻¹ * ∑ i : Fin N, pairRowMean μ h (W i) +
              (N : ℝ)⁻¹ * ∑ i : Fin N, pairColMean μ h (W i) +
              pairOverallMean μ h)) ^ 2
        ∂(Measure.pi fun _ : Fin N => μ) ≤
      (N : ℝ)⁻¹ ^ 2 * (80 * ∫ p : Phase × Phase, (h p.1 p.2) ^ 2 ∂(μ.prod μ)) := by
      simpa [forceRepeatedPairSum] using hbase
    have hmono := mul_le_mul_of_nonneg_left hdot' (sq_nonneg (N : ℝ)⁻¹)
    have hmono2 := mul_le_mul_of_nonneg_left hmono (by norm_num : (0 : ℝ) ≤ 80)
    calc
      _ ≤ (N : ℝ)⁻¹ ^ 2 * (80 * ∫ p : Phase × Phase, (h p.1 p.2) ^ 2 ∂(μ.prod μ)) := hbase2
      _ ≤ (N : ℝ)⁻¹ ^ 2 * (80 * (ML ^ 2 * Rg)) := by
          gcongr
      _ = (N : ℝ)⁻¹ ^ 2 * (80 * ML ^ 2 * Rg) := by ring
  exact hbase'
/-- **Repeated-pair bound with the truncated Coulomb force kernel.**  The
pointwise bound `‖K^a‖ ≤ a⁻²` gives the `ML = a⁻²` case of the centred
residual estimate. -/
theorem forceRepeatedPairSum_truncatedForce_residual_sq_le {N : ℕ} (hN : 2 ≤ N)
    {μ : Measure Phase} [IsProbabilityMeasure μ]
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {a : ℝ} (ha : 0 < a)
    (g : Phase → Phase → Pos) (hgm : Measurable (Function.uncurry g))
    {Mg Rg : ℝ} (hMg0 : 0 ≤ Mg)
    (hg_bd : ∀ x y, ‖g x y‖ ≤ Mg)
    (hg_int : Integrable (fun p : Phase × Phase => ‖g p.1 p.2‖ ^ 2) (μ.prod μ))
    (hg_le : ∫ p : Phase × Phase, ‖g p.1 p.2‖ ^ 2 ∂(μ.prod μ) ≤ Rg) :
    ∫ W : Fin N → Phase,
        (forceRepeatedPairSum g (truncatedForceKernel χ a) N W -
          (((N : ℝ) - 1) / (N : ℝ)) *
            ((N : ℝ)⁻¹ * ∑ i : Fin N,
                pairRowMean μ (fun x y : Phase =>
                  inner ℝ (g x y) (truncatedForceKernel χ a x y)) (W i) +
              (N : ℝ)⁻¹ * ∑ i : Fin N,
                pairColMean μ (fun x y : Phase =>
                  inner ℝ (g x y) (truncatedForceKernel χ a x y)) (W i) +
              pairOverallMean μ (fun x y : Phase =>
                inner ℝ (g x y) (truncatedForceKernel χ a x y)))) ^ 2
        ∂(Measure.pi fun _ : Fin N => μ) ≤
      (N : ℝ)⁻¹ ^ 2 * (80 * (a ^ (-2 : ℝ)) ^ 2 * Rg) := by
  have hLm := truncatedForceKernel_measurable hχ ha
  have hL_bd := truncatedForceKernel_norm_le hχ ha
  exact forceRepeatedPairSum_residual_sq_le (N := N) (μ := μ) hN g (truncatedForceKernel χ a) hgm hLm
    hMg0 (Real.rpow_nonneg ha.le _) hg_bd hL_bd hg_int hg_le

/-- **Common-label conditioned three-particle estimate.**  For a centred pair
kernel with `‖∇Q‖₂² ≤ Rg` and a centred force kernel with row/column `L²`
bounds `≤ C₀ a⁻¹`, the normalized distinct-triple sum has squared `L²` norm
at most `C a⁻¹ Rg`, and its `L²` norm is at most `C' a⁻¹ᐟ² ‖∇Q‖₂`. -/
theorem tripleDotSum_conditioned_sq_le {N : ℕ} (hN : 2 ≤ N)
    {μ : Measure Phase} [IsProbabilityMeasure μ]
    (g L : Phase → Phase → Pos)
    (hgm : Measurable (Function.uncurry g)) (hLm : Measurable (Function.uncurry L))
    {Mg ML C0 Rg : ℝ} (hC00 : 0 ≤ C0)
    (hg_bd : ∀ x y, ‖g x y‖ ≤ Mg) (hL_bd : ∀ x z, ‖L x z‖ ≤ ML)
    (hg_cent : ∀ x, ∫ y, g x y ∂μ = 0) (hL_cent : ∀ x, ∫ z, L x z ∂μ = 0)
    {a : ℝ} (ha : 0 < a) (hRg0 : 0 ≤ Rg)
    (hg_int : ∫ x, ∫ y, ‖g x y‖ ^ 2 ∂μ ∂μ ≤ Rg)
    (hL_row : ∀ x, ∫ z, ‖L x z‖ ^ 2 ∂μ ≤ C0 * a ^ (-1 : ℝ))
    (hL_col : ∀ z, ∫ x, ‖L x z‖ ^ 2 ∂μ ≤ C0 * a ^ (-1 : ℝ)) :
    ∫ W : Fin N → Phase, (tripleDotSum g L N W) ^ 2
        ∂(Measure.pi fun _ : Fin N => μ) ≤
      ((Real.sqrt 6 + Real.sqrt 2) ^ 2 * C0) * a ^ (-1 : ℝ) * Rg := by
  have hA0 : 0 ≤ C0 * a ^ (-1 : ℝ) := mul_nonneg hC00 (Real.rpow_nonneg ha.le _)
  have hmain := tripleDot_l2_decomp hN μ g L hgm hLm hg_bd hL_bd hg_cent hL_cent
    hRg0 hA0 hA0 hg_int hL_row hL_col
  -- factor the constant
  let X : ℝ := Rg * (C0 * a ^ (-1 : ℝ))
  have hX0 : 0 ≤ X := mul_nonneg hRg0 hA0
  have hNinv_le : (N : ℝ)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ (by positivity)]
    exact_mod_cast (by omega : 1 ≤ N)
  have hNinv0 : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (by positivity)
  have hfirst : Real.sqrt (6 * (N : ℝ)⁻¹ * X) ≤ Real.sqrt (6 * X) := by
    apply Real.sqrt_le_sqrt
    have : (N : ℝ)⁻¹ ≤ 1 := hNinv_le
    nlinarith [hX0]
  have hsq : (Real.sqrt (6 * (N : ℝ)⁻¹ * X) +
        Real.sqrt (2 * X)) ^ 2 ≤
      (Real.sqrt 6 + Real.sqrt 2) ^ 2 * X := by
    have h6 : Real.sqrt (6 * X) = Real.sqrt 6 * Real.sqrt X :=
      Real.sqrt_mul (by norm_num) X
    have h2 : Real.sqrt (2 * X) = Real.sqrt 2 * Real.sqrt X :=
      Real.sqrt_mul (by norm_num) X
    have hsum_nonneg : 0 ≤ Real.sqrt (6 * (N : ℝ)⁻¹ * X) +
        Real.sqrt (2 * X) := by positivity
    have hsum_le : Real.sqrt (6 * (N : ℝ)⁻¹ * X) + Real.sqrt (2 * X) ≤
        (Real.sqrt 6 + Real.sqrt 2) * Real.sqrt X := by
      have hRHS : (Real.sqrt 6 + Real.sqrt 2) * Real.sqrt X =
          Real.sqrt (6 * X) + Real.sqrt (2 * X) := by
        rw [add_mul, ← h6, ← h2]
      rw [hRHS]
      exact add_le_add hfirst le_rfl
    calc (Real.sqrt (6 * (N : ℝ)⁻¹ * X) + Real.sqrt (2 * X)) ^ 2
        ≤ ((Real.sqrt 6 + Real.sqrt 2) * Real.sqrt X) ^ 2 :=
          pow_le_pow_left₀ hsum_nonneg hsum_le 2
      _ = (Real.sqrt 6 + Real.sqrt 2) ^ 2 * X := by
          rw [mul_pow, Real.sq_sqrt hX0]
  dsimp [X] at hsq
  have hsq' : (Real.sqrt (6 * (N : ℝ)⁻¹ * (Rg * (C0 * a ^ (-1 : ℝ)))) +
        Real.sqrt (2 * (Rg * (C0 * a ^ (-1 : ℝ))))) ^ 2 ≤
      ((Real.sqrt 6 + Real.sqrt 2) ^ 2 * C0) * a ^ (-1 : ℝ) * Rg := by
    refine hsq.trans_eq ?_
    ring
  exact hmain.trans hsq'

end RieszChaos.ProofsB.E4Inc
