module

public import RieszChaos.ProofsB.E4Inc.E4IncConditionedPairCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.E4Inc

open RieszChaos RieszChaos.ProofsB

variable {X : Type*} [MeasurableSpace X]


/-- Mean of `pairRowMean μ h` is zero. -/
lemma pairRowMean_mean_zero {μ : Measure X} [IsProbabilityMeasure μ]
    (h : X → X → ℝ) (hhm : Measurable (Function.uncurry h))
    {C : ℝ} (hhb : ∀ x y, |h x y| ≤ C) :
    ∫ x : X, pairRowMean μ h x ∂μ = 0 := by
  have hI : Integrable (Function.uncurry h) (μ.prod μ) :=
    integrable_bdd_prob hhm (fun p => hhb p.1 p.2)
  have hrow_int : Integrable (fun x : X => ∫ y : X, h x y ∂μ) μ :=
    hI.integral_prod_left
  have hFub : ∫ x : X, (∫ y : X, h x y ∂μ) ∂μ = pairOverallMean μ h :=
    (integral_prod (Function.uncurry h) hI).symm
  unfold pairRowMean
  rw [integral_sub hrow_int (integrable_const (pairOverallMean μ h)), hFub]
  simp [probReal_univ]

/-- Mean of `pairColMean μ h` is zero. -/
lemma pairColMean_mean_zero {μ : Measure X} [IsProbabilityMeasure μ]
    (h : X → X → ℝ) (hhm : Measurable (Function.uncurry h))
    {C : ℝ} (hhb : ∀ x y, |h x y| ≤ C) :
    ∫ y : X, pairColMean μ h y ∂μ = 0 := by
  have hI : Integrable (Function.uncurry h) (μ.prod μ) :=
    integrable_bdd_prob hhm (fun p => hhb p.1 p.2)
  have hcol_int : Integrable (fun y : X => ∫ x : X, h x y ∂μ) μ :=
    hI.integral_prod_right
  have hFub : ∫ y : X, (∫ x : X, h x y ∂μ) ∂μ = pairOverallMean μ h :=
    (integral_prod_symm (Function.uncurry h) hI).symm
  unfold pairColMean
  rw [integral_sub hcol_int (integrable_const (pairOverallMean μ h)), hFub]
  simp [probReal_univ]

/-- Squared `L²` bound for the row-mean projection after subtracting the
overall mean. -/
lemma pairRowMean_sq_le {μ : Measure X} [IsProbabilityMeasure μ]
    (h : X → X → ℝ) (hhm : Measurable (Function.uncurry h))
    {C : ℝ} (hhb : ∀ x y, |h x y| ≤ C) :
    ∫ x : X, (pairRowMean μ h x) ^ 2 ∂μ ≤
      4 * ∫ p : X × X, (h p.1 p.2) ^ 2 ∂(μ.prod μ) := by
  haveI : IsProbabilityMeasure (μ.prod μ) := inferInstance
  let R : X → ℝ := pairRowMean μ h
  let M : ℝ := pairOverallMean μ h
  have hrow_meas : Measurable (fun x : X => ∫ y : X, h x y ∂μ) :=
    hhm.stronglyMeasurable.integral_prod_right'.measurable
  have hR_meas : Measurable R := hrow_meas.sub measurable_const
  have hlin_bd : ∀ x : X, |∫ y : X, h x y ∂μ| ≤ |C| := by
    intro x
    have hI : Integrable (fun y : X => h x y) μ :=
      integrable_bdd_prob (hhm.comp (measurable_const.prodMk measurable_id))
        (fun y => hhb x y)
    calc |∫ y : X, h x y ∂μ| ≤ ∫ y : X, |h x y| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _y : X, |C| ∂μ := integral_mono hI.abs (integrable_const _)
          (fun y => le_trans (hhb x y) (le_abs_self C))
      _ = |C| := by rw [integral_const, probReal_univ]; simp
  have hM_bd : |M| ≤ |C| := by
    dsimp [M, pairOverallMean]
    have hI : Integrable (Function.uncurry h) (μ.prod μ) :=
      integrable_bdd_prob hhm (fun p => hhb p.1 p.2)
    calc |∫ p : X × X, h p.1 p.2 ∂(μ.prod μ)|
        ≤ ∫ p : X × X, |h p.1 p.2| ∂(μ.prod μ) := abs_integral_le_integral_abs
      _ ≤ ∫ _p : X × X, |C| ∂(μ.prod μ) :=
          integral_mono hI.abs (integrable_const _)
            (fun p => le_trans (hhb p.1 p.2) (le_abs_self C))
      _ = |C| := by rw [integral_const, probReal_univ]; simp
  have hR_bd : ∀ x : X, |R x| ≤ 2 * |C| := by
    intro x
    dsimp [R, pairRowMean]
    calc |(∫ y : X, h x y ∂μ) - M| ≤ |∫ y : X, h x y ∂μ| + |M| := abs_sub _ _
      _ ≤ |C| + |C| := add_le_add (hlin_bd x) hM_bd
      _ = 2 * |C| := by ring
  have hR2_int : Integrable (fun x : X => (R x) ^ 2) μ :=
    integrable_bdd_prob (hR_meas.pow_const 2) (fun x => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hR_bd x) 2)
  have hrow_mean_le := rowMean_sq_le (μ := μ) h hhm hhb
  have hM_sq : M ^ 2 ≤ ∫ p : X × X, (h p.1 p.2) ^ 2 ∂(μ.prod μ) := by
    have h := sq_integral_le_integral_sq (ν := μ.prod μ) hhm (fun p => hhb p.1 p.2)
    dsimp [M, pairOverallMean]; exact h
  have hrow2_int : Integrable (fun x : X => (∫ y : X, h x y ∂μ) ^ 2) μ :=
    integrable_bdd_prob (hrow_meas.pow_const 2) (fun x => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hlin_bd x) 2)
  have hpt : ∀ x, (R x) ^ 2 ≤ 2 * (∫ y : X, h x y ∂μ) ^ 2 + 2 * M ^ 2 := by
    intro x
    have hx : R x = (∫ y : X, h x y ∂μ) - M := rfl
    rw [hx]
    nlinarith [sq_nonneg ((∫ y : X, h x y ∂μ) - M),
      sq_nonneg ((∫ y : X, h x y ∂μ) + M)]
  have hmono := integral_mono hR2_int
    ((hrow2_int.const_mul 2).add (integrable_const (2 * M ^ 2))) hpt
  have hmono' : ∫ x : X, (R x) ^ 2 ∂μ ≤
      ∫ x : X, (2 * (∫ y : X, h x y ∂μ) ^ 2 + 2 * M ^ 2) ∂μ := by
    simpa only [Pi.add_apply] using hmono
  have hsum_eq : ∫ x : X, (2 * (∫ y : X, h x y ∂μ) ^ 2 + 2 * M ^ 2) ∂μ =
      2 * ∫ x : X, (∫ y : X, h x y ∂μ) ^ 2 ∂μ + 2 * M ^ 2 := by
    have h := integral_add (hrow2_int.const_mul 2) (integrable_const (2 * M ^ 2))
    simpa [Pi.add_apply, integral_const_mul, integral_const, probReal_univ, one_smul] using h
  rw [hsum_eq] at hmono'
  nlinarith [hmono', hrow_mean_le, hM_sq]

/-- Squared `L²` bound for the column-mean projection after subtracting the
overall mean. -/
lemma pairColMean_sq_le {μ : Measure X} [IsProbabilityMeasure μ]
    (h : X → X → ℝ) (hhm : Measurable (Function.uncurry h))
    {C : ℝ} (hhb : ∀ x y, |h x y| ≤ C) :
    ∫ y : X, (pairColMean μ h y) ^ 2 ∂μ ≤
      4 * ∫ p : X × X, (h p.1 p.2) ^ 2 ∂(μ.prod μ) := by
  haveI : IsProbabilityMeasure (μ.prod μ) := inferInstance
  have hswap : Measurable (Function.uncurry (fun a b : X => h b a)) := by
    have hfun : Function.uncurry (fun a b : X => h b a) =
        (Function.uncurry h) ∘ Prod.swap := by
      funext p; rfl
    rw [hfun]
    exact hhm.comp measurable_swap
  have hrow := pairRowMean_sq_le (μ := μ) (h := fun a b => h b a) hswap
    (fun a b => hhb b a)
  have hmp : MeasurePreserving (Prod.swap : X × X → X × X) (μ.prod μ) (μ.prod μ) :=
    MeasureTheory.Measure.measurePreserving_swap
  have h2 : (∫ p : X × X, (h p.2 p.1) ^ 2 ∂(μ.prod μ)) =
      ∫ p : X × X, (h p.1 p.2) ^ 2 ∂(μ.prod μ) := by
    have hcomp := hmp.integral_comp' (f := MeasurableEquiv.prodComm)
      (g := fun p : X × X => (h p.1 p.2) ^ 2)
    have hcomp' : ∫ x : X × X, (h x.2 x.1) ^ 2 ∂(μ.prod μ) =
        ∫ y : X × X, (h y.1 y.2) ^ 2 ∂(μ.prod μ) := by
      simpa [MeasurableEquiv.prodComm, Prod.swap] using hcomp
    exact hcomp'
  rw [h2] at hrow
  -- `pairRowMean` on the swapped kernel is `pairColMean` of the original
  have hoverall : pairOverallMean μ (fun a b : X => h b a) = pairOverallMean μ h := by
    dsimp [pairOverallMean]
    have hcomp := hmp.integral_comp' (f := MeasurableEquiv.prodComm)
      (g := fun p : X × X => h p.1 p.2)
    have hcomp' : ∫ x : X × X, h x.2 x.1 ∂(μ.prod μ) =
        ∫ y : X × X, h y.1 y.2 ∂(μ.prod μ) := by
      simpa [MeasurableEquiv.prodComm, Prod.swap] using hcomp
    exact hcomp'
  have hfun : (fun a : X => pairRowMean μ (fun x y : X => h y x) a) =
      fun y : X => pairColMean μ h y := by
    funext y
    simp only [pairRowMean, pairColMean, hoverall]
  have hfin : (∫ y : X, (pairRowMean μ (fun x y : X => h y x) y) ^ 2 ∂μ) =
      ∫ y : X, (pairColMean μ h y) ^ 2 ∂μ := by
    simp [hfun]
  rw [hfin] at hrow
  exact hrow

/-- The centred pair residual bound with an explicit numerical factor. -/
theorem orderedPair_residual_sq_le {N : ℕ} (hN : 2 ≤ N)
    (μ : Measure X) [IsProbabilityMeasure μ]
    (h : X → X → ℝ) (hhm : Measurable (Function.uncurry h))
    {C : ℝ} (hhb : ∀ x y, |h x y| ≤ C) :
    ∫ W : Fin N → X,
        ((((N : ℝ)⁻¹) ^ 2 * ∑ i : Fin N, ∑ j : Fin N,
              if i ≠ j then h (W i) (W j) else 0) -
            (((N : ℝ) - 1) / (N : ℝ) *
              ((N : ℝ)⁻¹ * ∑ i : Fin N, pairRowMean μ h (W i) +
                (N : ℝ)⁻¹ * ∑ i : Fin N, pairColMean μ h (W i) +
                pairOverallMean μ h))) ^ 2
        ∂(Measure.pi fun _ : Fin N => μ) ≤
      (N : ℝ)⁻¹ ^ 2 *
        (80 * ∫ p : X × X, (h p.1 p.2) ^ 2 ∂(μ.prod μ)) := by
  have hbase := orderedPair_decomp_residual hN μ h hhm hhb
  have hcent := pairCenteredKernel_sq_le (μ := μ) h hhm hhb
  calc
    ∫ W : Fin N → X,
        ((((N : ℝ)⁻¹) ^ 2 * ∑ i : Fin N, ∑ j : Fin N,
              if i ≠ j then h (W i) (W j) else 0) -
            (((N : ℝ) - 1) / (N : ℝ) *
              ((N : ℝ)⁻¹ * ∑ i : Fin N, pairRowMean μ h (W i) +
                (N : ℝ)⁻¹ * ∑ i : Fin N, pairColMean μ h (W i) +
                pairOverallMean μ h))) ^ 2
        ∂(Measure.pi fun _ : Fin N => μ)
        ≤ (N : ℝ)⁻¹ ^ 2 *
            (2 * ∫ p : X × X, (pairCenteredKernel μ h p.1 p.2) ^ 2 ∂(μ.prod μ)) := hbase
    _ ≤ (N : ℝ)⁻¹ ^ 2 *
          (2 * (40 * ∫ p : X × X, (h p.1 p.2) ^ 2 ∂(μ.prod μ))) := by
        gcongr
    _ = (N : ℝ)⁻¹ ^ 2 *
          (80 * ∫ p : X × X, (h p.1 p.2) ^ 2 ∂(μ.prod μ)) := by ring

/-- Squared `L²` bound for the empirical row-mean projection. -/
theorem empirical_pairRowMean_sq_le {N : ℕ} (hN : 1 ≤ N)
    {μ : Measure X} [IsProbabilityMeasure μ]
    (h : X → X → ℝ) (hhm : Measurable (Function.uncurry h))
    {C : ℝ} (hhb : ∀ x y, |h x y| ≤ C) :
    ∫ W : Fin N → X,
        ((N : ℝ)⁻¹ * ∑ i : Fin N, pairRowMean μ h (W i)) ^ 2
        ∂(Measure.pi fun _ : Fin N => μ) ≤
      (N : ℝ)⁻¹ * (4 * ∫ p : X × X, (h p.1 p.2) ^ 2 ∂(μ.prod μ)) := by
  have hrow_mean_le := pairRowMean_sq_le (μ := μ) h hhm hhb
  have hrow_zero := pairRowMean_mean_zero (μ := μ) h hhm hhb
  have hrow_meas : Measurable (fun x : X => ∫ y : X, h x y ∂μ) :=
    hhm.stronglyMeasurable.integral_prod_right'.measurable
  have hR_meas : Measurable (pairRowMean μ h) := hrow_meas.sub measurable_const
  have hR_bd : ∀ x : X, |pairRowMean μ h x| ≤ 3 * |C| := by
    intro x
    have hlin : |∫ y : X, h x y ∂μ| ≤ |C| := by
      have hI : Integrable (fun y : X => h x y) μ :=
        integrable_bdd_prob (hhm.comp (measurable_const.prodMk measurable_id))
          (fun y => hhb x y)
      calc |∫ y : X, h x y ∂μ| ≤ ∫ y : X, |h x y| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _y : X, |C| ∂μ := integral_mono hI.abs (integrable_const _)
            (fun y => le_trans (hhb x y) (le_abs_self C))
        _ = |C| := by rw [integral_const, probReal_univ]; simp
    have hM_bd : |pairOverallMean μ h| ≤ |C| := by
      dsimp [pairOverallMean]
      have hI : Integrable (Function.uncurry h) (μ.prod μ) :=
        integrable_bdd_prob hhm (fun p => hhb p.1 p.2)
      calc |∫ p : X × X, h p.1 p.2 ∂(μ.prod μ)|
          ≤ ∫ p : X × X, |h p.1 p.2| ∂(μ.prod μ) := abs_integral_le_integral_abs
        _ ≤ ∫ _p : X × X, |C| ∂(μ.prod μ) :=
            integral_mono hI.abs (integrable_const _)
              (fun p => le_trans (hhb p.1 p.2) (le_abs_self C))
        _ = |C| := by rw [integral_const, probReal_univ]; simp
    dsimp [pairRowMean]
    calc |(∫ y : X, h x y ∂μ) - pairOverallMean μ h|
        ≤ |∫ y : X, h x y ∂μ| + |pairOverallMean μ h| := abs_sub _ _
      _ ≤ |C| + |C| := add_le_add hlin hM_bd
      _ ≤ 3 * |C| := by nlinarith [abs_nonneg C]
  exact (empiricalMean_sq_le hN μ (pairRowMean μ h) hR_meas hR_bd hrow_zero).trans
    (mul_le_mul_of_nonneg_left hrow_mean_le (inv_nonneg.mpr (by positivity)))

/-- Squared `L²` bound for the empirical column-mean projection. -/
theorem empirical_pairColMean_sq_le {N : ℕ} (hN : 1 ≤ N)
    {μ : Measure X} [IsProbabilityMeasure μ]
    (h : X → X → ℝ) (hhm : Measurable (Function.uncurry h))
    {C : ℝ} (hhb : ∀ x y, |h x y| ≤ C) :
    ∫ W : Fin N → X,
        ((N : ℝ)⁻¹ * ∑ i : Fin N, pairColMean μ h (W i)) ^ 2
        ∂(Measure.pi fun _ : Fin N => μ) ≤
      (N : ℝ)⁻¹ * (4 * ∫ p : X × X, (h p.1 p.2) ^ 2 ∂(μ.prod μ)) := by
  have hcol_mean_le := pairColMean_sq_le (μ := μ) h hhm hhb
  have hcol_zero := pairColMean_mean_zero (μ := μ) h hhm hhb
  have hcol_meas : Measurable (fun y : X => ∫ x : X, h x y ∂μ) :=
    ((hhm.comp measurable_swap).stronglyMeasurable.integral_prod_right').measurable
  have hS_meas : Measurable (pairColMean μ h) := hcol_meas.sub measurable_const
  have hS_bd : ∀ y : X, |pairColMean μ h y| ≤ 3 * |C| := by
    intro y
    have hlin : |∫ x : X, h x y ∂μ| ≤ |C| := by
      have hI : Integrable (fun x : X => h x y) μ :=
        integrable_bdd_prob (hhm.comp (measurable_id.prodMk measurable_const))
          (fun x => hhb x y)
      calc |∫ x : X, h x y ∂μ| ≤ ∫ x : X, |h x y| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _x : X, |C| ∂μ := integral_mono hI.abs (integrable_const _)
            (fun x => le_trans (hhb x y) (le_abs_self C))
        _ = |C| := by rw [integral_const, probReal_univ]; simp
    have hM_bd : |pairOverallMean μ h| ≤ |C| := by
      dsimp [pairOverallMean]
      have hI : Integrable (Function.uncurry h) (μ.prod μ) :=
        integrable_bdd_prob hhm (fun p => hhb p.1 p.2)
      calc |∫ p : X × X, h p.1 p.2 ∂(μ.prod μ)|
          ≤ ∫ p : X × X, |h p.1 p.2| ∂(μ.prod μ) := abs_integral_le_integral_abs
        _ ≤ ∫ _p : X × X, |C| ∂(μ.prod μ) :=
            integral_mono hI.abs (integrable_const _)
              (fun p => le_trans (hhb p.1 p.2) (le_abs_self C))
        _ = |C| := by rw [integral_const, probReal_univ]; simp
    dsimp [pairColMean]
    calc |(∫ x : X, h x y ∂μ) - pairOverallMean μ h|
        ≤ |∫ x : X, h x y ∂μ| + |pairOverallMean μ h| := abs_sub _ _
      _ ≤ |C| + |C| := add_le_add hlin hM_bd
      _ ≤ 3 * |C| := by nlinarith [abs_nonneg C]
  exact (empiricalMean_sq_le hN μ (pairColMean μ h) hS_meas hS_bd hcol_zero).trans
    (mul_le_mul_of_nonneg_left hcol_mean_le (inv_nonneg.mpr (by positivity)))

end RieszChaos.ProofsB.E4Inc
