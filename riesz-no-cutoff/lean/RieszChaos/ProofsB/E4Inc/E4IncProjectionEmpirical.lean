module

public import RieszChaos.ProofsB.E4Inc.E4IncProjection
public import RieszChaos.ProofsB.E4Inc.E4IncPhysicalTriple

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

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

/-- Boundedness of the row-mean projection in terms of the kernel bound. -/
lemma pairRowMean_abs_le {μ : Measure Phase} [IsProbabilityMeasure μ]
    {h : Phase → Phase → ℝ} (hhm : Measurable (Function.uncurry h))
    {C : ℝ} (hC0 : 0 ≤ C) (hhb : ∀ x y : Phase, |h x y| ≤ C) (x : Phase) :
    |pairRowMean μ h x| ≤ 2 * C := by
  have hslice : Integrable (fun y : Phase => h x y) μ :=
    integrable_bdd_prob (hhm.comp (measurable_const.prodMk measurable_id))
      (fun y => hhb x y)
  have hrow_bd : |(∫ y : Phase, h x y ∂μ)| ≤ C := by
    calc |∫ y : Phase, h x y ∂μ| ≤ ∫ y : Phase, |h x y| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _y : Phase, C ∂μ := integral_mono hslice.abs (integrable_const _) (fun y => hhb x y)
      _ = C := by rw [integral_const, probReal_univ]; simp
  have hM_bd : |pairOverallMean μ h| ≤ C := by
    have hh_int : Integrable (Function.uncurry h) (μ.prod μ) :=
      integrable_bdd_prob hhm (fun p => hhb p.1 p.2)
    dsimp [pairOverallMean]
    calc |∫ p : Phase × Phase, h p.1 p.2 ∂(μ.prod μ)|
        ≤ ∫ p : Phase × Phase, |h p.1 p.2| ∂(μ.prod μ) := abs_integral_le_integral_abs
      _ ≤ ∫ _p : Phase × Phase, C ∂(μ.prod μ) :=
          integral_mono hh_int.abs (integrable_const _) (fun p => hhb p.1 p.2)
      _ = C := by rw [integral_const, probReal_univ]; simp
  dsimp [pairRowMean]
  exact (abs_sub _ _).trans (by linarith)

/-- **Empirical one-particle row projection bound.**  The empirical row mean
of `h = ⟨g, L⟩` has squared `L²` norm at most `N⁻¹ · 4 A Rg`. -/
theorem empirical_pairRowMean_dot_sq_le {N : ℕ} (hN : 1 ≤ N)
    {μ : Measure Phase} [IsProbabilityMeasure μ]
    (g L : Phase → Phase → Pos)
    (hgm : Measurable (Function.uncurry g)) (hLm : Measurable (Function.uncurry L))
    {Mg ML A Rg : ℝ} (hMg0 : 0 ≤ Mg) (hML0 : 0 ≤ ML) (hA0 : 0 ≤ A) (hRg0 : 0 ≤ Rg)
    (hg_bd : ∀ x y : Phase, ‖g x y‖ ≤ Mg)
    (hL_bd : ∀ x y : Phase, ‖L x y‖ ≤ ML)
    (hg_int : Integrable (fun p : Phase × Phase => ‖g p.1 p.2‖ ^ 2) (μ.prod μ))
    (hg_le : ∫ p : Phase × Phase, ‖g p.1 p.2‖ ^ 2 ∂(μ.prod μ) ≤ Rg)
    (hL_row : ∀ x : Phase, ∫ y : Phase, ‖L x y‖ ^ 2 ∂μ ≤ A) :
    ∫ W : Fin N → Phase,
        ((N : ℝ)⁻¹ * ∑ i : Fin N,
          pairRowMean μ (fun x y : Phase => inner ℝ (g x y) (L x y)) (W i)) ^ 2
        ∂(Measure.pi fun _ : Fin N => μ) ≤
      (N : ℝ)⁻¹ * (4 * A * Rg) := by
  let h : Phase → Phase → ℝ := fun x y => inner ℝ (g x y) (L x y)
  have hhm : Measurable (Function.uncurry h) := by
    have hh : Measurable (fun p : Phase × Phase => inner ℝ (g p.1 p.2) (L p.1 p.2)) :=
      continuous_inner.measurable.comp (hgm.prodMk hLm)
    change Measurable (fun p : Phase × Phase => inner ℝ (g p.1 p.2) (L p.1 p.2))
    exact hh
  have hhb : ∀ x y : Phase, |h x y| ≤ Mg * ML := by
    intro x y
    have h1 := abs_real_inner_le_norm (g x y) (L x y)
    have h2 := mul_le_mul (hg_bd x y) (hL_bd x y) (norm_nonneg _) hMg0
    exact h1.trans h2
  have hrow_int : ∫ x : Phase, (pairRowMean μ h x) ^ 2 ∂μ ≤ 4 * A * Rg :=
    pairRowMean_dot_sq_le g L hgm hLm hMg0 hML0 hA0 hRg0 hg_bd hL_bd hg_int hg_le hL_row
  have hrow_zero : ∫ x : Phase, pairRowMean μ h x ∂μ = 0 :=
    pairRowMean_mean_zero h hhm hhb
  have hrow_meas : Measurable (pairRowMean μ h) :=
    (hhm.stronglyMeasurable.integral_prod_right'.measurable).sub measurable_const
  have hC0 : 0 ≤ Mg * ML := mul_nonneg hMg0 hML0
  have hrow_bd : ∀ x : Phase, |pairRowMean μ h x| ≤ Mg * ML * 2 := by
    intro x
    simpa [mul_comm] using pairRowMean_abs_le hhm hC0 hhb x
  calc ∫ W : Fin N → Phase,
        ((N : ℝ)⁻¹ * ∑ i : Fin N, pairRowMean μ h (W i)) ^ 2
        ∂(Measure.pi fun _ : Fin N => μ)
      ≤ (N : ℝ)⁻¹ * ∫ x : Phase, (pairRowMean μ h x) ^ 2 ∂μ :=
        empiricalMean_sq_le hN μ (pairRowMean μ h) hrow_meas hrow_bd hrow_zero
    _ ≤ (N : ℝ)⁻¹ * (4 * A * Rg) :=
        mul_le_mul_of_nonneg_left hrow_int (inv_nonneg.mpr (by positivity))

/-- Boundedness of the column-mean projection in terms of the kernel bound. -/
lemma pairColMean_abs_le {μ : Measure Phase} [IsProbabilityMeasure μ]
    {h : Phase → Phase → ℝ} (hhm : Measurable (Function.uncurry h))
    {C : ℝ} (hC0 : 0 ≤ C) (hhb : ∀ x y : Phase, |h x y| ≤ C) (y : Phase) :
    |pairColMean μ h y| ≤ 2 * C := by
  have hslice : Integrable (fun x : Phase => h x y) μ :=
    integrable_bdd_prob (hhm.comp (measurable_id.prodMk measurable_const))
      (fun x => hhb x y)
  have hcol_bd : |(∫ x : Phase, h x y ∂μ)| ≤ C := by
    calc |∫ x : Phase, h x y ∂μ| ≤ ∫ x : Phase, |h x y| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _x : Phase, C ∂μ := integral_mono hslice.abs (integrable_const _) (fun x => hhb x y)
      _ = C := by rw [integral_const, probReal_univ]; simp
  have hM_bd : |pairOverallMean μ h| ≤ C := by
    have hh_int : Integrable (Function.uncurry h) (μ.prod μ) :=
      integrable_bdd_prob hhm (fun p => hhb p.1 p.2)
    dsimp [pairOverallMean]
    calc |∫ p : Phase × Phase, h p.1 p.2 ∂(μ.prod μ)|
        ≤ ∫ p : Phase × Phase, |h p.1 p.2| ∂(μ.prod μ) := abs_integral_le_integral_abs
      _ ≤ ∫ _p : Phase × Phase, C ∂(μ.prod μ) :=
          integral_mono hh_int.abs (integrable_const _) (fun p => hhb p.1 p.2)
      _ = C := by rw [integral_const, probReal_univ]; simp
  dsimp [pairColMean]
  exact (abs_sub _ _).trans (by linarith)

/-- **Empirical one-particle column projection bound.** -/
theorem empirical_pairColMean_dot_sq_le {N : ℕ} (hN : 1 ≤ N)
    {μ : Measure Phase} [IsProbabilityMeasure μ]
    (g L : Phase → Phase → Pos)
    (hgm : Measurable (Function.uncurry g)) (hLm : Measurable (Function.uncurry L))
    {Mg ML A Rg : ℝ} (hMg0 : 0 ≤ Mg) (hML0 : 0 ≤ ML) (hA0 : 0 ≤ A) (hRg0 : 0 ≤ Rg)
    (hg_bd : ∀ x y : Phase, ‖g x y‖ ≤ Mg)
    (hL_bd : ∀ x y : Phase, ‖L x y‖ ≤ ML)
    (hg_int : Integrable (fun p : Phase × Phase => ‖g p.1 p.2‖ ^ 2) (μ.prod μ))
    (hg_le : ∫ p : Phase × Phase, ‖g p.1 p.2‖ ^ 2 ∂(μ.prod μ) ≤ Rg)
    (hL_col : ∀ y : Phase, ∫ x : Phase, ‖L x y‖ ^ 2 ∂μ ≤ A) :
    ∫ W : Fin N → Phase,
        ((N : ℝ)⁻¹ * ∑ i : Fin N,
          pairColMean μ (fun x y : Phase => inner ℝ (g x y) (L x y)) (W i)) ^ 2
        ∂(Measure.pi fun _ : Fin N => μ) ≤
      (N : ℝ)⁻¹ * (4 * A * Rg) := by
  let h : Phase → Phase → ℝ := fun x y => inner ℝ (g x y) (L x y)
  have hhm : Measurable (Function.uncurry h) := by
    have hh : Measurable (fun p : Phase × Phase => inner ℝ (g p.1 p.2) (L p.1 p.2)) :=
      continuous_inner.measurable.comp (hgm.prodMk hLm)
    change Measurable (fun p : Phase × Phase => inner ℝ (g p.1 p.2) (L p.1 p.2))
    exact hh
  have hhb : ∀ x y : Phase, |h x y| ≤ Mg * ML := by
    intro x y
    have h1 := abs_real_inner_le_norm (g x y) (L x y)
    have h2 := mul_le_mul (hg_bd x y) (hL_bd x y) (norm_nonneg _) hMg0
    exact h1.trans h2
  have hcol_int : ∫ y : Phase, (pairColMean μ h y) ^ 2 ∂μ ≤ 4 * A * Rg :=
    pairColMean_dot_sq_le g L hgm hLm hMg0 hML0 hA0 hRg0 hg_bd hL_bd hg_int hg_le hL_col
  have hcol_zero : ∫ y : Phase, pairColMean μ h y ∂μ = 0 :=
    pairColMean_mean_zero h hhm hhb
  have hcol_meas : Measurable (pairColMean μ h) :=
    ((hhm.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable).sub
      measurable_const
  have hC0 : 0 ≤ Mg * ML := mul_nonneg hMg0 hML0
  have hcol_bd : ∀ y : Phase, |pairColMean μ h y| ≤ Mg * ML * 2 := by
    intro y
    simpa [mul_comm] using pairColMean_abs_le hhm hC0 hhb y
  calc ∫ W : Fin N → Phase,
        ((N : ℝ)⁻¹ * ∑ i : Fin N, pairColMean μ h (W i)) ^ 2
        ∂(Measure.pi fun _ : Fin N => μ)
      ≤ (N : ℝ)⁻¹ * ∫ y : Phase, (pairColMean μ h y) ^ 2 ∂μ :=
        empiricalMean_sq_le hN μ (pairColMean μ h) hcol_meas hcol_bd hcol_zero
    _ ≤ (N : ℝ)⁻¹ * (4 * A * Rg) :=
        mul_le_mul_of_nonneg_left hcol_int (inv_nonneg.mpr (by positivity))

end RieszChaos.ProofsB.E4Inc
