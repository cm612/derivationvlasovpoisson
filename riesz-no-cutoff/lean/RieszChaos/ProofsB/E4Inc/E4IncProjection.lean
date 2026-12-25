module

public import RieszChaos.ProofsB.E4Inc.E4IncPhysicalTriple
public import RieszChaos.ProofsB.E4Inc.E4IncPhysicalTriple
public import RieszChaos.ProofsB.E3.SoftGradA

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

/-- **One-particle row projection bound.**  For `h(x,y) = ⟨g(x,y), L(x,y)⟩`,
the row-mean projection `pairRowMean μ h` has squared `L²(μ)` norm at most
`4 A Rg`, where `A` bounds the row `L²` norms of `L` and `Rg` bounds the
squared `L²` norm of `g`. -/
theorem pairRowMean_dot_sq_le {μ : Measure Phase} [IsProbabilityMeasure μ]
    (g L : Phase → Phase → Pos)
    (hgm : Measurable (Function.uncurry g)) (hLm : Measurable (Function.uncurry L))
    {Mg ML A Rg : ℝ} (hMg0 : 0 ≤ Mg) (hML0 : 0 ≤ ML) (hA0 : 0 ≤ A) (hRg0 : 0 ≤ Rg)
    (hg_bd : ∀ x y : Phase, ‖g x y‖ ≤ Mg)
    (hL_bd : ∀ x y : Phase, ‖L x y‖ ≤ ML)
    (hg_int : Integrable (fun p : Phase × Phase => ‖g p.1 p.2‖ ^ 2) (μ.prod μ))
    (hg_le : ∫ p : Phase × Phase, ‖g p.1 p.2‖ ^ 2 ∂(μ.prod μ) ≤ Rg)
    (hL_row : ∀ x : Phase, ∫ y : Phase, ‖L x y‖ ^ 2 ∂μ ≤ A) :
    ∫ x : Phase,
        (pairRowMean μ (fun x y : Phase => inner ℝ (g x y) (L x y)) x) ^ 2 ∂μ ≤
      4 * A * Rg := by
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
  have hh_int : Integrable (Function.uncurry h) (μ.prod μ) :=
    integrable_bdd_prob hhm (fun p => hhb p.1 p.2)
  let R0 : Phase → ℝ := fun x => ∫ y : Phase, h x y ∂μ
  have hR0m : Measurable R0 :=
    hhm.stronglyMeasurable.integral_prod_right'.measurable
  have hslice_int : ∀ x : Phase, Integrable (fun y : Phase => h x y) μ := by
    intro x
    exact integrable_bdd_prob (hhm.comp (measurable_const.prodMk measurable_id))
      (fun y => hhb x y)
  have hR0b : ∀ x : Phase, |R0 x| ≤ Mg * ML := by
    intro x
    calc |R0 x| = |∫ y : Phase, h x y ∂μ| := rfl
      _ ≤ ∫ y : Phase, |h x y| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _y : Phase, (Mg * ML) ∂μ :=
          integral_mono (hslice_int x).abs (integrable_const _) (fun y => hhb x y)
      _ = Mg * ML := by rw [integral_const, probReal_univ]; simp
  let M : ℝ := pairOverallMean μ h
  have hM_eq : ∫ x : Phase, R0 x ∂μ = M := by
    dsimp [R0, M, pairOverallMean]
    exact (integral_prod (fun p : Phase × Phase => h p.1 p.2) hh_int).symm
  have hM_sq_le : M ^ 2 ≤ ∫ x : Phase, (R0 x) ^ 2 ∂μ := by
    have h := sq_integral_le_integral_sq (ν := μ) hR0m hR0b
    rwa [hM_eq] at h
  have hrow_pt : ∀ x : Phase,
      (R0 x) ^ 2 ≤ A * (∫ y : Phase, ‖g x y‖ ^ 2 ∂μ) := by
    intro x
    let f : Phase → ℝ := fun y => ‖g x y‖
    let k : Phase → ℝ := fun y => ‖L x y‖
    have hfm : AEMeasurable f μ :=
      ((hgm.comp (measurable_const.prodMk measurable_id)).norm).aemeasurable
    have hkm : AEMeasurable k μ :=
      ((hLm.comp (measurable_const.prodMk measurable_id)).norm).aemeasurable
    have hfI : Integrable (fun y : Phase => f y ^ 2) μ := by
      refine integrable_bdd_prob
        (((hgm.comp (measurable_const.prodMk measurable_id)).norm).pow_const 2)
        (C := Mg ^ 2) (fun y => ?_)
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hg_bd x y) 2
    have hkI : Integrable (fun y : Phase => k y ^ 2) μ := by
      refine integrable_bdd_prob
        (((hLm.comp (measurable_const.prodMk measurable_id)).norm).pow_const 2)
        (C := ML ^ 2) (fun y => ?_)
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hL_bd x y) 2
    have hfk_meas : Measurable (fun y : Phase => f y * k y) :=
      ((hgm.comp (measurable_const.prodMk measurable_id)).norm).mul
        ((hLm.comp (measurable_const.prodMk measurable_id)).norm)
    have hfk_abs : ∀ y : Phase, |f y * k y| ≤ Mg * ML := by
      intro y
      rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul (hg_bd x y) (hL_bd x y) (norm_nonneg _) hMg0
    have hfkI : Integrable (fun y : Phase => f y * k y) μ :=
      integrable_bdd_prob hfk_meas hfk_abs
    have hR0_le_fk : |R0 x| ≤ ∫ y : Phase, f y * k y ∂μ := by
      calc |R0 x| = |∫ y : Phase, h x y ∂μ| := rfl
        _ ≤ ∫ y : Phase, |h x y| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ y : Phase, f y * k y ∂μ :=
            integral_mono (hslice_int x).abs hfkI
              (fun y => abs_real_inner_le_norm (g x y) (L x y))
    have hCS := RieszChaos.ProofsB.SoftGrad.real_abs_integral_mul_le
      (μ := μ) hfm hkm hfI hkI
    have hfk_nonneg : 0 ≤ ∫ y : Phase, f y * k y ∂μ :=
      integral_nonneg fun y => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hfk_le : ∫ y : Phase, f y * k y ∂μ ≤
        Real.sqrt (∫ y : Phase, f y ^ 2 ∂μ) * Real.sqrt (∫ y : Phase, k y ^ 2 ∂μ) := by
      rw [← abs_of_nonneg hfk_nonneg]
      exact hCS
    have hk_le : ∫ y : Phase, k y ^ 2 ∂μ ≤ A := hL_row x
    have hsqrt_le : Real.sqrt (∫ y : Phase, f y ^ 2 ∂μ) *
        Real.sqrt (∫ y : Phase, k y ^ 2 ∂μ) ≤
        Real.sqrt (∫ y : Phase, f y ^ 2 ∂μ) * Real.sqrt A :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hk_le) (Real.sqrt_nonneg _)
    have hR0_abs : |R0 x| ≤ Real.sqrt (∫ y : Phase, f y ^ 2 ∂μ) * Real.sqrt A :=
      (hR0_le_fk.trans hfk_le).trans hsqrt_le
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hR0_abs 2
    have hfn : 0 ≤ ∫ y : Phase, f y ^ 2 ∂μ :=
      integral_nonneg fun y => sq_nonneg _
    have hpow : (Real.sqrt (∫ y : Phase, f y ^ 2 ∂μ) * Real.sqrt A) ^ 2 =
        (∫ y : Phase, f y ^ 2 ∂μ) * A := by
      rw [mul_pow, Real.sq_sqrt hfn, Real.sq_sqrt hA0]
    calc (R0 x) ^ 2 = |R0 x| ^ 2 := (sq_abs (R0 x)).symm
      _ ≤ (Real.sqrt (∫ y : Phase, f y ^ 2 ∂μ) * Real.sqrt A) ^ 2 := hsq
      _ = (∫ y : Phase, f y ^ 2 ∂μ) * A := hpow
      _ = A * (∫ y : Phase, ‖g x y‖ ^ 2 ∂μ) := by ring
  have hR0_sq_int : Integrable (fun x : Phase => (R0 x) ^ 2) μ := by
    refine integrable_bdd_prob (hR0m.pow_const 2) (C := (Mg * ML) ^ 2) fun x => ?_
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hR0b x) 2
  have hg_outer_int : Integrable (fun x : Phase => ∫ y : Phase, ‖g x y‖ ^ 2 ∂μ) μ :=
    hg_int.integral_prod_left
  have hR0_sq_le : ∫ x : Phase, (R0 x) ^ 2 ∂μ ≤ A * Rg := by
    have hmono := integral_mono hR0_sq_int (hg_outer_int.const_mul A) hrow_pt
    rw [integral_const_mul] at hmono
    have hiter : ∫ x : Phase, (∫ y : Phase, ‖g x y‖ ^ 2 ∂μ) ∂μ =
        ∫ p : Phase × Phase, ‖g p.1 p.2‖ ^ 2 ∂(μ.prod μ) :=
      (integral_prod (fun p : Phase × Phase => ‖g p.1 p.2‖ ^ 2) hg_int).symm
    rw [hiter] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left hg_le hA0)
  have hpt : ∀ x : Phase,
      (pairRowMean μ h x) ^ 2 ≤ 2 * (R0 x) ^ 2 + 2 * M ^ 2 := by
    intro x
    have hdef : pairRowMean μ h x = R0 x - M := rfl
    rw [hdef]
    nlinarith [sq_nonneg (R0 x + M), sq_nonneg (R0 x - M),
      sq_nonneg (R0 x), sq_nonneg M]
  have hLHS_int : Integrable (fun x : Phase => (pairRowMean μ h x) ^ 2) μ := by
    have hRmeas : Measurable (pairRowMean μ h) := hR0m.sub measurable_const
    refine integrable_bdd_prob (hRmeas.pow_const 2) (C := (2 * (Mg * ML)) ^ 2) fun x => ?_
    have hb : |pairRowMean μ h x| ≤ 2 * (Mg * ML) := by
      have hdef : pairRowMean μ h x = R0 x - M := rfl
      have hMbound : |M| ≤ Mg * ML := by
        dsimp [M, pairOverallMean]
        calc |∫ p : Phase × Phase, h p.1 p.2 ∂(μ.prod μ)|
            ≤ ∫ p : Phase × Phase, |h p.1 p.2| ∂(μ.prod μ) := abs_integral_le_integral_abs
          _ ≤ ∫ _p : Phase × Phase, (Mg * ML) ∂(μ.prod μ) :=
              integral_mono hh_int.abs (integrable_const _) (fun p => hhb p.1 p.2)
          _ = Mg * ML := by rw [integral_const, probReal_univ]; simp
      rw [hdef]
      calc |R0 x - M| ≤ |R0 x| + |M| := abs_sub _ _
        _ ≤ Mg * ML + Mg * ML := add_le_add (hR0b x) hMbound
        _ = 2 * (Mg * ML) := by ring
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  have hRHS_int : Integrable (fun x : Phase => 2 * (R0 x) ^ 2 + 2 * M ^ 2) μ :=
    (hR0_sq_int.const_mul 2).add (integrable_const _)
  have hmono := integral_mono hLHS_int hRHS_int hpt
  have hRHS_val : ∫ x : Phase, (2 * (R0 x) ^ 2 + 2 * M ^ 2) ∂μ =
      2 * (∫ x : Phase, (R0 x) ^ 2 ∂μ) + 2 * M ^ 2 := by
    rw [integral_add (hR0_sq_int.const_mul 2) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul]
    ring
  calc ∫ x : Phase, (pairRowMean μ h x) ^ 2 ∂μ
      ≤ ∫ x : Phase, (2 * (R0 x) ^ 2 + 2 * M ^ 2) ∂μ := hmono
    _ = 2 * (∫ x : Phase, (R0 x) ^ 2 ∂μ) + 2 * M ^ 2 := hRHS_val
    _ ≤ 2 * (A * Rg) + 2 * (∫ x : Phase, (R0 x) ^ 2 ∂μ) := by
        nlinarith [hM_sq_le]
    _ ≤ 2 * (A * Rg) + 2 * (A * Rg) := by
        have := hR0_sq_le
        nlinarith
    _ = 4 * A * Rg := by ring

/-- **One-particle column projection bound.**  For `h(x,y) = ⟨g(x,y), L(x,y)⟩`,
the column-mean projection `pairColMean μ h` has squared `L²(μ)` norm at
most `4 A Rg`, where `A` bounds the column `L²` norms of `L`. -/
theorem pairColMean_dot_sq_le {μ : Measure Phase} [IsProbabilityMeasure μ]
    (g L : Phase → Phase → Pos)
    (hgm : Measurable (Function.uncurry g)) (hLm : Measurable (Function.uncurry L))
    {Mg ML A Rg : ℝ} (hMg0 : 0 ≤ Mg) (hML0 : 0 ≤ ML) (hA0 : 0 ≤ A) (hRg0 : 0 ≤ Rg)
    (hg_bd : ∀ x y : Phase, ‖g x y‖ ≤ Mg)
    (hL_bd : ∀ x y : Phase, ‖L x y‖ ≤ ML)
    (hg_int : Integrable (fun p : Phase × Phase => ‖g p.1 p.2‖ ^ 2) (μ.prod μ))
    (hg_le : ∫ p : Phase × Phase, ‖g p.1 p.2‖ ^ 2 ∂(μ.prod μ) ≤ Rg)
    (hL_col : ∀ y : Phase, ∫ x : Phase, ‖L x y‖ ^ 2 ∂μ ≤ A) :
    ∫ y : Phase,
        (pairColMean μ (fun x y : Phase => inner ℝ (g x y) (L x y)) y) ^ 2 ∂μ ≤
      4 * A * Rg := by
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
  have hh_int : Integrable (Function.uncurry h) (μ.prod μ) :=
    integrable_bdd_prob hhm (fun p => hhb p.1 p.2)
  let C0 : Phase → ℝ := fun y => ∫ x : Phase, h x y ∂μ
  have hC0m : Measurable C0 :=
    ((hhm.comp measurable_swap).stronglyMeasurable.integral_prod_right').measurable
  have hslice_int : ∀ y : Phase, Integrable (fun x : Phase => h x y) μ := by
    intro y
    exact integrable_bdd_prob (hhm.comp (measurable_id.prodMk measurable_const))
      (fun x => hhb x y)
  have hC0b : ∀ y : Phase, |C0 y| ≤ Mg * ML := by
    intro y
    calc |C0 y| = |∫ x : Phase, h x y ∂μ| := rfl
      _ ≤ ∫ x : Phase, |h x y| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _x : Phase, (Mg * ML) ∂μ :=
          integral_mono (hslice_int y).abs (integrable_const _) (fun x => hhb x y)
      _ = Mg * ML := by rw [integral_const, probReal_univ]; simp
  let M : ℝ := pairOverallMean μ h
  have hM_eq : ∫ y : Phase, C0 y ∂μ = M := by
    dsimp [C0, M, pairOverallMean]
    exact (integral_prod_symm (fun p : Phase × Phase => h p.1 p.2) hh_int).symm
  have hM_sq_le : M ^ 2 ≤ ∫ y : Phase, (C0 y) ^ 2 ∂μ := by
    have h := sq_integral_le_integral_sq (ν := μ) hC0m hC0b
    rwa [hM_eq] at h
  have hcol_pt : ∀ y : Phase,
      (C0 y) ^ 2 ≤ A * (∫ x : Phase, ‖g x y‖ ^ 2 ∂μ) := by
    intro y
    let f : Phase → ℝ := fun x => ‖g x y‖
    let k : Phase → ℝ := fun x => ‖L x y‖
    have hfm : AEMeasurable f μ :=
      ((hgm.comp (measurable_id.prodMk measurable_const)).norm).aemeasurable
    have hkm : AEMeasurable k μ :=
      ((hLm.comp (measurable_id.prodMk measurable_const)).norm).aemeasurable
    have hfI : Integrable (fun x : Phase => f x ^ 2) μ := by
      refine integrable_bdd_prob
        (((hgm.comp (measurable_id.prodMk measurable_const)).norm).pow_const 2)
        (C := Mg ^ 2) (fun x => ?_)
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hg_bd x y) 2
    have hkI : Integrable (fun x : Phase => k x ^ 2) μ := by
      refine integrable_bdd_prob
        (((hLm.comp (measurable_id.prodMk measurable_const)).norm).pow_const 2)
        (C := ML ^ 2) (fun x => ?_)
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hL_bd x y) 2
    have hfk_meas : Measurable (fun x : Phase => f x * k x) :=
      ((hgm.comp (measurable_id.prodMk measurable_const)).norm).mul
        ((hLm.comp (measurable_id.prodMk measurable_const)).norm)
    have hfk_abs : ∀ x : Phase, |f x * k x| ≤ Mg * ML := by
      intro x
      rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul (hg_bd x y) (hL_bd x y) (norm_nonneg _) hMg0
    have hfkI : Integrable (fun x : Phase => f x * k x) μ :=
      integrable_bdd_prob hfk_meas hfk_abs
    have hC0_le_fk : |C0 y| ≤ ∫ x : Phase, f x * k x ∂μ := by
      calc |C0 y| = |∫ x : Phase, h x y ∂μ| := rfl
        _ ≤ ∫ x : Phase, |h x y| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ x : Phase, f x * k x ∂μ :=
            integral_mono (hslice_int y).abs hfkI
              (fun x => abs_real_inner_le_norm (g x y) (L x y))
    have hCS := RieszChaos.ProofsB.SoftGrad.real_abs_integral_mul_le
      (μ := μ) hfm hkm hfI hkI
    have hfk_nonneg : 0 ≤ ∫ x : Phase, f x * k x ∂μ :=
      integral_nonneg fun x => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hfk_le : ∫ x : Phase, f x * k x ∂μ ≤
        Real.sqrt (∫ x : Phase, f x ^ 2 ∂μ) * Real.sqrt (∫ x : Phase, k x ^ 2 ∂μ) := by
      rw [← abs_of_nonneg hfk_nonneg]
      exact hCS
    have hk_le : ∫ x : Phase, k x ^ 2 ∂μ ≤ A := hL_col y
    have hsqrt_le : Real.sqrt (∫ x : Phase, f x ^ 2 ∂μ) *
        Real.sqrt (∫ x : Phase, k x ^ 2 ∂μ) ≤
        Real.sqrt (∫ x : Phase, f x ^ 2 ∂μ) * Real.sqrt A :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hk_le) (Real.sqrt_nonneg _)
    have hC0_abs : |C0 y| ≤ Real.sqrt (∫ x : Phase, f x ^ 2 ∂μ) * Real.sqrt A :=
      (hC0_le_fk.trans hfk_le).trans hsqrt_le
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hC0_abs 2
    have hfn : 0 ≤ ∫ x : Phase, f x ^ 2 ∂μ :=
      integral_nonneg fun x => sq_nonneg _
    have hpow : (Real.sqrt (∫ x : Phase, f x ^ 2 ∂μ) * Real.sqrt A) ^ 2 =
        (∫ x : Phase, f x ^ 2 ∂μ) * A := by
      rw [mul_pow, Real.sq_sqrt hfn, Real.sq_sqrt hA0]
    calc (C0 y) ^ 2 = |C0 y| ^ 2 := (sq_abs (C0 y)).symm
      _ ≤ (Real.sqrt (∫ x : Phase, f x ^ 2 ∂μ) * Real.sqrt A) ^ 2 := hsq
      _ = (∫ x : Phase, f x ^ 2 ∂μ) * A := hpow
      _ = A * (∫ x : Phase, ‖g x y‖ ^ 2 ∂μ) := by ring
  have hC0_sq_int : Integrable (fun y : Phase => (C0 y) ^ 2) μ := by
    refine integrable_bdd_prob (hC0m.pow_const 2) (C := (Mg * ML) ^ 2) fun y => ?_
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC0b y) 2
  have hg_outer_int : Integrable (fun y : Phase => ∫ x : Phase, ‖g x y‖ ^ 2 ∂μ) μ :=
    hg_int.integral_prod_right
  have hC0_sq_le : ∫ y : Phase, (C0 y) ^ 2 ∂μ ≤ A * Rg := by
    have hmono := integral_mono hC0_sq_int (hg_outer_int.const_mul A) hcol_pt
    rw [integral_const_mul] at hmono
    have hiter : ∫ y : Phase, (∫ x : Phase, ‖g x y‖ ^ 2 ∂μ) ∂μ =
        ∫ p : Phase × Phase, ‖g p.1 p.2‖ ^ 2 ∂(μ.prod μ) :=
      (integral_prod_symm (fun p : Phase × Phase => ‖g p.1 p.2‖ ^ 2) hg_int).symm
    rw [hiter] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left hg_le hA0)
  have hpt : ∀ y : Phase,
      (pairColMean μ h y) ^ 2 ≤ 2 * (C0 y) ^ 2 + 2 * M ^ 2 := by
    intro y
    have hdef : pairColMean μ h y = C0 y - M := rfl
    rw [hdef]
    nlinarith [sq_nonneg (C0 y + M), sq_nonneg (C0 y - M),
      sq_nonneg (C0 y), sq_nonneg M]
  have hLHS_int : Integrable (fun y : Phase => (pairColMean μ h y) ^ 2) μ := by
    have hCmeas : Measurable (pairColMean μ h) := hC0m.sub measurable_const
    refine integrable_bdd_prob (hCmeas.pow_const 2) (C := (2 * (Mg * ML)) ^ 2) fun y => ?_
    have hb : |pairColMean μ h y| ≤ 2 * (Mg * ML) := by
      have hdef : pairColMean μ h y = C0 y - M := rfl
      have hMbound : |M| ≤ Mg * ML := by
        dsimp [M, pairOverallMean]
        calc |∫ p : Phase × Phase, h p.1 p.2 ∂(μ.prod μ)|
            ≤ ∫ p : Phase × Phase, |h p.1 p.2| ∂(μ.prod μ) := abs_integral_le_integral_abs
          _ ≤ ∫ _p : Phase × Phase, (Mg * ML) ∂(μ.prod μ) :=
              integral_mono hh_int.abs (integrable_const _) (fun p => hhb p.1 p.2)
          _ = Mg * ML := by rw [integral_const, probReal_univ]; simp
      rw [hdef]
      calc |C0 y - M| ≤ |C0 y| + |M| := abs_sub _ _
        _ ≤ Mg * ML + Mg * ML := add_le_add (hC0b y) hMbound
        _ = 2 * (Mg * ML) := by ring
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  have hRHS_int : Integrable (fun y : Phase => 2 * (C0 y) ^ 2 + 2 * M ^ 2) μ :=
    (hC0_sq_int.const_mul 2).add (integrable_const _)
  have hmono := integral_mono hLHS_int hRHS_int hpt
  have hRHS_val : ∫ y : Phase, (2 * (C0 y) ^ 2 + 2 * M ^ 2) ∂μ =
      2 * (∫ y : Phase, (C0 y) ^ 2 ∂μ) + 2 * M ^ 2 := by
    rw [integral_add (hC0_sq_int.const_mul 2) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul]
    ring
  calc ∫ y : Phase, (pairColMean μ h y) ^ 2 ∂μ
      ≤ ∫ y : Phase, (2 * (C0 y) ^ 2 + 2 * M ^ 2) ∂μ := hmono
    _ = 2 * (∫ y : Phase, (C0 y) ^ 2 ∂μ) + 2 * M ^ 2 := hRHS_val
    _ ≤ 2 * (A * Rg) + 2 * (∫ y : Phase, (C0 y) ^ 2 ∂μ) := by
        nlinarith [hM_sq_le]
    _ ≤ 2 * (A * Rg) + 2 * (A * Rg) := by
        have := hC0_sq_le
        nlinarith
    _ = 4 * A * Rg := by ring

end RieszChaos.ProofsB.E4Inc
