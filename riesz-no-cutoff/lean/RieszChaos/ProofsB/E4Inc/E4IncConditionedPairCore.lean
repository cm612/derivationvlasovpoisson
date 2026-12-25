module

public import RieszChaos.ProofsB.E4Inc.E4IncPair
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

open RieszChaos RieszChaos.ProofsB

variable {X : Type*} [MeasurableSpace X]

/-- A bounded measurable real function is integrable for a probability measure. -/

lemma integrable_bdd_prob {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {g : Ω → ℝ}
    (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) : Integrable g ν := by
  refine Integrable.of_bound hg.aestronglyMeasurable |C| ?_
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact le_trans (hC x) (le_abs_self C)

/-- For a probability measure, the square of the integral is at most the
integral of the square. -/
lemma sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {g : Ω → ℝ}
    (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    (∫ x, g x ∂ν) ^ 2 ≤ ∫ x, (g x) ^ 2 ∂ν := by
  let c : ℝ := ∫ x, g x ∂ν
  have hgI : Integrable g ν := integrable_bdd_prob hg hC
  have hg2I : Integrable (fun x => (g x) ^ 2) ν := by
    refine integrable_bdd_prob (hg.pow_const 2) (C := C ^ 2) (fun x => ?_)
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC x) 2
  have hnonneg : 0 ≤ ∫ x, (g x - c) ^ 2 ∂ν :=
    integral_nonneg fun x => sq_nonneg _
  have hexp : ∫ x, (g x - c) ^ 2 ∂ν = (∫ x, (g x) ^ 2 ∂ν) - c ^ 2 := by
    have h1 : (fun x => (g x - c) ^ 2) =
        fun x => (g x) ^ 2 - (2 * c) * g x + c ^ 2 := by
      funext x; ring
    rw [h1]
    have h2 : Integrable (fun x => (g x) ^ 2 - (2 * c) * g x) ν :=
      hg2I.sub (hgI.const_mul (2 * c))
    rw [integral_add h2 (integrable_const (c ^ 2)),
      integral_sub hg2I (hgI.const_mul (2 * c)),
      integral_const_mul, integral_const, probReal_univ]
    simp only [c, smul_eq_mul]
    ring
  linarith

/-- Row-mean squared `L²` norm is at most that of the two-variable kernel. -/
lemma rowMean_sq_le {μ : Measure X} [IsProbabilityMeasure μ]
    (h : X → X → ℝ) (hhm : Measurable (Function.uncurry h))
    {C : ℝ} (hhb : ∀ x y, |h x y| ≤ C) :
    (∫ x : X, (∫ y : X, h x y ∂μ) ^ 2 ∂μ) ≤
      ∫ p : X × X, (h p.1 p.2) ^ 2 ∂(μ.prod μ) := by
  haveI : IsProbabilityMeasure (μ.prod μ) := inferInstance
  have hslice_meas : ∀ x : X, Measurable (fun y : X => h x y) := fun x =>
    hhm.comp (measurable_const.prodMk measurable_id)
  have hpt : ∀ x : X, (∫ y : X, h x y ∂μ) ^ 2 ≤ ∫ y : X, (h x y) ^ 2 ∂μ :=
    fun x => sq_integral_le_integral_sq (hslice_meas x) (fun y => hhb x y)
  have hrow_meas : Measurable (fun x : X => ∫ y : X, h x y ∂μ) :=
    hhm.stronglyMeasurable.integral_prod_right'.measurable
  have hleft_meas : Measurable (fun x : X => (∫ y : X, h x y ∂μ) ^ 2) :=
    hrow_meas.pow_const 2
  have hlin_bd : ∀ x : X, |∫ y : X, h x y ∂μ| ≤ |C| := by
    intro x
    have hI : Integrable (fun y => h x y) μ :=
      integrable_bdd_prob (hslice_meas x) (fun y => hhb x y)
    calc |∫ y : X, h x y ∂μ| ≤ ∫ y : X, |h x y| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _y : X, |C| ∂μ := integral_mono hI.abs (integrable_const _)
          (fun y => le_trans (hhb x y) (le_abs_self C))
      _ = |C| := by rw [integral_const, probReal_univ]; simp
  have hleft_bd : ∀ x : X, |(∫ y : X, h x y ∂μ) ^ 2| ≤ C ^ 2 := by
    intro x
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hlin_bd x) 2
  have hleft_int : Integrable (fun x : X => (∫ y : X, h x y ∂μ) ^ 2) μ :=
    integrable_bdd_prob hleft_meas hleft_bd
  have hright_meas : Measurable (fun p : X × X => (h p.1 p.2) ^ 2) := hhm.pow_const 2
  have hright_bd : ∀ p : X × X, |(h p.1 p.2) ^ 2| ≤ C ^ 2 := by
    intro p
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hhb p.1 p.2) 2
  have hright_int : Integrable (fun p : X × X => (h p.1 p.2) ^ 2) (μ.prod μ) :=
    integrable_bdd_prob hright_meas hright_bd
  have hEq : ∫ p : X × X, (h p.1 p.2) ^ 2 ∂(μ.prod μ) =
      ∫ x : X, ∫ y : X, (h x y) ^ 2 ∂μ ∂μ := by
    simpa using (integral_prod (fun p : X × X => (h p.1 p.2) ^ 2) hright_int)
  rw [hEq]
  exact integral_mono hleft_int hright_int.integral_prod_left (fun x => hpt x)

/-- Column-mean squared `L²` norm is at most that of the two-variable kernel. -/
lemma colMean_sq_le {μ : Measure X} [IsProbabilityMeasure μ]
    (h : X → X → ℝ) (hhm : Measurable (Function.uncurry h))
    {C : ℝ} (hhb : ∀ x y, |h x y| ≤ C) :
    (∫ y : X, (∫ x : X, h x y ∂μ) ^ 2 ∂μ) ≤
      ∫ p : X × X, (h p.1 p.2) ^ 2 ∂(μ.prod μ) := by
  have hswap : Measurable (Function.uncurry (fun a b : X => h b a)) := by
    have hfun : Function.uncurry (fun a b : X => h b a) =
        (Function.uncurry h) ∘ Prod.swap := by
      funext p; rfl
    rw [hfun]
    exact hhm.comp measurable_swap
  have hrow := rowMean_sq_le (μ := μ) (h := fun a b => h b a) hswap
    (fun a b => hhb b a)
  have hmp : MeasurePreserving (Prod.swap : X × X → X × X) (μ.prod μ) (μ.prod μ) :=
    MeasureTheory.Measure.measurePreserving_swap
  have h2 : (∫ p : X × X, (h p.2 p.1) ^ 2 ∂(μ.prod μ)) =
      ∫ p : X × X, (h p.1 p.2) ^ 2 ∂(μ.prod μ) := by
    have hcomp := hmp.integral_comp' (f := MeasurableEquiv.prodComm)
      (g := fun p : X × X => (h p.1 p.2) ^ 2)
    have hfun : (fun p : X × X => (h p.2 p.1) ^ 2) =
        (fun p : X × X => (h p.1 p.2) ^ 2) ∘ Prod.swap := rfl
    have hcomp' : ∫ x : X × X, (h x.2 x.1) ^ 2 ∂(μ.prod μ) =
        ∫ y : X × X, (h y.1 y.2) ^ 2 ∂(μ.prod μ) := by
      simpa [MeasurableEquiv.prodComm, Prod.swap] using hcomp
    exact hcomp'
  rw [h2] at hrow
  exact hrow

private lemma sq_four_le (a b c d : ℝ) :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]

/-- The centred pair kernel has squared `L²` norm at most `40` times that of
the raw kernel. -/
lemma pairCenteredKernel_sq_le {μ : Measure X} [IsProbabilityMeasure μ]
    (h : X → X → ℝ) (hhm : Measurable (Function.uncurry h))
    {C : ℝ} (hhb : ∀ x y, |h x y| ≤ C) :
    ∫ p : X × X, (pairCenteredKernel μ h p.1 p.2) ^ 2 ∂(μ.prod μ) ≤
      40 * ∫ p : X × X, (h p.1 p.2) ^ 2 ∂(μ.prod μ) := by
  haveI : IsProbabilityMeasure (μ.prod μ) := inferInstance
  let R : X → ℝ := pairRowMean μ h
  let S : X → ℝ := pairColMean μ h
  let M : ℝ := pairOverallMean μ h
  let m : X → X → ℝ := pairCenteredKernel μ h
  have hm_def : ∀ x y, m x y = h x y - R x - S y - M := by
    intro x y; rfl
  have hrow_meas : Measurable (fun x : X => ∫ y : X, h x y ∂μ) :=
    hhm.stronglyMeasurable.integral_prod_right'.measurable
  have hcol_meas : Measurable (fun y : X => ∫ x : X, h x y ∂μ) :=
    ((hhm.comp measurable_swap).stronglyMeasurable.integral_prod_right').measurable
  have hR_meas : Measurable R := hrow_meas.sub measurable_const
  have hS_meas : Measurable S := hcol_meas.sub measurable_const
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
  have hlin_bd : ∀ x : X, |∫ y : X, h x y ∂μ| ≤ |C| := by
    intro x
    have hI : Integrable (fun y : X => h x y) μ :=
      integrable_bdd_prob (hhm.comp (measurable_const.prodMk measurable_id))
        (fun y => hhb x y)
    calc |∫ y : X, h x y ∂μ| ≤ ∫ y : X, |h x y| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _y : X, |C| ∂μ := integral_mono hI.abs (integrable_const _)
          (fun y => le_trans (hhb x y) (le_abs_self C))
      _ = |C| := by rw [integral_const, probReal_univ]; simp
  have hlin_bd' : ∀ y : X, |∫ x : X, h x y ∂μ| ≤ |C| := by
    intro y
    have hI : Integrable (fun x : X => h x y) μ :=
      integrable_bdd_prob (hhm.comp (measurable_id.prodMk measurable_const))
        (fun x => hhb x y)
    calc |∫ x : X, h x y ∂μ| ≤ ∫ x : X, |h x y| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _x : X, |C| ∂μ := integral_mono hI.abs (integrable_const _)
          (fun x => le_trans (hhb x y) (le_abs_self C))
      _ = |C| := by rw [integral_const, probReal_univ]; simp
  have hR_bd : ∀ x : X, |R x| ≤ 2 * |C| := by
    intro x
    dsimp [R, pairRowMean]
    calc |(∫ y : X, h x y ∂μ) - M| ≤ |∫ y : X, h x y ∂μ| + |M| := abs_sub _ _
      _ ≤ |C| + |C| := add_le_add (hlin_bd x) hM_bd
      _ = 2 * |C| := by ring
  have hS_bd : ∀ y : X, |S y| ≤ 2 * |C| := by
    intro y
    dsimp [S, pairColMean]
    calc |(∫ x : X, h x y ∂μ) - M| ≤ |∫ x : X, h x y ∂μ| + |M| := abs_sub _ _
      _ ≤ |C| + |C| := add_le_add (hlin_bd' y) hM_bd
      _ = 2 * |C| := by ring
  have hR2_μ_int : Integrable (fun x : X => (R x) ^ 2) μ :=
    integrable_bdd_prob (hR_meas.pow_const 2) (fun x => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hR_bd x) 2)
  have hS2_μ_int : Integrable (fun y : X => (S y) ^ 2) μ :=
    integrable_bdd_prob (hS_meas.pow_const 2) (fun y => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hS_bd y) 2)
  have hm_meas : Measurable (Function.uncurry m) := by
    have hRc : Measurable (fun p : X × X => R p.1) := hR_meas.comp measurable_fst
    have hSc : Measurable (fun p : X × X => S p.2) := hS_meas.comp measurable_snd
    have hfun : Function.uncurry m = fun p : X × X => h p.1 p.2 - R p.1 - S p.2 - M := by
      funext p; exact hm_def p.1 p.2
    rw [hfun]
    exact (hhm.sub hRc).sub hSc |>.sub measurable_const
  have hm_bd : ∀ x y, |m x y| ≤ 8 * |C| := by
    intro x y
    rw [hm_def]
    have h1 := abs_sub (h x y) (R x)
    have h2 := abs_sub (h x y - R x) (S y)
    have h3 := abs_sub (h x y - R x - S y) M
    have hh : |h x y| ≤ |C| := le_trans (hhb x y) (le_abs_self C)
    have hRx : |R x| ≤ 2 * |C| := hR_bd x
    have hSy : |S y| ≤ 2 * |C| := hS_bd y
    have hMb : |M| ≤ |C| := hM_bd
    nlinarith [abs_nonneg (h x y), abs_nonneg (R x), abs_nonneg (S y), abs_nonneg M,
      abs_nonneg (h x y - R x), abs_nonneg (h x y - R x - S y)]
  have hH2_nonneg : 0 ≤ ∫ p : X × X, (h p.1 p.2) ^ 2 ∂(μ.prod μ) :=
    integral_nonneg fun p => sq_nonneg _
  have hM_sq_top : M ^ 2 ≤ ∫ p : X × X, (h p.1 p.2) ^ 2 ∂(μ.prod μ) := by
    have h := sq_integral_le_integral_sq (ν := μ.prod μ) hhm (fun p => hhb p.1 p.2)
    dsimp [M, pairOverallMean]; exact h
  have h_h2_int : Integrable (fun p : X × X => (h p.1 p.2) ^ 2) (μ.prod μ) :=
    integrable_bdd_prob (hhm.pow_const 2) (fun p => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hhb p.1 p.2) 2)
  have hrow_sq : ∫ x : X, (R x) ^ 2 ∂μ ≤ 4 * ∫ p : X × X, (h p.1 p.2) ^ 2 ∂(μ.prod μ) := by
    have hrow_mean_le := rowMean_sq_le (μ := μ) h hhm hhb
    have hM_sq : M ^ 2 ≤ ∫ p : X × X, (h p.1 p.2) ^ 2 ∂(μ.prod μ) := by
      have h := sq_integral_le_integral_sq (ν := μ.prod μ) hhm (fun p => hhb p.1 p.2)
      dsimp [M, pairOverallMean]; exact h
    have hrow2_μ_int : Integrable (fun x : X => (∫ y : X, h x y ∂μ) ^ 2) μ :=
      integrable_bdd_prob (hrow_meas.pow_const 2) (fun x => by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hlin_bd x) 2)
    have hpt : ∀ x, (R x) ^ 2 ≤ 2 * (∫ y : X, h x y ∂μ) ^ 2 + 2 * M ^ 2 := by
      intro x
      have hx : R x = (∫ y : X, h x y ∂μ) - M := rfl
      rw [hx]
      nlinarith [sq_nonneg ((∫ y : X, h x y ∂μ) - M),
        sq_nonneg ((∫ y : X, h x y ∂μ) + M)]
    have hmono := integral_mono hR2_μ_int
      ((hrow2_μ_int.const_mul 2).add (integrable_const (2 * M ^ 2))) hpt
    have hsum_eq : ∫ x : X, (2 * (∫ y : X, h x y ∂μ) ^ 2 + 2 * M ^ 2) ∂μ =
        2 * ∫ x : X, (∫ y : X, h x y ∂μ) ^ 2 ∂μ + 2 * M ^ 2 := by
      have h := integral_add (hrow2_μ_int.const_mul 2) (integrable_const (2 * M ^ 2))
      simpa [Pi.add_apply, integral_const_mul, integral_const, probReal_univ, one_smul] using h
    have hmono' : ∫ x : X, R x ^ 2 ∂μ ≤
        ∫ x : X, (2 * (∫ y : X, h x y ∂μ) ^ 2 + 2 * M ^ 2) ∂μ := by
      simpa only [Pi.add_apply] using hmono
    rw [hsum_eq] at hmono'
    nlinarith [hmono', hrow_mean_le, hM_sq]
  have hcol_sq : ∫ y : X, (S y) ^ 2 ∂μ ≤ 4 * ∫ p : X × X, (h p.1 p.2) ^ 2 ∂(μ.prod μ) := by
    have hcol_mean_le := colMean_sq_le (μ := μ) h hhm hhb
    have hM_sq : M ^ 2 ≤ ∫ p : X × X, (h p.1 p.2) ^ 2 ∂(μ.prod μ) := by
      have h := sq_integral_le_integral_sq (ν := μ.prod μ) hhm (fun p => hhb p.1 p.2)
      dsimp [M, pairOverallMean]; exact h
    have hcol2_μ_int : Integrable (fun y : X => (∫ x : X, h x y ∂μ) ^ 2) μ :=
      integrable_bdd_prob (hcol_meas.pow_const 2) (fun y => by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hlin_bd' y) 2)
    have hpt : ∀ y, (S y) ^ 2 ≤ 2 * (∫ x : X, h x y ∂μ) ^ 2 + 2 * M ^ 2 := by
      intro y
      have hy : S y = (∫ x : X, h x y ∂μ) - M := rfl
      rw [hy]
      nlinarith [sq_nonneg ((∫ x : X, h x y ∂μ) - M),
        sq_nonneg ((∫ x : X, h x y ∂μ) + M)]
    have hmono := integral_mono hS2_μ_int
      ((hcol2_μ_int.const_mul 2).add (integrable_const (2 * M ^ 2))) hpt
    have hsum_eq : ∫ y : X, (2 * (∫ x : X, h x y ∂μ) ^ 2 + 2 * M ^ 2) ∂μ =
        2 * ∫ y : X, (∫ x : X, h x y ∂μ) ^ 2 ∂μ + 2 * M ^ 2 := by
      have h := integral_add (hcol2_μ_int.const_mul 2) (integrable_const (2 * M ^ 2))
      simpa [Pi.add_apply, integral_const_mul, integral_const, probReal_univ, one_smul] using h
    have hmono' : ∫ y : X, S y ^ 2 ∂μ ≤
        ∫ y : X, (2 * (∫ x : X, h x y ∂μ) ^ 2 + 2 * M ^ 2) ∂μ := by
      simpa only [Pi.add_apply] using hmono
    rw [hsum_eq] at hmono'
    nlinarith [hmono', hcol_mean_le, hM_sq]
  have hm_sq_int : Integrable (fun p : X × X => (m p.1 p.2) ^ 2) (μ.prod μ) :=
    integrable_bdd_prob (hm_meas.pow_const 2) (fun p => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hm_bd p.1 p.2) 2)
  have hR2_prod_int : Integrable (fun p : X × X => (R p.1) ^ 2) (μ.prod μ) := by
    simpa using hR2_μ_int.comp_fst (ν := μ) (μ := μ)
  have hS2_prod_int : Integrable (fun p : X × X => (S p.2) ^ 2) (μ.prod μ) := by
    simpa using hS2_μ_int.comp_snd (ν := μ) (μ := μ)
  have hM2_prod_int : Integrable (fun _p : X × X => M ^ 2) (μ.prod μ) := integrable_const _
  have hpt : ∀ p : X × X, (m p.1 p.2) ^ 2 ≤
      4 * ((h p.1 p.2) ^ 2 + (R p.1) ^ 2 + (S p.2) ^ 2 + M ^ 2) := by
    intro p
    have hsum : m p.1 p.2 = h p.1 p.2 + (-R p.1) + (-S p.2) + (-M) := by
      rw [hm_def]; ring
    rw [hsum]
    have h := sq_four_le (h p.1 p.2) (-R p.1) (-S p.2) (-M)
    nlinarith [h]
  have hRHS_int : Integrable (fun p : X × X =>
      4 * ((h p.1 p.2) ^ 2 + (R p.1) ^ 2 + (S p.2) ^ 2 + M ^ 2)) (μ.prod μ) :=
    (((h_h2_int.add hR2_prod_int).add hS2_prod_int).add hM2_prod_int).const_mul 4
  have hmono := integral_mono hm_sq_int hRHS_int hpt
  have hR_prod_eq : ∫ p : X × X, (R p.1) ^ 2 ∂(μ.prod μ) =
      ∫ x : X, (R x) ^ 2 ∂μ := by
    rw [integral_prod _ hR2_prod_int]
    congr 1
    funext x
    change ∫ _y : X, R x ^ 2 ∂μ = R x ^ 2
    rw [integral_const, probReal_univ, one_smul]
  have hS_prod_eq : ∫ p : X × X, (S p.2) ^ 2 ∂(μ.prod μ) =
      ∫ y : X, (S y) ^ 2 ∂μ := by
    rw [integral_prod_symm _ hS2_prod_int]
    congr 1
    funext y
    change ∫ _x : X, S y ^ 2 ∂μ = S y ^ 2
    rw [integral_const, probReal_univ, one_smul]
  have hInt12 : ∫ p : X × X, ((h p.1 p.2) ^ 2 + (R p.1) ^ 2) ∂(μ.prod μ) =
      (∫ p : X × X, (h p.1 p.2) ^ 2 ∂(μ.prod μ)) + ∫ p : X × X, (R p.1) ^ 2 ∂(μ.prod μ) :=
    integral_add h_h2_int hR2_prod_int
  have hInt12_int : Integrable (fun p : X × X => (h p.1 p.2) ^ 2 + (R p.1) ^ 2) (μ.prod μ) := by
    exact h_h2_int.add hR2_prod_int
  have hInt123 : ∫ p : X × X, ((h p.1 p.2) ^ 2 + (R p.1) ^ 2 + (S p.2) ^ 2) ∂(μ.prod μ) =
      (∫ p : X × X, ((h p.1 p.2) ^ 2 + (R p.1) ^ 2) ∂(μ.prod μ)) +
        ∫ p : X × X, (S p.2) ^ 2 ∂(μ.prod μ) :=
    integral_add hInt12_int hS2_prod_int
  have hInt123_int : Integrable (fun p : X × X =>
      (h p.1 p.2) ^ 2 + (R p.1) ^ 2 + (S p.2) ^ 2) (μ.prod μ) := by
    exact hInt12_int.add hS2_prod_int
  have hInt1234 : ∫ p : X × X,
      ((h p.1 p.2) ^ 2 + (R p.1) ^ 2 + (S p.2) ^ 2 + M ^ 2) ∂(μ.prod μ) =
      (∫ p : X × X, ((h p.1 p.2) ^ 2 + (R p.1) ^ 2 + (S p.2) ^ 2) ∂(μ.prod μ)) + M ^ 2 := by
    have h := integral_add hInt123_int hM2_prod_int
    simpa [Pi.add_apply, integral_const, probReal_univ, one_smul] using h
  have hInt_sum : ∫ p : X × X,
      4 * ((h p.1 p.2) ^ 2 + (R p.1) ^ 2 + (S p.2) ^ 2 + M ^ 2) ∂(μ.prod μ) =
      4 * ((∫ p : X × X, (h p.1 p.2) ^ 2 ∂(μ.prod μ)) +
        (∫ p : X × X, (R p.1) ^ 2 ∂(μ.prod μ)) +
        (∫ p : X × X, (S p.2) ^ 2 ∂(μ.prod μ)) + M ^ 2) := by
    rw [integral_const_mul, hInt1234, hInt123, hInt12]
  rw [hInt_sum, hR_prod_eq, hS_prod_eq] at hmono
  nlinarith [hmono, hrow_sq, hcol_sq, hM_sq_top, hH2_nonneg]

end RieszChaos.ProofsB.E4Inc
