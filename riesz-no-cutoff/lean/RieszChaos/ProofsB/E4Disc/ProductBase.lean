module

public import RieszChaos.ProofsB.IndAPi
public import RieszChaos.ProofsB.IndA2
public import RieszChaos.ProofsB.E4Inc.E4IncConditionedPairCore
public import RieszChaos.ProofsB.M2L2Minkowski
public import RieszChaos.ProofsB.M2DyadicMeshAssembly

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal NNReal BigOperators

namespace RieszChaos.ProofsB.E4Disc

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E4Inc

variable {X : Type*} [MeasurableSpace X]

lemma integrable_pos_bdd {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {g : Ω → Pos} (hg : Measurable g)
    {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) : Integrable g ν := by
  exact Integrable.of_bound hg.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

lemma integrable_real_bdd_prob {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {g : Ω → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ x, |g x| ≤ C) : Integrable g ν :=
  integrable_bdd_prob hg hC

/-! ## Marginal of three coordinates -/

/-- Measurable equivalence `(Fin 3 → X) ≃ᵐ X × (X × X)`. -/
noncomputable def finThreeArrowEquiv (X : Type*) [MeasurableSpace X] :
    (Fin 3 → X) ≃ᵐ X × (X × X) where
  toFun x := (x 0, (x 1, x 2))
  invFun p := fun i => if i = 0 then p.1 else if i = 1 then p.2.1 else p.2.2
  left_inv x := by
    funext i
    fin_cases i <;> simp
  right_inv p := by
    rcases p with ⟨a, b, c⟩
    simp
  measurable_toFun := by measurability
  measurable_invFun := by measurability

@[simp] lemma finThreeArrowEquiv_apply (x : Fin 3 → X) :
    finThreeArrowEquiv X x = (x 0, (x 1, x 2)) := rfl

lemma inda_three_arrow_measurePreserving (μ : Measure X) [IsProbabilityMeasure μ] :
    MeasurePreserving (finThreeArrowEquiv X)
      (Measure.pi fun _ : Fin 3 => μ) (μ.prod (μ.prod μ)) := by
  let e1 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => X) 0
  have h1 : MeasurePreserving e1 (Measure.pi fun _ : Fin 3 => μ)
      (μ.prod (Measure.pi fun _ : Fin 2 => μ)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin 3 => μ) 0
  have hfin : MeasurePreserving (MeasurableEquiv.finTwoArrow : (Fin 2 → X) → X × X)
      (Measure.pi fun _ : Fin 2 => μ) (μ.prod μ) :=
    measurePreserving_finTwoArrow μ
  have h2 : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl X) MeasurableEquiv.finTwoArrow :
        X × (Fin 2 → X) → X × (X × X))
      (μ.prod (Measure.pi fun _ : Fin 2 => μ)) (μ.prod (μ.prod μ)) := by
    have hprod := (MeasurePreserving.id μ).prod hfin
    simpa [MeasurableEquiv.prodCongr, Prod.map] using hprod
  have hcomp := h2.comp h1
  have hEq : (finThreeArrowEquiv X : (Fin 3 → X) → X × (X × X)) =
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl X)
        MeasurableEquiv.finTwoArrow : X × (Fin 2 → X) → X × (X × X)) ∘ e1 := by
    funext x
    have h1x : e1 x = (x 0, Fin.tail x) := by
      simp [e1, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv]
    rw [Function.comp_apply, h1x, finThreeArrowEquiv_apply]
    change (x 0, (x 1, x 2)) =
      (Prod.map (id : X → X) (MeasurableEquiv.finTwoArrow : (Fin 2 → X) → X × X))
        (x 0, Fin.tail x)
    simp [MeasurableEquiv.finTwoArrow_apply, Fin.tail]
  rw [hEq]
  exact hcomp

lemma inda_three_integral (μ : Measure X) [IsProbabilityMeasure μ] (G : X → X → X → ℝ) :
    ∫ x : Fin 3 → X, G (x 0) (x 1) (x 2) ∂(Measure.pi fun _ : Fin 3 => μ) =
      ∫ p : X × (X × X), G p.1 p.2.1 p.2.2 ∂(μ.prod (μ.prod μ)) := by
  have h := (inda_three_arrow_measurePreserving (X := X) μ).integral_comp'
    (fun p : X × (X × X) => G p.1 p.2.1 p.2.2)
  simpa [finThreeArrowEquiv_apply] using h

/-! ## Cauchy–Schwarz for probability measures -/

lemma real_abs_integral_mul_le_prob {μ : Measure X} [IsProbabilityMeasure μ]
    {f g : X → ℝ}
    (hfm : AEMeasurable f μ) (hgm : AEMeasurable g μ)
    (hf2 : Integrable (fun x => (f x) ^ 2) μ)
    (hg2 : Integrable (fun x => (g x) ^ 2) μ) :
    |∫ x, f x * g x ∂μ| ≤
      Real.sqrt (∫ x, (f x) ^ 2 ∂μ) * Real.sqrt (∫ x, (g x) ^ 2 ∂μ) := by
  have hCS := RieszChaos.ProofsB.lintegral_mul_le_sqrt (μ := μ)
    (f := fun x => |f x|) (g := fun x => |g x|)
    (fun x => abs_nonneg _) (fun x => abs_nonneg _)
    hfm.abs hgm.abs
  have hf_abs_sq : (fun x : X => |f x| ^ 2) = fun x => (f x) ^ 2 := by
    funext x; rw [sq_abs]
  have hg_abs_sq : (fun x : X => |g x| ^ 2) = fun x => (g x) ^ 2 := by
    funext x; rw [sq_abs]
  have hf_lint : ∫⁻ x : X, ENNReal.ofReal (|f x| ^ 2) ∂μ =
      ENNReal.ofReal (∫ x, (f x) ^ 2 ∂μ) := by
    have hEq : (fun x : X => ENNReal.ofReal (|f x| ^ 2)) =
        fun x : X => ENNReal.ofReal ((f x) ^ 2) := by
      funext x; rw [sq_abs]
    rw [hEq]
    exact (ofReal_integral_eq_lintegral_ofReal hf2
      (Filter.Eventually.of_forall fun x => sq_nonneg _)).symm
  have hg_lint : ∫⁻ x : X, ENNReal.ofReal (|g x| ^ 2) ∂μ =
      ENNReal.ofReal (∫ x, (g x) ^ 2 ∂μ) := by
    have hEq : (fun x : X => ENNReal.ofReal (|g x| ^ 2)) =
        fun x : X => ENNReal.ofReal ((g x) ^ 2) := by
      funext x; rw [sq_abs]
    rw [hEq]
    exact (ofReal_integral_eq_lintegral_ofReal hg2
      (Filter.Eventually.of_forall fun x => sq_nonneg _)).symm
  rw [hf_lint, hg_lint] at hCS
  have hfg_int : Integrable (fun x : X => |f x * g x|) μ := by
    have hmaj : Integrable (fun x : X => (f x) ^ 2 + (g x) ^ 2) μ := hf2.add hg2
    have hmeas : AEStronglyMeasurable (fun x : X => |f x * g x|) μ :=
      (hfm.mul hgm).abs.aestronglyMeasurable
    refine Integrable.mono' (hmaj.const_mul (1 / 2)) hmeas ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_abs]
    have e : |f x * g x| = |f x| * |g x| := abs_mul _ _
    rw [e]
    have hsqf : |f x| ^ 2 = f x ^ 2 := sq_abs _
    have hsqg : |g x| ^ 2 = g x ^ 2 := sq_abs _
    nlinarith [sq_nonneg (|f x| - |g x|), abs_nonneg (f x), abs_nonneg (g x)]
  have habs_eq : ∫⁻ x : X, ENNReal.ofReal (|f x| * |g x|) ∂μ =
      ENNReal.ofReal (∫ x, |f x * g x| ∂μ) := by
    have hfun : (fun x : X => ENNReal.ofReal (|f x| * |g x|)) =
        fun x : X => ENNReal.ofReal |f x * g x| := by
      funext x; rw [abs_mul]
    rw [hfun]
    exact (ofReal_integral_eq_lintegral_ofReal hfg_int
      (Filter.Eventually.of_forall fun x => abs_nonneg _)).symm
  have hreal : ∫ x : X, |f x * g x| ∂μ ≤
      Real.sqrt (∫ x : X, (f x) ^ 2 ∂μ) * Real.sqrt (∫ x : X, (g x) ^ 2 ∂μ) := by
    have h := hCS
    rw [habs_eq] at h
    set A : ℝ := ∫ x : X, (f x) ^ 2 ∂μ with hAdef
    set B : ℝ := ∫ x : X, (g x) ^ 2 ∂μ with hBdef
    have hA0 : 0 ≤ A := integral_nonneg fun x => sq_nonneg _
    have hB0 : 0 ≤ B := integral_nonneg fun x => sq_nonneg _
    have hsqrA : (ENNReal.ofReal A) ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt A) := by
      rw [Real.sqrt_eq_rpow]
      exact ENNReal.ofReal_rpow_of_nonneg hA0 (by norm_num)
    have hsqrB : (ENNReal.ofReal B) ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt B) := by
      rw [Real.sqrt_eq_rpow]
      exact ENNReal.ofReal_rpow_of_nonneg hB0 (by norm_num)
    have hmul_ofReal : ENNReal.ofReal (Real.sqrt A * Real.sqrt B) =
        ENNReal.ofReal (Real.sqrt A) * ENNReal.ofReal (Real.sqrt B) :=
      ENNReal.ofReal_mul (Real.sqrt_nonneg A)
    rw [hsqrA, hsqrB, ← hmul_ofReal] at h
    have hA0' : 0 ≤ ∫ x : X, |f x * g x| ∂μ := integral_nonneg fun x => abs_nonneg _
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B))).mp h
  exact abs_integral_le_integral_abs.trans hreal

end RieszChaos.ProofsB.E4Disc
