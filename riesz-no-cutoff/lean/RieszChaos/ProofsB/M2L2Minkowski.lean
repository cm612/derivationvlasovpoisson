module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval ENNReal NNReal BigOperators

namespace RieszChaos.ProofsB


/-! ## Elementary `L²` Minkowski inequality for `ℝ≥0∞`-valued lintegrals -/

section Minkowski

/-- Cauchy–Schwarz in the form `∫ f g ≤ √(∫f²) √(∫g²)` for nonnegative real
functions, stated in `ℝ≥0∞`. -/
lemma lintegral_mul_le_sqrt {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hfm : AEMeasurable f μ) (hgm : AEMeasurable g μ) :
    (∫⁻ x, ENNReal.ofReal (f x * g x) ∂μ) ≤
      (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ) ^ (1 / 2 : ℝ) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]; norm_num
  have hold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
    (f := fun x => ENNReal.ofReal (f x)) (g := fun x => ENNReal.ofReal (g x))
    (ENNReal.measurable_ofReal.comp_aemeasurable hfm)
    (ENNReal.measurable_ofReal.comp_aemeasurable hgm)
  -- rewrite both sides
  have h1 : ((fun x => ENNReal.ofReal (f x)) * fun x => ENNReal.ofReal (g x))
      = fun x => ENNReal.ofReal (f x * g x) := by
    funext x
    rw [Pi.mul_apply, ENNReal.ofReal_mul (hf0 x)]
  rw [h1] at hold
  have h2 : (fun x => ENNReal.ofReal (f x) ^ (2 : ℝ))
      = fun x => ENNReal.ofReal (f x ^ 2) := by
    funext x
    rw [ENNReal.ofReal_rpow_of_nonneg (hf0 x) (by norm_num), Real.rpow_two]
  have h3 : (fun x => ENNReal.ofReal (g x) ^ (2 : ℝ))
      = fun x => ENNReal.ofReal (g x ^ 2) := by
    funext x
    rw [ENNReal.ofReal_rpow_of_nonneg (hg0 x) (by norm_num), Real.rpow_two]
  rw [h2, h3] at hold
  exact hold

/-- Adding two squares in `L²`: if `∫ f² ≤ A²` and `∫ g² ≤ B²` (in
`ℝ≥0∞`), then `∫ (f+g)² ≤ (A+B)²`. -/
lemma lintegral_add_sq_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hfm : AEMeasurable f μ) (hgm : AEMeasurable g μ)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hF : ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ ≤ ENNReal.ofReal (A ^ 2))
    (hG : ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ ≤ ENNReal.ofReal (B ^ 2)) :
    ∫⁻ x, ENNReal.ofReal ((f x + g x) ^ 2) ∂μ ≤
      ENNReal.ofReal ((A + B) ^ 2) := by
  have hfg0 : ∀ x, 0 ≤ f x * g x := fun x => mul_nonneg (hf0 x) (hg0 x)
  have hfmul : AEMeasurable (fun x => ENNReal.ofReal (f x * g x)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hfm.mul hgm)
  have hf2 : AEMeasurable (fun x => ENNReal.ofReal (f x ^ 2)) μ := by
    have h : (fun x => ENNReal.ofReal (f x ^ 2)) =
        (fun x => ENNReal.ofReal (f x * f x)) := by
      funext x; rw [sq]
    rw [h]
    exact ENNReal.measurable_ofReal.comp_aemeasurable (hfm.mul hfm)
  have hg2 : AEMeasurable (fun x => ENNReal.ofReal (g x ^ 2)) μ := by
    have h : (fun x => ENNReal.ofReal (g x ^ 2)) =
        (fun x => ENNReal.ofReal (g x * g x)) := by
      funext x; rw [sq]
    rw [h]
    exact ENNReal.measurable_ofReal.comp_aemeasurable (hgm.mul hgm)
  -- pointwise expansion
  have hexp : (fun x => ENNReal.ofReal ((f x + g x) ^ 2)) =
      fun x => ENNReal.ofReal (f x ^ 2) +
        2 * ENNReal.ofReal (f x * g x) + ENNReal.ofReal (g x ^ 2) := by
    funext x
    have h1 : 0 ≤ f x ^ 2 := sq_nonneg _
    have h2 : 0 ≤ 2 * (f x * g x) := by nlinarith [hfg0 x]
    have h3 : 0 ≤ g x ^ 2 := sq_nonneg _
    have h : (f x + g x) ^ 2 = f x ^ 2 + (2 * (f x * g x) + g x ^ 2) := by ring
    rw [h, ENNReal.ofReal_add h1 (by linarith),
      ENNReal.ofReal_add h2 h3, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_ofNat 2]
    ring
  rw [hexp]
  -- linearity of lintegral
  have hint1 : ∫⁻ x, (ENNReal.ofReal (f x ^ 2) + 2 * ENNReal.ofReal (f x * g x)) ∂μ =
      (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ) +
        2 * (∫⁻ x, ENNReal.ofReal (f x * g x) ∂μ) := by
    rw [lintegral_add_left' hf2]
    rw [lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
  have hint2 : ∫⁻ x, (ENNReal.ofReal (f x ^ 2) +
        2 * ENNReal.ofReal (f x * g x) + ENNReal.ofReal (g x ^ 2)) ∂μ =
      (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ) +
        2 * (∫⁻ x, ENNReal.ofReal (f x * g x) ∂μ) +
          (∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ) := by
    have hmeas1 : AEMeasurable (fun x => ENNReal.ofReal (f x ^ 2) +
        2 * ENNReal.ofReal (f x * g x)) μ := by
      exact hf2.add (hfmul.const_mul 2)
    rw [lintegral_add_left' hmeas1, hint1]
  rw [hint2]
  -- Hölder bound
  have hCS := lintegral_mul_le_sqrt hf0 hg0 hfm hgm
  have hsqrtF : (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal A := by
    calc (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ) ^ (1 / 2 : ℝ)
        ≤ (ENNReal.ofReal (A ^ 2)) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow hF (by norm_num)
      _ = ENNReal.ofReal A := by
          rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hA 2) (by norm_num)]
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul hA]
          norm_num
  have hsqrtG : (∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal B := by
    calc (∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ) ^ (1 / 2 : ℝ)
        ≤ (ENNReal.ofReal (B ^ 2)) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow hG (by norm_num)
      _ = ENNReal.ofReal B := by
          rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hB 2) (by norm_num)]
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul hB]
          norm_num
  have hCS' : (∫⁻ x, ENNReal.ofReal (f x * g x) ∂μ) ≤ ENNReal.ofReal A * ENNReal.ofReal B := by
    refine hCS.trans ?_
    exact mul_le_mul' hsqrtF hsqrtG
  -- conclude
  have hAB : 2 * (ENNReal.ofReal A * ENNReal.ofReal B) =
      (2 : ℝ≥0∞) * (ENNReal.ofReal A * ENNReal.ofReal B) := by norm_num
  have hAB' : (2 : ℝ≥0∞) * (ENNReal.ofReal A * ENNReal.ofReal B) =
      ENNReal.ofReal (2 * (A * B)) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul hA,
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  have hsum : ENNReal.ofReal (A ^ 2) + 2 * (ENNReal.ofReal A * ENNReal.ofReal B) +
      ENNReal.ofReal (B ^ 2) = ENNReal.ofReal ((A + B) ^ 2) := by
    rw [hAB, hAB']
    rw [← ENNReal.ofReal_add (sq_nonneg _) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (sq_nonneg _)]
    congr 1
    ring
  calc (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ) +
        2 * (∫⁻ x, ENNReal.ofReal (f x * g x) ∂μ) +
          (∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ)
      ≤ ENNReal.ofReal (A ^ 2) + 2 * (ENNReal.ofReal A * ENNReal.ofReal B) +
          ENNReal.ofReal (B ^ 2) := by
        gcongr
    _ = ENNReal.ofReal ((A + B) ^ 2) := hsum

end Minkowski


section FiniteMinkowski

/-- Finite-sum form of the `L²` triangle inequality: if `∫ f_i² ≤ B_i²` for
all `i`, then `∫ (∑ f_i)² ≤ (∑ B_i)²`. -/
lemma lintegral_sum_sq_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {n : ℕ} (f : Fin n → X → ℝ) (hf0 : ∀ (i : Fin n) (x : X), 0 ≤ f i x)
    (hfm : ∀ i, AEMeasurable (f i) μ) (B : Fin n → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hF : ∀ i, ∫⁻ x, ENNReal.ofReal (f i x ^ 2) ∂μ ≤ ENNReal.ofReal (B i ^ 2)) :
    ∫⁻ x, ENNReal.ofReal ((∑ i : Fin n, f i x) ^ 2) ∂μ ≤
      ENNReal.ofReal ((∑ i : Fin n, B i) ^ 2) := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      let f0 : Fin n → X → ℝ := fun i => f (Fin.castSucc i)
      let fl : X → ℝ := f (Fin.last n)
      let B0 : Fin n → ℝ := fun i => B (Fin.castSucc i)
      let Bl : ℝ := B (Fin.last n)
      have hsum : ∀ x, (∑ i : Fin (n + 1), f i x) =
          (∑ i : Fin n, f0 i x) + fl x := by
        intro x
        rw [Fin.sum_univ_castSucc]
      have hnonneg : ∀ x, 0 ≤ (∑ i : Fin n, f0 i x) := fun x =>
        Finset.sum_nonneg fun i _ => hf0 _ x
      have hmeas_sum : AEMeasurable (fun x => ∑ i : Fin n, f0 i x) μ := by
        exact Finset.aemeasurable_fun_sum Finset.univ
          (fun i _ => hfm (Fin.castSucc i))
      have hm := ih f0 (fun i x => hf0 (Fin.castSucc i) x)
        (fun i => hfm (Fin.castSucc i)) B0 (fun i => hB (Fin.castSucc i))
        (fun i => hF (Fin.castSucc i))
      have hstep := lintegral_add_sq_le hnonneg (hf0 (Fin.last n))
        hmeas_sum (hfm (Fin.last n)) (Finset.sum_nonneg fun i _ => hB (Fin.castSucc i))
        (hB (Fin.last n))
        (by simpa [B0] using hm) (by simpa [fl] using hF (Fin.last n))
      have hfun : (fun x => ENNReal.ofReal ((∑ i : Fin (n + 1), f i x) ^ 2))
          = fun x => ENNReal.ofReal (((∑ i : Fin n, f0 i x) + fl x) ^ 2) := by
        funext x; rw [hsum x]
      rw [hfun]
      refine hstep.trans_eq ?_
      congr 1
      rw [Fin.sum_univ_castSucc]

end FiniteMinkowski

end RieszChaos.ProofsB
