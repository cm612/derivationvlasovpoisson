module

public import CoulombCutoff.Setting.PhaseSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# The Schur test

Infrastructure I3, node A.I3.8 (PLAN §3; E8). Realises the use of the Schur test in rev4 §4
(operator norm `‖T_H‖_{L²(μ)→L²(μ)} ≤ √(‖H‖_{row} ‖H‖_{col})`, the `‖H‖_{op}` entry of the
Giné--Latała--Zinn bound `eq:glz`; serves A.S4.6).
Lean form: abstract measure space `(α, μ)` (s-finite), kernel `H : α → α → ℝ`, with integrable
rows and columns (needed: Bochner integrals of non-integrable functions are `0`) and row and
column `L¹` bounds `A`, `B`; stated for the squared `L²` norm of the majorant (no integrability
assumption on `g`) and as an `eLpNorm` bound for the integral operator.

Main declarations: `lintegral_sq_schur_le`, `eLpNorm_integral_operator_le_of_schur`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]


/-- Weighted Cauchy–Schwarz for `lintegral`s: `(∫ h k)² ≤ (∫ h)(∫ h k²)`. -/
theorem lintegral_weighted_cs {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {h k : α → ENNReal} (hh : Measurable h) (hk : Measurable k) :
    (∫⁻ a, h a * k a ∂μ) ^ 2 ≤ (∫⁻ a, h a ∂μ) * ∫⁻ a, h a * k a ^ 2 ∂μ := by
  have := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (Real.HolderConjugate.two_two)
    (f := fun a => h a ^ (1/2 : ℝ)) (g := fun a => h a ^ (1/2 : ℝ) * k a)
    (hh.pow_const _).aemeasurable ((hh.pow_const _).mul hk).aemeasurable
  have e1 : ∀ a, (h a ^ (1/2 : ℝ) * (h a ^ (1/2 : ℝ) * k a)) = h a * k a := by
    intro a
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  have e2 : ∀ a, (h a ^ (1/2 : ℝ)) ^ (2:ℝ) = h a := by
    intro a; rw [← ENNReal.rpow_mul]; norm_num
  have e3 : ∀ a, (h a ^ (1/2 : ℝ) * k a) ^ (2:ℝ) = h a * k a ^ 2 := by
    intro a
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), e2]
    norm_cast
  simp only [Pi.mul_apply, e1, e2, e3] at this
  calc (∫⁻ a, h a * k a ∂μ) ^ 2
      ≤ ((∫⁻ a, h a ∂μ) ^ (1/2 : ℝ) * (∫⁻ a, h a * k a ^ 2 ∂μ) ^ (1/2 : ℝ)) ^ 2 := by
        gcongr
    _ = _ := by
        rw [mul_pow]
        congr 1 <;> (rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num)

omit [SFinite μ] in
/-- Pointwise row bound in the Schur test (Cauchy–Schwarz). -/
theorem ofReal_sq_integral_abs_mul_le {H : α → α → ℝ} (hH : Measurable (Function.uncurry H))
    {A : ℝ} (hAi : ∀ z, Integrable (H z) μ) (hA : ∀ z, ∫ z', |H z z'| ∂μ ≤ A)
    {g : α → ℝ} (hg : Measurable g) (z : α) :
    ENNReal.ofReal ((∫ z', |H z z'| * |g z'| ∂μ) ^ 2) ≤
      ENNReal.ofReal A * ∫⁻ z', ENNReal.ofReal (|H z z'|) * ENNReal.ofReal (g z' ^ 2) ∂μ := by
  have hHz : Measurable (H z) := hH.comp measurable_prodMk_left
  have hh : Measurable fun z' => ENNReal.ofReal |H z z'| := (continuous_abs.measurable.comp hHz).ennreal_ofReal
  have hk : Measurable fun z' => ENNReal.ofReal |g z'| := (continuous_abs.measurable.comp hg).ennreal_ofReal
  have hI : ∫ z', |H z z'| * |g z'| ∂μ =
      (∫⁻ z', ENNReal.ofReal |H z z'| * ENNReal.ofReal |g z'| ∂μ).toReal := by
    have hm : Measurable fun z' => |H z z'| * |g z'| :=
      (continuous_abs.measurable.comp hHz).mul (continuous_abs.measurable.comp hg)
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun z' => mul_nonneg (abs_nonneg _) (abs_nonneg _))
      hm.aestronglyMeasurable]
    simp_rw [ENNReal.ofReal_mul (abs_nonneg _)]
  have hrow : ∫⁻ z', ENNReal.ofReal |H z z'| ∂μ ≤ ENNReal.ofReal A := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hAi z).abs
      (Filter.Eventually.of_forall fun _ => abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hA z)
  have hcs := lintegral_weighted_cs μ hh hk
  have hk2 : ∀ z', ENNReal.ofReal |g z'| ^ 2 = ENNReal.ofReal (g z' ^ 2) := fun z' => by
    rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  simp_rw [hk2] at hcs
  rw [hI, ENNReal.ofReal_pow ENNReal.toReal_nonneg]
  calc ENNReal.ofReal (∫⁻ z', ENNReal.ofReal |H z z'| * ENNReal.ofReal |g z'| ∂μ).toReal ^ 2
      ≤ (∫⁻ z', ENNReal.ofReal |H z z'| * ENNReal.ofReal |g z'| ∂μ) ^ 2 := by
        gcongr; exact ENNReal.ofReal_toReal_le
    _ ≤ _ := hcs.trans (by gcongr)

/-- A.I3.8 (Schur, majorant form): if `∫ |H(z,·)| dμ ≤ A` for all `z` and `∫ |H(·,z')| dμ ≤ B`
for all `z'`, then `‖∫ |H(z,z')| |g(z')| dμ(z')‖²_{L²(dz)} ≤ A B ‖g‖²_{L²}` (as `lintegral`s). -/
theorem lintegral_sq_schur_le {H : α → α → ℝ} (hH : Measurable (Function.uncurry H)) {A B : ℝ}
    (hAi : ∀ z, Integrable (H z) μ) (hBi : ∀ z', Integrable (fun z => H z z') μ)
    (hA : ∀ z, ∫ z', |H z z'| ∂μ ≤ A) (hB : ∀ z', ∫ z, |H z z'| ∂μ ≤ B)
    {g : α → ℝ} (hg : Measurable g) :
    ∫⁻ z, ENNReal.ofReal ((∫ z', |H z z'| * |g z'| ∂μ) ^ 2) ∂μ ≤
      ENNReal.ofReal (A * B) * ∫⁻ z, ENNReal.ofReal (g z ^ 2) ∂μ := by
  rcases isEmpty_or_nonempty α with hα | hα
  · simp
  have hA0 : 0 ≤ A := (integral_nonneg fun _ => abs_nonneg _).trans (hA hα.some)
  have hmeas : Measurable (Function.uncurry fun z z' =>
      ENNReal.ofReal |H z z'| * ENNReal.ofReal (g z' ^ 2)) :=
    ((continuous_abs.measurable.comp hH).ennreal_ofReal).mul ((hg.pow_const 2).ennreal_ofReal.comp measurable_snd)
  calc ∫⁻ z, ENNReal.ofReal ((∫ z', |H z z'| * |g z'| ∂μ) ^ 2) ∂μ
      ≤ ∫⁻ z, ENNReal.ofReal A * ∫⁻ z', ENNReal.ofReal |H z z'| * ENNReal.ofReal (g z' ^ 2) ∂μ ∂μ :=
        lintegral_mono fun z => ofReal_sq_integral_abs_mul_le hH hAi hA hg z
    _ = ENNReal.ofReal A * ∫⁻ z', ∫⁻ z, ENNReal.ofReal |H z z'| * ENNReal.ofReal (g z' ^ 2) ∂μ ∂μ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_lintegral_swap hmeas.aemeasurable]
    _ ≤ ENNReal.ofReal A * ∫⁻ z', ENNReal.ofReal B * ENNReal.ofReal (g z' ^ 2) ∂μ := by
        gcongr with z'
        have hcol : Measurable fun z => ENNReal.ofReal |H z z'| :=
          (continuous_abs.measurable.comp (hH.comp measurable_prodMk_right)).ennreal_ofReal
        rw [lintegral_mul_const _ hcol]
        gcongr
        rw [← ofReal_integral_eq_lintegral_ofReal (hBi z').abs
          (Filter.Eventually.of_forall fun _ => abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hB z')
    _ = _ := by
        rw [lintegral_const_mul _ (hg.pow_const 2).ennreal_ofReal, ← mul_assoc,
          ← ENNReal.ofReal_mul hA0]


/-- A.I3.8 (E8, Schur test): `‖T_H g‖_{L²(μ)} ≤ √(A B) ‖g‖_{L²(μ)}` for `T_H g(z) = ∫ H(z,z') g(z')
dμ(z')`. -/
theorem eLpNorm_integral_operator_le_of_schur {H : α → α → ℝ}
    (hH : Measurable (Function.uncurry H)) {A B : ℝ}
    (hAi : ∀ z, Integrable (H z) μ) (hBi : ∀ z', Integrable (fun z => H z z') μ)
    (hA : ∀ z, ∫ z', |H z z'| ∂μ ≤ A) (hB : ∀ z', ∫ z, |H z z'| ∂μ ≤ B)
    {g : α → ℝ} (hg : Measurable g) :
    eLpNorm (fun z => ∫ z', H z z' * g z' ∂μ) 2 μ ≤
      ENNReal.ofReal (Real.sqrt (A * B)) * eLpNorm g 2 μ := by
  have hmT : AEStronglyMeasurable (fun z => ∫ z', H z z' * g z' ∂μ) μ := by
    have : Measurable (Function.uncurry fun z z' => H z z' * g z') :=
      hH.mul (hg.comp measurable_snd)
    exact (StronglyMeasurable.integral_prod_right' this.stronglyMeasurable).aestronglyMeasurable
  have hsq : eLpNorm (fun z => ∫ z', H z z' * g z' ∂μ) 2 μ ^ 2 ≤
      ENNReal.ofReal (A * B) * eLpNorm g 2 μ ^ 2 := by
    have e1 := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hmT
    have e2 := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (μ := μ) (f := g) two_ne_zero
      hg.aestronglyMeasurable
    simp only [NNReal.coe_ofNat, ENNReal.rpow_two, ENNReal.coe_ofNat] at e1 e2
    have e3 : ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ = ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ := by
      refine lintegral_congr fun x => ?_
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
    rw [e1, e2, e3]
    refine le_trans (lintegral_mono fun z => ?_) (lintegral_sq_schur_le hH hAi hBi hA hB hg)
    have h1 : ‖∫ z', H z z' * g z' ∂μ‖ ≤ ∫ z', |H z z'| * |g z'| ∂μ := by
      refine (norm_integral_le_integral_norm _).trans ?_
      simp
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by gcongr)
  have hsq' : eLpNorm (fun z => ∫ z', H z z' * g z' ∂μ) 2 μ ^ 2 ≤
      (ENNReal.ofReal (Real.sqrt (A * B)) * eLpNorm g 2 μ) ^ 2 := by
    refine hsq.trans (le_of_eq ?_)
    rw [mul_pow, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
    rcases isEmpty_or_nonempty α with hα | hα
    · simp
    have hA0 : 0 ≤ A := (integral_nonneg fun _ => abs_nonneg _).trans (hA hα.some)
    have hB0 : 0 ≤ B := (integral_nonneg fun _ => abs_nonneg _).trans (hB hα.some)
    rw [Real.sq_sqrt (mul_nonneg hA0 hB0)]
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 hsq'


end CoulombCutoff
