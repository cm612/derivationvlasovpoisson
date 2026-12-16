module

public import CoulombCutoff.Setting.Data
public import CoulombCutoff.Infra.VP.Apriori.Frame
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# An explicit short datum

Auxiliary to the non-vacuity statement of Theorem 1 (A.I5.5, `ShortMainNonVacuity`, first clause):
the class `IsShortDatum c M B` of rev4 §1 is not empty. Not a paper item.

Witness: `f_in(z) = Z⁻¹ exp(-∑_j ⟨ℓ_j z⟩)`, where `ℓ_j` runs over the six coordinates of
`z = (x, v)`, `⟨s⟩ = √(1 + s²)` and `Z` is the integral of the numerator. Since `⟨s⟩' = s/⟨s⟩` and
`⟨s⟩'' = ⟨s⟩⁻³` are bounded by `1`, `∇ log f_in` and `∇² log f_in` are bounded; since
`∑_k ⟨x_k⟩ ≥ |x|`, `e^{|v|/2} f_in ≤ Z⁻¹ e^{-|x|} e^{-|v|/2}` is integrable.
(The docstring of an earlier skeleton planned a `sech` product; the bracket is used instead.)

Main declarations: `exists_isShortDatum`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

namespace DatumExample

/-- The Japanese bracket `⟨s⟩ = √(1 + s²)`. -/
noncomputable def bracket (s : ℝ) : ℝ := √(1 + s ^ 2)

/-- The six coordinate functionals of phase space: `x_k` for `inl k`, `v_k` for `inr k`. -/
noncomputable def coord : Fin 3 ⊕ Fin 3 → Phase →L[ℝ] ℝ
  | Sum.inl k => (EuclideanSpace.proj k).comp (ContinuousLinearMap.fst ℝ Pos Pos)
  | Sum.inr k => (EuclideanSpace.proj k).comp (ContinuousLinearMap.snd ℝ Pos Pos)

/-- The potential `g(z) = ∑_j ⟨ℓ_j z⟩`. -/
noncomputable def pot (z : Phase) : ℝ := ∑ j, bracket (coord j z)

theorem one_le_bracket (s : ℝ) : 1 ≤ bracket s := by
  calc (1 : ℝ) = √1 := Real.sqrt_one.symm
    _ ≤ √(1 + s ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg s])

theorem bracket_pos (s : ℝ) : 0 < bracket s := lt_of_lt_of_le one_pos (one_le_bracket s)

theorem bracket_sq (s : ℝ) : bracket s ^ 2 = 1 + s ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem abs_le_bracket (s : ℝ) : |s| ≤ bracket s := by
  unfold bracket
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith)

theorem contDiff_bracket : ContDiff ℝ 2 bracket :=
  (contDiff_const.add (contDiff_id.pow 2)).sqrt fun s => by positivity

theorem hasDerivAt_bracket (s : ℝ) : HasDerivAt bracket (s / bracket s) s := by
  have h1 : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s).const_add 1
  have h2 : HasDerivAt bracket (2 * s / (2 * √(1 + s ^ 2))) s := h1.sqrt (by positivity)
  refine h2.congr_deriv ?_
  show _ = s / √(1 + s ^ 2)
  have : 0 < √(1 + s ^ 2) := Real.sqrt_pos.2 (by positivity)
  field_simp

theorem deriv_bracket : deriv bracket = fun s => s / bracket s :=
  funext fun s => (hasDerivAt_bracket s).deriv

theorem hasDerivAt_deriv_bracket (s : ℝ) :
    HasDerivAt (fun y => y / bracket y) (1 / bracket s ^ 3) s := by
  have h : HasDerivAt (fun y => y / bracket y)
      ((1 * bracket s - s * (s / bracket s)) / bracket s ^ 2) s :=
    (hasDerivAt_id' s).div (hasDerivAt_bracket s) (bracket_pos s).ne'
  refine h.congr_deriv ?_
  have hp := bracket_pos s
  have hsq := bracket_sq s
  field_simp
  nlinarith [hsq]

theorem norm_iteratedFDeriv_bracket_le (s : ℝ) {n : ℕ} (hn : n = 1 ∨ n = 2) :
    ‖iteratedFDeriv ℝ n bracket s‖ ≤ 1 := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  have hp := bracket_pos s
  rcases hn with rfl | rfl
  · rw [iteratedDeriv_one, deriv_bracket, abs_div, abs_of_pos hp, div_le_one hp]
    exact abs_le_bracket s
  · rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, deriv_bracket,
      (hasDerivAt_deriv_bracket s).deriv, abs_of_pos (by positivity), div_le_one (by positivity)]
    exact one_le_pow₀ (one_le_bracket s)

theorem contDiff_pot : ContDiff ℝ 2 pot := by
  unfold pot
  exact ContDiff.sum fun j _ => contDiff_bracket.comp (coord j).contDiff

/-- `‖Dⁿ g(z)‖ ≤ ∑_j ‖ℓ_j‖ⁿ` for `n = 1, 2`. -/
theorem norm_iteratedFDeriv_pot_le (z : Phase) {n : ℕ} (hn : n = 1 ∨ n = 2) :
    ‖iteratedFDeriv ℝ n pot z‖ ≤ ∑ j, ‖coord j‖ ^ n := by
  have hn2 : (n : WithTop ℕ∞) ≤ 2 := by rcases hn with rfl | rfl <;> norm_num
  have hcd : ∀ j, ContDiff ℝ n (fun z => bracket (coord j z)) := fun j =>
    (contDiff_bracket.comp (coord j).contDiff).of_le hn2
  have hpot : pot = fun z => ∑ j, bracket (coord j z) := rfl
  rw [hpot, iteratedFDeriv_sum (fun j _ => hcd j), Finset.sum_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hc : iteratedFDeriv ℝ n (fun z => bracket (coord j z)) z =
      (iteratedFDeriv ℝ n bracket (coord j z)).compContinuousLinearMap fun _ => coord j :=
    (coord j).iteratedFDeriv_comp_right contDiff_bracket z hn2
  rw [hc]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc ‖iteratedFDeriv ℝ n bracket (coord j z)‖ * ‖coord j‖ ^ n
      ≤ 1 * ‖coord j‖ ^ n :=
        mul_le_mul_of_nonneg_right (norm_iteratedFDeriv_bracket_le _ hn) (by positivity)
    _ = ‖coord j‖ ^ n := one_mul _

/-- `∑_k ⟨x_k⟩ ≥ |x|` on `ℝ³`. -/
theorem norm_le_sum_bracket (x : Pos) : ‖x‖ ≤ ∑ k, bracket (x k) := by
  have h1 : ‖x‖ ≤ ∑ k, ‖x k‖ := by
    rw [EuclideanSpace.norm_eq]
    calc √(∑ k, ‖x k‖ ^ 2) ≤ √((∑ k, ‖x k‖) ^ 2) :=
          Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _)
      _ = ∑ k, ‖x k‖ := Real.sqrt_sq (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  exact h1.trans (Finset.sum_le_sum fun k _ => by
    rw [Real.norm_eq_abs]; exact abs_le_bracket _)

theorem pot_ge (z : Phase) : ‖z.1‖ + ‖z.2‖ ≤ pot z := by
  unfold pot
  rw [Fintype.sum_sum_type]
  exact add_le_add (norm_le_sum_bracket z.1) (norm_le_sum_bracket z.2)

theorem continuous_pot : Continuous pot := contDiff_pot.continuous

/-- `e^{a|v|} e^{-g}` is integrable for `a < 1`. -/
theorem integrable_exp_mul_exp_neg_pot {a : ℝ} (ha : a < 1) :
    Integrable (fun z : Phase => Real.exp (a * ‖z.2‖) * Real.exp (-pot z)) := by
  have hI : Integrable (fun z : Phase => Real.exp (-(1 * ‖z.1‖)) * Real.exp (-((1 - a) * ‖z.2‖)))
      ((volume : Measure Pos).prod volume) :=
    (integrable_exp_neg_const_mul_norm one_pos).mul_prod
      (integrable_exp_neg_const_mul_norm (by linarith))
  refine hI.mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
  · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_snd.norm)).mul
      (Real.continuous_exp.comp continuous_pot.neg)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_pos (by positivity), ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [pot_ge z, norm_nonneg z.1, norm_nonneg z.2])

theorem integrable_exp_neg_pot : Integrable (fun z : Phase => Real.exp (-pot z)) := by
  simpa using integrable_exp_mul_exp_neg_pot (a := 0) one_pos

end DatumExample

open DatumExample in
/-- Some short datum exists (A.I5.5, first clause of `ShortMainNonVacuity`). -/
theorem exists_isShortDatum : ∃ c M B : ℝ, ∃ fin : Phase → ℝ, IsShortDatum c M B fin := by
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ∫ z, Real.exp (-pot z) := ⟨_, rfl⟩
  have hZpos : 0 < Z := hZ ▸ integral_exp_pos integrable_exp_neg_pot
  obtain ⟨fin, hfin⟩ : ∃ fin : Phase → ℝ, fin = fun z => Z⁻¹ * Real.exp (-pot z) := ⟨_, rfl⟩
  have hlog : (fun z => Real.log (fin z)) = fun z => (-pot) z + Real.log Z⁻¹ := by
    funext z
    rw [hfin, Real.log_mul (inv_pos.2 hZpos).ne' (Real.exp_pos _).ne', Real.log_exp, add_comm]
    rfl
  have hD : ∀ z {n : ℕ}, (n = 1 ∨ n = 2) →
      ‖iteratedFDeriv ℝ n (fun z => Real.log (fin z)) z‖ ≤ ∑ j, (1 + ‖coord j‖) ^ 2 := by
    intro z n hn
    have hn1 : 1 ≤ n := by rcases hn with rfl | rfl <;> norm_num
    rw [hlog, iteratedFDeriv_add_const hn1, iteratedFDeriv_neg, Pi.neg_apply, norm_neg]
    refine (norm_iteratedFDeriv_pot_le z hn).trans (Finset.sum_le_sum fun j _ => ?_)
    have h0 := norm_nonneg (coord j)
    rcases hn with rfl | rfl <;> nlinarith
  refine ⟨1 / 2, ∫ z, Real.exp (1 / 2 * ‖z.2‖) * fin z, ∑ j, (1 + ‖coord j‖) ^ 2, fin,
    ⟨by norm_num, fun z => by rw [hfin]; positivity, ?_, ?_, ?_, ?_, le_rfl, ?_, ?_⟩⟩
  · rw [hfin]; exact contDiff_const.mul (contDiff_pot.neg.exp)
  · rw [hfin]; exact integrable_exp_neg_pot.const_mul _
  · rw [hfin, integral_const_mul, ← hZ, inv_mul_cancel₀ hZpos.ne']
  · rw [hfin]
    simpa [mul_left_comm] using (integrable_exp_mul_exp_neg_pot (a := 1 / 2) (by norm_num)).const_mul
      Z⁻¹
  · intro z
    rw [← norm_iteratedFDeriv_one]
    exact hD z (Or.inl rfl)
  · intro z
    exact hD z (Or.inr rfl)

end CoulombCutoff
