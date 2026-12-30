module

public import RieszChaos.Setting.ProfileDefs
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# The Gaussian test datum for the strong-profile route

We choose the explicit positive probability density
`spDatum z = π^{-3} exp(-|x|^2 - |v|^2)` on phase space.  This file records
its positivity, smoothness, total mass one, and explicit decay / gradient
bounds used in the short-time contraction.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProductSpace

namespace RieszChaos.I1

open RieszChaos

/-- Unnormalised Gaussian `exp(-|x|^2 - |v|^2)` on phase space. -/
noncomputable def spRaw (z : Phase) : ℝ :=
  Real.exp (-(‖z.1‖ ^ 2 + ‖z.2‖ ^ 2))

lemma spRaw_pos (z : Phase) : 0 < spRaw z := Real.exp_pos _

lemma spRaw_contDiff : ContDiff ℝ (⊤ : ℕ∞) spRaw := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun z : Phase => ‖z.1‖ ^ 2) :=
    (contDiff_norm_sq ℝ (n := (⊤ : ℕ∞))).comp contDiff_fst
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun z : Phase => ‖z.2‖ ^ 2) :=
    (contDiff_norm_sq ℝ (n := (⊤ : ℕ∞))).comp contDiff_snd
  exact Real.contDiff_exp.comp (h1.add h2).neg

lemma spRaw_contDiff_one : ContDiff ℝ 1 spRaw :=
  spRaw_contDiff.of_le (by simp)

/-- Uniform Gaussian decay of the gradient of `spRaw`. -/
lemma spRaw_fderiv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Phase,
      ‖fderiv ℝ spRaw z‖ ≤ C * Real.exp (-(1 / 2 : ℝ) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) := by
  refine ⟨32, by norm_num, fun z => ?_⟩
  let A : Phase →L[ℝ] ℝ :=
    (2 : ℕ) • ((innerSL ℝ z.1).comp (ContinuousLinearMap.fst ℝ Pos Pos)) +
    (2 : ℕ) • ((innerSL ℝ z.2).comp (ContinuousLinearMap.snd ℝ Pos Pos))
  have h1 : HasFDerivAt (fun w : Phase => ‖w.1‖ ^ 2)
      ((2 : ℕ) • ((innerSL ℝ z.1).comp (ContinuousLinearMap.fst ℝ Pos Pos))) z :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := Pos) (F := Pos) (p := z)).norm_sq
  have h2 : HasFDerivAt (fun w : Phase => ‖w.2‖ ^ 2)
      ((2 : ℕ) • ((innerSL ℝ z.2).comp (ContinuousLinearMap.snd ℝ Pos Pos))) z :=
    (hasFDerivAt_snd (𝕜 := ℝ) (E := Pos) (F := Pos) (p := z)).norm_sq
  have hQ : HasFDerivAt (fun w : Phase => ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) A z := h1.add h2
  have hexp := (Real.hasDerivAt_exp (-(‖z.1‖ ^ 2 + ‖z.2‖ ^ 2))).comp_hasFDerivAt z hQ.neg
  have hsp : HasFDerivAt spRaw
      (Real.exp (-(‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) • -A) z := by
    change HasFDerivAt (fun x : Phase => Real.exp (-(‖x.1‖ ^ 2 + ‖x.2‖ ^ 2))) _ z
    simpa [Function.comp_def, add_comm, add_left_comm, add_assoc] using hexp
  rw [hsp.fderiv, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_neg, mul_comm]
  set r : ℝ := Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) with hr
  have hQ0 : 0 ≤ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by positivity
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := Real.sq_sqrt hQ0
  have hnorm1 : ‖z.1‖ ≤ r := by
    have h : ‖z.1‖ ^ 2 ≤ r ^ 2 := by rw [hr2]; nlinarith [sq_nonneg (‖z.1‖), sq_nonneg (‖z.2‖)]
    calc ‖z.1‖ = Real.sqrt (‖z.1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (r ^ 2) := Real.sqrt_le_sqrt h
      _ = r := Real.sqrt_sq hr0
  have hnorm2 : ‖z.2‖ ≤ r := by
    have h : ‖z.2‖ ^ 2 ≤ r ^ 2 := by rw [hr2]; nlinarith [sq_nonneg (‖z.1‖), sq_nonneg (‖z.2‖)]
    calc ‖z.2‖ = Real.sqrt (‖z.2‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (r ^ 2) := Real.sqrt_le_sqrt h
      _ = r := Real.sqrt_sq hr0
  have hD : ‖A‖ ≤ 4 * r := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    have hfst : ‖w.1‖ ≤ ‖w‖ := by rw [Prod.norm_def]; exact le_max_left _ _
    have hsnd : ‖w.2‖ ≤ ‖w‖ := by rw [Prod.norm_def]; exact le_max_right _ _
    have e1 : ((2 : ℕ) • ((innerSL ℝ z.1).comp (ContinuousLinearMap.fst ℝ Pos Pos))) w =
        2 * inner ℝ z.1 w.1 := by
      simp [innerSL_apply_apply]
    have e2 : ((2 : ℕ) • ((innerSL ℝ z.2).comp (ContinuousLinearMap.snd ℝ Pos Pos))) w =
        2 * inner ℝ z.2 w.2 := by
      simp [innerSL_apply_apply]
    change ‖A w‖ ≤ 4 * r * ‖w‖
    have hAw : A w = 2 * inner ℝ z.1 w.1 + 2 * inner ℝ z.2 w.2 := by
      simp [A, e1, e2]
    rw [hAw, Real.norm_eq_abs]
    have hcs1 : |inner ℝ z.1 w.1| ≤ ‖z.1‖ * ‖w.1‖ := abs_real_inner_le_norm _ _
    have hcs2 : |inner ℝ z.2 w.2| ≤ ‖z.2‖ * ‖w.2‖ := abs_real_inner_le_norm _ _
    have hb1 : |2 * inner ℝ z.1 w.1| ≤ 2 * r * ‖w‖ := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * |inner ℝ z.1 w.1| ≤ 2 * (‖z.1‖ * ‖w.1‖) := by gcongr
        _ ≤ 2 * (r * ‖w‖) := by gcongr
        _ = 2 * r * ‖w‖ := by ring
    have hb2 : |2 * inner ℝ z.2 w.2| ≤ 2 * r * ‖w‖ := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * |inner ℝ z.2 w.2| ≤ 2 * (‖z.2‖ * ‖w.2‖) := by gcongr
        _ ≤ 2 * (r * ‖w‖) := by gcongr
        _ = 2 * r * ‖w‖ := by ring
    calc |2 * inner ℝ z.1 w.1 + 2 * inner ℝ z.2 w.2|
        ≤ |2 * inner ℝ z.1 w.1| + |2 * inner ℝ z.2 w.2| := abs_add_le _ _
      _ ≤ 2 * r * ‖w‖ + 2 * r * ‖w‖ := add_le_add hb1 hb2
      _ = 4 * r * ‖w‖ := by ring
  have hr_bound : r * Real.exp (-(1 / 2 : ℝ) * r ^ 2) ≤ 3 := by
    have h1 : r ≤ Real.exp r := by
      have := Real.add_one_le_exp r
      linarith
    have h2 : Real.exp r ≤ Real.exp (1 / 2) * Real.exp ((1 / 2 : ℝ) * r ^ 2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      nlinarith [sq_nonneg (r - 1)]
    have h3 : Real.exp (1 / 2) ≤ 3 := by
      have hlt := Real.exp_one_lt_three
      have hle : Real.exp (1 / 2) ≤ Real.exp 1 := Real.exp_le_exp.2 (by norm_num)
      linarith
    calc r * Real.exp (-(1 / 2 : ℝ) * r ^ 2)
        ≤ (Real.exp (1 / 2) * Real.exp ((1 / 2 : ℝ) * r ^ 2)) *
            Real.exp (-(1 / 2 : ℝ) * r ^ 2) :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
      _ = Real.exp (1 / 2) := by
          rw [mul_assoc, ← Real.exp_add]
          ring_nf
          simp
      _ ≤ 3 := h3
  calc ‖A‖ * Real.exp (-(‖z.1‖ ^ 2 + ‖z.2‖ ^ 2))
      ≤ (4 * r) * Real.exp (-(r ^ 2)) := by
        rw [hr2]
        gcongr
    _ = 4 * (r * Real.exp (-(1 / 2 : ℝ) * r ^ 2)) * Real.exp (-(1 / 2 : ℝ) * r ^ 2) := by
        rw [show Real.exp (-(r ^ 2)) = Real.exp (-(1 / 2 : ℝ) * r ^ 2) *
          Real.exp (-(1 / 2 : ℝ) * r ^ 2) by
          rw [← Real.exp_add]; congr 1; ring]
        ring
    _ ≤ 4 * 3 * Real.exp (-(1 / 2 : ℝ) * r ^ 2) := by
        have hnn : 0 ≤ Real.exp (-(1 / 2 : ℝ) * r ^ 2) := (Real.exp_pos _).le
        gcongr
    _ = 12 * Real.exp (-(1 / 2 : ℝ) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) := by
        rw [hr2]; norm_num
    _ ≤ 32 * Real.exp (-(1 / 2 : ℝ) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) := by
        gcongr; norm_num

lemma spRaw_integrable_one : Integrable (fun x : Pos => Real.exp (-(‖x‖ ^ 2))) volume := by
  have hc : Integrable (fun x : Pos =>
      Complex.exp (-(1 : ℂ) * (((↑‖x‖ : ℂ)) ^ 2) + 0 * (inner ℝ (0 : Pos) x : ℂ))) volume :=
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Pos) (b := (1 : ℂ)) (c := 0) (w := 0) (by norm_num)
  have hn := hc.norm
  have hnorm : (fun x : Pos => ‖Complex.exp (-(1 : ℂ) * (((↑‖x‖ : ℂ)) ^ 2) + 0 * (inner ℝ (0 : Pos) x : ℂ))‖)
      = fun x : Pos => Real.exp (-(‖x‖ ^ 2)) := by
    funext x
    rw [Complex.norm_exp]
    have hre : (-(1 : ℂ) * (((↑‖x‖ : ℂ)) ^ 2) + 0 * (inner ℝ (0 : Pos) x : ℂ)).re = -(‖x‖ ^ 2) := by
      rw [zero_mul, add_zero, neg_mul, one_mul, ← Complex.ofReal_pow]
      exact Complex.ofReal_re _
    rw [hre]
  rwa [hnorm] at hn

lemma spRaw_integrable : Integrable spRaw (volume : Measure Phase) := by
  have h1 := spRaw_integrable_one
  have hprod : Integrable (fun z : Phase => Real.exp (-(‖z.1‖ ^ 2)) * Real.exp (-(‖z.2‖ ^ 2))) volume :=
    h1.mul_prod h1
  refine hprod.congr (Filter.Eventually.of_forall fun z => ?_)
  simp [spRaw, Real.exp_add, add_comm]

lemma spRaw_integral : (∫ z : Phase, spRaw z) = (Real.pi) ^ (3 : ℝ) := by
  have h1 : (∫ x : Pos, Real.exp (-(‖x‖ ^ 2))) = (Real.pi) ^ (3 / 2 : ℝ) := by
    have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Pos) (b := (1 : ℝ)) one_pos
    simpa using h
  have hprod : (∫ z : Phase, spRaw z) =
      ∫ x : Pos, ∫ v : Pos, spRaw (x, v) := by
    rw [MeasureTheory.Measure.volume_eq_prod Pos Pos]
    exact MeasureTheory.integral_prod (μ := (volume : Measure Pos))
      (ν := (volume : Measure Pos)) spRaw spRaw_integrable
  rw [hprod]
  have hfun : ∀ x : Pos, (∫ v : Pos, spRaw (x, v)) =
      Real.exp (-(‖x‖ ^ 2)) * (Real.pi) ^ (3 / 2 : ℝ) := by
    intro x
    have hpt : (fun v : Pos => spRaw (x, v)) =
        fun v : Pos => Real.exp (-(‖x‖ ^ 2)) * Real.exp (-(‖v‖ ^ 2)) := by
      funext v
      unfold spRaw
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hpt, integral_const_mul, h1]
  simp_rw [hfun]
  rw [integral_mul_const, h1]
  have hpi : (Real.pi) ^ (3 / 2 : ℝ) * (Real.pi) ^ (3 / 2 : ℝ) = (Real.pi) ^ (3 : ℝ) := by
    rw [← Real.rpow_add Real.pi_pos]
    norm_num
  exact hpi

/-- The normalised Gaussian probability density on phase space. -/
noncomputable def spDatum (z : Phase) : ℝ :=
  ((Real.pi) ^ (3 : ℝ))⁻¹ * spRaw z

lemma spDatum_pos (z : Phase) : 0 < spDatum z := by
  unfold spDatum
  exact mul_pos (inv_pos.mpr (Real.rpow_pos_of_pos Real.pi_pos 3)) (spRaw_pos z)

lemma spDatum_contDiff_one : ContDiff ℝ 1 spDatum := by
  unfold spDatum
  exact contDiff_const.mul spRaw_contDiff_one

lemma spDatum_integrable : Integrable spDatum volume := by
  unfold spDatum
  exact spRaw_integrable.const_mul _

lemma spDatum_integral : (∫ z : Phase, spDatum z) = 1 := by
  unfold spDatum
  rw [integral_const_mul, spRaw_integral]
  field_simp [(Real.rpow_pos_of_pos Real.pi_pos 3).ne']


lemma spDatum_fderiv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Phase,
      ‖fderiv ℝ spDatum z‖ ≤ C * Real.exp (-(1 / 2 : ℝ) * phaseNormSq z) := by
  obtain ⟨C, hC0, hC⟩ := spRaw_fderiv_bound
  refine ⟨((Real.pi) ^ (3 : ℝ))⁻¹ * C, ?_, fun z => ?_⟩
  · have hpi : 0 < (Real.pi) ^ (3 : ℝ) := Real.rpow_pos_of_pos Real.pi_pos 3
    positivity
  · have hdiff : DifferentiableAt ℝ spRaw z :=
      (spRaw_contDiff.differentiable (by simp)) z
    have hfun : spDatum = fun y : Phase => ((Real.pi) ^ (3 : ℝ))⁻¹ * spRaw y := rfl
    rw [hfun, fderiv_const_mul hdiff]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.rpow_pos_of_pos Real.pi_pos 3))]
    calc ((Real.pi) ^ (3 : ℝ))⁻¹ * ‖fderiv ℝ spRaw z‖
        ≤ ((Real.pi) ^ (3 : ℝ))⁻¹ *
            (C * Real.exp (-(1 / 2 : ℝ) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2))) :=
          mul_le_mul_of_nonneg_left (hC z)
            (inv_nonneg.mpr (Real.rpow_pos_of_pos Real.pi_pos 3).le)
      _ = ((Real.pi) ^ (3 : ℝ))⁻¹ * C *
            Real.exp (-(1 / 2 : ℝ) * phaseNormSq z) := by
          rw [phaseNormSq_def]; ring

end RieszChaos.I1
