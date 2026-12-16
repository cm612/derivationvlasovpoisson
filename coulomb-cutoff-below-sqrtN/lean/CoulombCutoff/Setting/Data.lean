module

public import CoulombCutoff.Setting.PhaseSpace
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Initial data classes

Realises `eq:data` of rev4 (R4.1.5; `IsShortDatum`, A.Set.11) and of rev3 (`IsLongDatum`,
A.Set.12), and the inclusion short ⊂ long (A.Set.13; rev3 remark after `eq:data`).
Lean form of the rev3 class: `⟨v⟩^{-n}`-decay and `|∇W|+|∇²W| ≲ W` with an existential constant;
`(f_in/W)^s ∈ C_b^{1,α}` as `C¹`, bounded with bounded derivative, `α`-Hölder derivative.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Metric

/-- rev4 `eq:data` (R4.1.5): positive `C²` probability density with exponential velocity moment
`≤ M` and `‖∇ log f‖, ‖∇² log f‖ ≤ B` (A.Set.11). -/
structure IsShortDatum (c M B : ℝ) (fin : Phase → ℝ) : Prop where
  /-- `c > 0`. -/
  c_pos : 0 < c
  /-- Positivity. -/
  pos : ∀ z, 0 < fin z
  /-- `C²` regularity. -/
  contDiff : ContDiff ℝ 2 fin
  /-- Integrability. -/
  integrable : Integrable fin
  /-- Probability density. -/
  integral_eq_one : ∫ z, fin z = 1
  /-- Exponential velocity moment, integrability. -/
  exp_integrable : Integrable (fun z => Real.exp (c * ‖z.2‖) * fin z)
  /-- Exponential velocity moment, bound. -/
  exp_moment_le : ∫ z, Real.exp (c * ‖z.2‖) * fin z ≤ M
  /-- `‖∇ log f‖ ≤ B`. -/
  grad_log_le : ∀ z, ‖fderiv ℝ (fun z => Real.log (fin z)) z‖ ≤ B
  /-- `‖∇² log f‖ ≤ B`. -/
  hess_log_le : ∀ z, ‖iteratedFDeriv ℝ 2 (fun z => Real.log (fin z)) z‖ ≤ B

/-- rev3 `eq:data` (A.Set.12): `fin` is a probability density admitting a positive `C²`
reference probability density `W` with `W ≲ ⟨v⟩^{-n}`, `|∇W| + |∇²W| ≲ W` and
`(fin/W)^s ∈ C_b^{1,α}` for all `s, α ∈ (0,1)`. -/
structure IsLongDatum (W : Phase → ℝ) (n : ℝ) (fin : Phase → ℝ) : Prop where
  /-- `n > 3`. -/
  n_gt : 3 < n
  /-- `W > 0`. -/
  W_pos : ∀ z, 0 < W z
  /-- `W` is `C²`. -/
  W_contDiff : ContDiff ℝ 2 W
  /-- `W` is a probability density. -/
  W_integrable : Integrable W
  /-- `∫ W = 1`. -/
  W_integral : ∫ z, W z = 1
  /-- `fin` is nonnegative. -/
  nonneg : ∀ z, 0 ≤ fin z
  /-- `fin` is integrable. -/
  integrable : Integrable fin
  /-- `∫ fin = 1`. -/
  integral_eq_one : ∫ z, fin z = 1
  /-- `W ≲ ⟨v⟩^{-n}`. -/
  W_decay : ∃ C : ℝ, ∀ z, W z ≤ C * Real.sqrt (1 + ‖z.2‖ ^ 2) ^ (-n)
  /-- `|∇W| ≲ W`. -/
  W_grad : ∃ C : ℝ, ∀ z, ‖fderiv ℝ W z‖ ≤ C * W z
  /-- `|∇²W| ≲ W`. -/
  W_hess : ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ 2 W z‖ ≤ C * W z
  /-- `(fin/W)^s ∈ C_b^{1,α}` for all `0 < s, α < 1`. -/
  holder : ∀ s : ℝ, 0 < s → s < 1 → ∀ α : NNReal, 0 < α → (α : ℝ) < 1 →
    ContDiff ℝ 1 (fun z => (fin z / W z) ^ s) ∧
    (∃ C : ℝ, ∀ z, |(fin z / W z) ^ s| ≤ C ∧ ‖fderiv ℝ (fun z => (fin z / W z) ^ s) z‖ ≤ C) ∧
    ∃ C : NNReal, HolderWith C α (fderiv ℝ (fun z => (fin z / W z) ^ s))

/-- Harnack on unit balls (as `fin_le_exp_mul` of `Apriori/Frame`; merge in Phase 4). -/
private theorem fin_le_exp_mul_aux {c M B : ℝ} {fin : Phase → ℝ} (h : IsShortDatum c M B fin) {z z' : Phase}
    (hz : z' ∈ ball z 1) : fin z ≤ Real.exp B * fin z' := by
  have hd : ∀ x, DifferentiableAt ℝ (fun z => Real.log (fin z)) x := fun x =>
    DifferentiableAt.log (f := fin) ((h.contDiff.differentiable (by norm_num)).differentiableAt) (h.pos x).ne'
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fun z => Real.log (fin z))
    (s := ball z 1) (x := z') (y := z) (C := B) (fun x _ => hd x) (fun x _ => h.grad_log_le x)
    (convex_ball z 1) hz (mem_ball_self one_pos)
  have hB : 0 ≤ B := (norm_nonneg _).trans (h.grad_log_le z)
  have h1 : ‖z - z'‖ ≤ 1 := by
    have := mem_ball.1 hz; rw [dist_eq_norm, ← norm_neg, neg_sub] at this; exact this.le
  have h2 : Real.log (fin z) - Real.log (fin z') ≤ B := by
    rw [Real.norm_eq_abs] at this
    nlinarith [le_abs_self (Real.log (fin z) - Real.log (fin z')), mul_le_mul_of_nonneg_left h1 hB]
  have h3 : Real.log (fin z) ≤ B + Real.log (fin z') := by linarith
  have := Real.exp_le_exp.2 h3
  rwa [Real.exp_add, Real.exp_log (h.pos z), Real.exp_log (h.pos z')] at this

/-- Pointwise exponential decay (as `IsShortDatum.exists_le_exp` of `Apriori/Frame`). -/
private theorem exists_le_exp_aux (c M B : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ fin : Phase → ℝ, IsShortDatum c M B fin →
      ∀ z : Phase, fin z ≤ A * Real.exp (-(c * ‖z.2‖)) := by
  have : (volume : Measure Phase).IsAddHaarMeasure :=
    inferInstanceAs (Measure.prod volume volume).IsAddHaarMeasure
  set V : ℝ := (volume (ball (0 : Phase) 1)).toReal with hV
  have hVpos : 0 < V := by
    apply ENNReal.toReal_pos
    · exact (measure_ball_pos volume _ one_pos).ne'
    · exact measure_ball_lt_top.ne
  refine ⟨Real.exp (B + c) * max M 1 / V, by positivity, fun fin h z => ?_⟩
  have hc := h.c_pos
  have key : ∀ z' ∈ ball z 1, Real.exp (c * ‖z.2‖) * fin z ≤
      Real.exp (B + c) * (Real.exp (c * ‖z'.2‖) * fin z') := by
    intro z' hz'
    have h1 := fin_le_exp_mul_aux h hz'
    have hn : ‖z.2‖ ≤ ‖z'.2‖ + 1 := by
      have : ‖z.2 - z'.2‖ ≤ 1 := by
        have := mem_ball.1 hz'; rw [dist_eq_norm, ← norm_neg, neg_sub] at this
        exact (norm_snd_le (z - z')).trans this.le
      have := norm_sub_norm_le z.2 z'.2
      linarith
    have h2 : Real.exp (c * ‖z.2‖) ≤ Real.exp c * Real.exp (c * ‖z'.2‖) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.2; nlinarith
    calc Real.exp (c * ‖z.2‖) * fin z ≤ (Real.exp c * Real.exp (c * ‖z'.2‖)) * (Real.exp B * fin z') :=
          mul_le_mul h2 h1 (h.pos z).le (by positivity)
      _ = _ := by rw [Real.exp_add]; ring
  have hint := h.exp_integrable
  have hnn : 0 ≤ᵐ[volume] (fun z : Phase => Real.exp (c * ‖z.2‖) * fin z) :=
    Filter.Eventually.of_forall fun z => by have := h.pos z; positivity
  have hset : ∫ z' in ball z 1, Real.exp (c * ‖z'.2‖) * fin z' ≤ max M 1 :=
    (setIntegral_le_integral hint hnn).trans (h.exp_moment_le.trans (le_max_left _ _))
  have hvol : (volume (ball z 1)).toReal = V := by
    rw [Measure.addHaar_ball_center]
  have hlow : V * (Real.exp (c * ‖z.2‖) * fin z) ≤ Real.exp (B + c) * ∫ z' in ball z 1,
      Real.exp (c * ‖z'.2‖) * fin z' := by
    rw [← integral_const_mul]
    have := setIntegral_mono_on (μ := volume) (s := ball z 1)
      (f := fun _ => Real.exp (c * ‖z.2‖) * fin z)
      (g := fun z' => Real.exp (B + c) * (Real.exp (c * ‖z'.2‖) * fin z'))
      (integrableOn_const measure_ball_lt_top.ne)
      ((hint.const_mul _).integrableOn) measurableSet_ball key
    rw [setIntegral_const, measureReal_def, hvol, smul_eq_mul] at this
    exact this
  have hpos : 0 < Real.exp (c * ‖z.2‖) := Real.exp_pos _
  have h5 : fin z * V ≤ Real.exp (B + c) * max M 1 * Real.exp (-(c * ‖z.2‖)) := by
    have h6 : V * (Real.exp (c * ‖z.2‖) * fin z) ≤ Real.exp (B + c) * max M 1 :=
      hlow.trans (mul_le_mul_of_nonneg_left hset (Real.exp_pos _).le)
    have h7 := mul_le_mul_of_nonneg_right h6 (Real.exp_pos (-(c * ‖z.2‖))).le
    have : V * (Real.exp (c * ‖z.2‖) * fin z) * Real.exp (-(c * ‖z.2‖)) = fin z * V := by
      rw [Real.exp_neg]; field_simp
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hVpos]
  linarith


/-- `fderiv f_in = f_in • fderiv (log f_in)` for a short datum. -/
private theorem fderiv_eq_smul_logDeriv {c M B : ℝ} {fin : Phase → ℝ} (h : IsShortDatum c M B fin)
    (z : Phase) : fderiv ℝ fin z = fin z • fderiv ℝ (fun z => Real.log (fin z)) z := by
  have hd : DifferentiableAt ℝ fin z := (h.contDiff.differentiable (by norm_num)).differentiableAt
  rw [(hd.hasFDerivAt.log (h.pos z).ne').fderiv, smul_smul, mul_inv_cancel₀ (h.pos z).ne', one_smul]

/-- rev3 remark after `eq:data` ("one can take `W = f_in`"): a short datum is a long datum with
`W = f_in`, for some `n > 3` (A.Set.13). -/
theorem IsShortDatum.isLongDatum {c M B : ℝ} {fin : Phase → ℝ} (h : IsShortDatum c M B fin) :
    ∃ n : ℝ, IsLongDatum fin n fin := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (h.grad_log_le 0)
  have hc := h.c_pos
  have hpos := h.pos
  set L : Phase → (Phase →L[ℝ] ℝ) := fun z => fderiv ℝ (fun z => Real.log (fin z)) z with hL
  have hlogC : ContDiff ℝ 2 (fun z => Real.log (fin z)) := h.contDiff.log fun z => (hpos z).ne'
  have hLd : Differentiable ℝ L := hlogC.fderiv_right (m := 1) (by norm_num) |>.differentiable
    (by norm_num)
  have hfd : Differentiable ℝ fin := h.contDiff.differentiable (by norm_num)
  have hgrad : ∀ z, ‖fderiv ℝ fin z‖ ≤ B * fin z := fun z => by
    rw [fderiv_eq_smul_logDeriv h, norm_smul, Real.norm_eq_abs, abs_of_pos (hpos z), mul_comm]
    exact mul_le_mul_of_nonneg_right (h.grad_log_le z) (hpos z).le
  refine ⟨4, ⟨by norm_num, hpos, h.contDiff, h.integrable, h.integral_eq_one, fun z => (hpos z).le,
    h.integrable, h.integral_eq_one, ?_, ⟨B, hgrad⟩, ⟨B + B ^ 2, fun z => ?_⟩, ?_⟩⟩
  · -- decay
    obtain ⟨A, hA, hAle⟩ := exists_le_exp_aux c M B
    refine ⟨A * (2 * (1 + 24 / c ^ 4)), fun z => ?_⟩
    set r := ‖z.2‖ with hr
    have hr0 : 0 ≤ r := norm_nonneg _
    have hs : Real.sqrt (1 + r ^ 2) ^ (-(4 : ℝ)) = ((1 + r ^ 2) ^ 2)⁻¹ := by
      rw [Real.rpow_neg (Real.sqrt_nonneg _), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by positivity)]
    rw [hs]
    have hcr : 0 ≤ c * r := mul_nonneg hc.le hr0
    have h4 : (c * r) ^ 4 / 24 ≤ Real.exp (c * r) := by
      have := Real.pow_div_factorial_le_exp (c * r) hcr 4
      simpa [Nat.factorial] using this
    have hpoly : (1 + r ^ 2) ^ 2 ≤ 2 * (1 + 24 / c ^ 4) * Real.exp (c * r) := by
      have e1 : (1 + r ^ 2) ^ 2 ≤ 2 * (1 + r ^ 4) := by nlinarith [sq_nonneg (r ^ 2 - 1)]
      have e2 : r ^ 4 ≤ 24 / c ^ 4 * Real.exp (c * r) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have : (c * r) ^ 4 = c ^ 4 * r ^ 4 := by ring
        nlinarith
      have e3 : 1 ≤ Real.exp (c * r) := Real.one_le_exp hcr
      nlinarith
    have hq : 0 < (1 + r ^ 2) ^ 2 := by positivity
    calc fin z ≤ A * Real.exp (-(c * r)) := hAle fin h z
      _ = A * (Real.exp (c * r))⁻¹ := by rw [Real.exp_neg]
      _ ≤ A * (2 * (1 + 24 / c ^ 4)) * ((1 + r ^ 2) ^ 2)⁻¹ := by
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hA.le
          rw [← div_eq_mul_inv, le_div_iff₀ hq, ← div_eq_inv_mul, div_le_iff₀ (Real.exp_pos _)]
          linarith
  · -- Hessian
    have hfun : fderiv ℝ fin = fun z => fin z • L z := funext (fderiv_eq_smul_logDeriv h)
    have hD : HasFDerivAt (fun z => fin z • L z)
        (fin z • fderiv ℝ L z + (fderiv ℝ fin z).smulRight (L z)) z :=
      (hfd z).hasFDerivAt.smul (hLd z).hasFDerivAt
    have e1 : ‖iteratedFDeriv ℝ 2 fin z‖ = ‖fderiv ℝ (fderiv ℝ fin) z‖ := by
      rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
    have e2 : ‖fderiv ℝ L z‖ ≤ B := by
      have := h.hess_log_le z
      rwa [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at this
    rw [e1, hfun, hD.fderiv]
    refine (norm_add_le (fin z • fderiv ℝ L z) ((fderiv ℝ fin z).smulRight (L z))).trans ?_
    have e5 : ‖fin z • fderiv ℝ L z‖ ≤ fin z * ‖fderiv ℝ L z‖ := by
      refine (ContinuousLinearMap.opNorm_smul_le (fin z) (fderiv ℝ L z)).trans (le_of_eq ?_)
      rw [Real.norm_eq_abs, abs_of_pos (hpos z)]
    rw [ContinuousLinearMap.norm_smulRight_apply]
    have e3 : ‖L z‖ ≤ B := h.grad_log_le z
    have e4 := hgrad z
    refine (add_le_add e5 le_rfl).trans ?_
    calc fin z * ‖fderiv ℝ L z‖ + ‖fderiv ℝ fin z‖ * ‖L z‖ ≤ fin z * B + (B * fin z) * B :=
          add_le_add (mul_le_mul_of_nonneg_left e2 (hpos z).le)
            (mul_le_mul e4 e3 (norm_nonneg _) (mul_nonneg hB (hpos z).le))
      _ = (B + B ^ 2) * fin z := by ring
  · -- Hölder: `(f_in / f_in)^s = 1`
    intro s _ _ α _ _
    have hone : (fun z => (fin z / fin z) ^ s) = fun _ => (1 : ℝ) := by
      funext z; rw [div_self (hpos z).ne', Real.one_rpow]
    rw [hone]
    refine ⟨contDiff_const, ⟨1, fun z => ?_⟩, 0, ?_⟩
    · simp [div_self (hpos z).ne']
    · have : fderiv ℝ (fun _ : Phase => (1 : ℝ)) = fun _ => 0 := by
        funext z; exact fderiv_const_apply 1
      rw [this]
      exact HolderWith.const

end CoulombCutoff
