module

public import CoulombCutoff.Setting.Data
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The mollification `φ_h ∗ f_in` for rev3 data (rev3 `eq:g`, L542-548; node B.2.8)

Generic facts on the mollification `z ↦ ∫ z', h^{-6} ϕ((z - z')/h) g(z')` of rev3 `eq:g`, stated
for the explicit formula (the definitions `mollify`, `IsMollifier` of
`Long/S2Law/ReferenceDensity.lean` import this file), and the regularity of a datum of `eq:data`
that the choice of `C` in `eq:g` uses:
* `integral_mollifierKernel`: the rescaled kernel has mass one (change of variables
  `z' = z - h y`);
* `abs_mollify_sub_le`: if `|g(z') - g(z)| ≤ ε` on `B_h(z)` then `|φ_h ∗ g (z) - g(z)| ≤ ε`;
* `IsLongDatum.fin_eq_mul_sq` (`f_in = W a`, `a = ((f_in/W)^{1/2})²`), `IsLongDatum.contDiff_fin`,
  `IsLongDatum.exists_fin_le` (`f_in ≲ W`), `IsLongDatum.exists_norm_fderiv_fin_le`
  (`|∇f_in| ≲ W`), `IsLongDatum.exists_W_le_exp` (`W(z') ≤ e^{C|z'-z|} W(z)`, from `|∇W| ≲ W`);
* `IsLongDatum.exists_abs_mollify_sub_le`: `|φ_h ∗ f_in - f_in| ≤ C h W` for `0 < h ≤ 1` (rev3
  L548, the existence of the constant `C` of `eq:g`, Q7);
* `contDiff_mollify`, `integral_mollify`, `mollify_nonneg_of_nonneg`: `φ_h ∗ g` is `C²`, of the same
  mass, nonnegative (via Mathlib's `convolution`, `mollify_eq_convolution`);
* `IsLongDatum.exists_norm_fderiv_mollify_le`, `IsLongDatum.exists_norm_hess_mollify_le` (open,
  risk H): `|∇(φ_h ∗ f_in)| + h^{1-α}|∇²(φ_h ∗ f_in)| ≲_{s,α} (f_in + hW)^{1-2s} W^{2s}`
  (rev3 L555-561).

Differs from the paper: the paper takes the choice of `C` for granted; here it is derived from
`|∇f_in| ≲ W` (chain rule on `f_in = W ((f_in/W)^{1/2})²`) and the slow variation of `W`. The
mollifier is supported in the Euclidean unit ball of `ℝ⁶`, hence in the unit ball of the max norm
of `Phase`.

Main declarations: `integral_mollifierKernel`, `abs_mollify_sub_le`,
`IsLongDatum.exists_abs_mollify_sub_le`, `contDiff_mollify`, `integral_mollify`,
`IsLongDatum.exists_norm_fderiv_mollify_le`, `IsLongDatum.exists_norm_hess_mollify_le`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Metric

/-- A point of the open Euclidean unit ball of `ℝ⁶` lies in the open unit ball of `Phase`. -/
theorem norm_lt_one_of_sq_add_sq_lt_one {y : Phase} (hy : ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2 < 1) :
    ‖y‖ < 1 := by
  rw [Prod.norm_def, max_lt_iff]
  have h1 := norm_nonneg y.1
  have h2 := norm_nonneg y.2
  constructor <;> nlinarith

/-- The rescaled mollifier `z' ↦ h^{-6} ϕ((z - z')/h)` has mass one (rev3 `eq:g`; change of
variables `z' = z - h y`, `dz' = h⁶ dy`). -/
theorem integral_mollifierKernel {ϕ : Phase → ℝ} (hϕ1 : ∫ z, ϕ z = 1) {h : ℝ} (hh : 0 < h)
    (z : Phase) : ∫ z', (h ^ 6)⁻¹ * ϕ (h⁻¹ • (z - z')) = 1 := by
  have : (volume : Measure Phase).IsAddHaarMeasure :=
    inferInstanceAs (Measure.prod volume volume).IsAddHaarMeasure
  have : (volume : Measure Phase).IsAddRightInvariant :=
    inferInstanceAs (Measure.prod volume volume).IsAddRightInvariant
  have e1 : ∀ z', ϕ (h⁻¹ • (z - z')) = ϕ ((-h⁻¹) • (z' - z)) := fun z' => by
    congr 1; rw [neg_smul, ← smul_neg, neg_sub]
  simp_rw [e1]
  rw [integral_const_mul, integral_sub_right_eq_self (fun y => ϕ ((-h⁻¹) • y)) z,
    Measure.integral_comp_smul, hϕ1]
  have hd : Module.finrank ℝ Phase = 6 := by simp
  rw [hd, smul_eq_mul, mul_one, Even.neg_pow (by decide), inv_pow, inv_inv,
    abs_of_pos (by positivity)]
  field_simp

/-- A continuous function vanishing off the Euclidean unit ball of `ℝ⁶` is bounded. -/
theorem exists_norm_le_of_ball_support {ϕ : Phase → ℝ} (hϕc : Continuous ϕ)
    (hϕs : ∀ z : Phase, ϕ z ≠ 0 → ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 < 1) : ∃ B, ∀ y, ‖ϕ y‖ ≤ B :=
  hϕc.bounded_above_of_compact_support
    (HasCompactSupport.intro (isCompact_closedBall (0 : Phase) 1) fun y hy => by
      by_contra h0
      exact hy (mem_closedBall_zero_iff.2 (norm_lt_one_of_sq_add_sq_lt_one (hϕs y h0)).le))

/-- If `|g(z') - g(z)| ≤ ε` for `|z' - z| < h`, then `|φ_h ∗ g (z) - g(z)| ≤ ε` (rev3 L548: the
mollifier is nonnegative, of mass one and supported in `B_h`). -/
theorem abs_mollify_sub_le {ϕ g : Phase → ℝ} (hϕc : Continuous ϕ) (hϕ0 : ∀ z, 0 ≤ ϕ z)
    (hϕs : ∀ z : Phase, ϕ z ≠ 0 → ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 < 1) (hϕ1 : ∫ z, ϕ z = 1)
    (hg : Integrable g) {h : ℝ} (hh : 0 < h) {z : Phase} {ε : ℝ}
    (hε : ∀ z', ‖z' - z‖ < h → |g z' - g z| ≤ ε) :
    |(∫ z', (h ^ 6)⁻¹ * ϕ (h⁻¹ • (z - z')) * g z') - g z| ≤ ε := by
  set k : Phase → ℝ := fun z' => (h ^ 6)⁻¹ * ϕ (h⁻¹ • (z - z')) with hk
  have hk1 : ∫ z', k z' = 1 := integral_mollifierKernel hϕ1 hh z
  have hkint : Integrable k := integrable_of_integral_eq_one hk1
  have hk0 : ∀ z', 0 ≤ k z' := fun z' => mul_nonneg (by positivity) (hϕ0 _)
  have hks : ∀ z', k z' ≠ 0 → ‖z' - z‖ < h := by
    intro z' hz'
    have h1 : ϕ (h⁻¹ • (z - z')) ≠ 0 := fun h0 => hz' (by simp [hk, h0])
    have h2 := norm_lt_one_of_sq_add_sq_lt_one (hϕs _ h1)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hh), ← norm_neg, neg_sub,
      inv_mul_lt_iff₀ hh, mul_one] at h2
    exact h2
  obtain ⟨B, hB⟩ := exists_norm_le_of_ball_support hϕc hϕs
  have hkc : Continuous k :=
    continuous_const.mul (hϕc.comp (by fun_prop))
  have hkg : Integrable (fun z' => k z' * g z') := by
    refine hg.bdd_mul (c := (h ^ 6)⁻¹ * B) hkc.aestronglyMeasurable (ae_of_all _ fun z' => ?_)
    rw [hk, norm_mul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (hB _) (by positivity)
  have e : (∫ z', k z' * g z') - g z = ∫ z', k z' * (g z' - g z) := by
    simp_rw [mul_sub]
    rw [integral_sub hkg (hkint.mul_const _), integral_mul_const, hk1, one_mul]
  change |(∫ z', k z' * g z') - g z| ≤ ε
  rw [e, ← Real.norm_eq_abs]
  calc ‖∫ z', k z' * (g z' - g z)‖ ≤ ∫ z', k z' * ε := by
        refine norm_integral_le_of_norm_le (hkint.mul_const ε) (ae_of_all _ fun z' => ?_)
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hk0 z'), Real.norm_eq_abs]
        by_cases h0 : k z' = 0
        · simp [h0]
        · exact mul_le_mul_of_nonneg_left (hε z' (hks z' h0)) (hk0 z')
    _ = ε := by rw [integral_mul_const, hk1, one_mul]

/-! ### Regularity of a datum of `eq:data` -/

section Datum

variable {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ}

/-- `f_in = W ((f_in/W)^{1/2})²` (rev3 `eq:data`). -/
theorem IsLongDatum.fin_eq_mul_sq (h : IsLongDatum W n fin) (z : Phase) :
    fin z = W z * ((fin z / W z) ^ (1 / 2 : ℝ)) ^ 2 := by
  have hW0 := h.W_pos z
  have hq : 0 ≤ fin z / W z := div_nonneg (h.nonneg z) hW0.le
  rw [← Real.rpow_natCast, ← Real.rpow_mul hq]
  norm_num
  field_simp

/-- A datum of `eq:data` is `C¹` (`f_in = W b²`, `b = (f_in/W)^{1/2} ∈ C¹`). -/
theorem IsLongDatum.contDiff_fin (h : IsLongDatum W n fin) : ContDiff ℝ 1 fin := by
  have hb := (h.holder (1 / 2) (by norm_num) (by norm_num) (1 / 2) (by norm_num)
    (by norm_num)).1
  have e : fin = fun z => W z * ((fin z / W z) ^ (1 / 2 : ℝ)) ^ 2 := funext h.fin_eq_mul_sq
  rw [e]
  exact (h.W_contDiff.of_le (by norm_num)).mul (hb.pow 2)

/-- `f_in ≤ A W` (rev3 L517: `f_in ≲ W`, as `(f_in/W)^{1/2}` is bounded). -/
theorem IsLongDatum.exists_fin_le (h : IsLongDatum W n fin) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z, fin z ≤ A * W z := by
  obtain ⟨-, ⟨C, hC⟩, -⟩ := h.holder (1 / 2) (by norm_num) (by norm_num) (1 / 2) (by norm_num)
    (by norm_num)
  refine ⟨C ^ 2, sq_nonneg _, fun z => ?_⟩
  rw [h.fin_eq_mul_sq z, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (h.W_pos z).le
  have := (hC z).1
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) this 2

/-- `|∇f_in| ≤ C W` (rev3 L517: `f_in + |∇f_in| ≲ W`; product rule on `f_in = W b²`). -/
theorem IsLongDatum.exists_norm_fderiv_fin_le (h : IsLongDatum W n fin) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖fderiv ℝ fin z‖ ≤ C * W z := by
  obtain ⟨hb1, ⟨Cb, hCb⟩, -⟩ := h.holder (1 / 2) (by norm_num) (by norm_num) (1 / 2)
    (by norm_num) (by norm_num)
  obtain ⟨CW, hCW⟩ := h.W_grad
  set b : Phase → ℝ := fun z => (fin z / W z) ^ (1 / 2 : ℝ) with hbdef
  have hCb0 : 0 ≤ Cb := (abs_nonneg _).trans (hCb 0).1
  have hCW0 : 0 ≤ CW := by
    have := (norm_nonneg _).trans (hCW 0)
    exact nonneg_of_mul_nonneg_left this (h.W_pos 0)
  refine ⟨2 * Cb * Cb + Cb * Cb * CW, by positivity, fun z => ?_⟩
  have hbd : DifferentiableAt ℝ b z := (hb1.differentiable (by norm_num)) z
  have hWd : DifferentiableAt ℝ W z := (h.W_contDiff.differentiable (by norm_num)) z
  have hD : HasFDerivAt (fun y => W y * (b y * b y))
      (W z • (b z • fderiv ℝ b z + b z • fderiv ℝ b z) + (b z * b z) • fderiv ℝ W z) z :=
    hWd.hasFDerivAt.mul (hbd.hasFDerivAt.mul hbd.hasFDerivAt)
  have e : fin = fun y => W y * (b y * b y) := funext fun y => by
    rw [h.fin_eq_mul_sq y, sq]
  rw [e, hD.fderiv]
  have hW0 := (h.W_pos z).le
  have hbz : |b z| ≤ Cb := (hCb z).1
  have hdb : ‖fderiv ℝ b z‖ ≤ Cb := (hCb z).2
  calc ‖W z • (b z • fderiv ℝ b z + b z • fderiv ℝ b z) + (b z * b z) • fderiv ℝ W z‖
      ≤ W z * (2 * (|b z| * ‖fderiv ℝ b z‖)) + (|b z| * |b z|) * ‖fderiv ℝ W z‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hW0]
          refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (le_of_eq ?_)) hW0
          rw [norm_smul, Real.norm_eq_abs]; ring
        · rw [norm_smul, Real.norm_eq_abs, abs_mul]
    _ ≤ W z * (2 * (Cb * Cb)) + (Cb * Cb) * (CW * W z) := by
        gcongr
        exact hCW z
    _ = (2 * Cb * Cb + Cb * Cb * CW) * W z := by ring

/-- Slow variation of the weight: `W(z') ≤ e^{C |z' - z|} W(z)` (from `|∇W| ≤ C W`). -/
theorem IsLongDatum.exists_W_le_exp (h : IsLongDatum W n fin) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z z', W z' ≤ Real.exp (C * ‖z' - z‖) * W z := by
  obtain ⟨CW, hCW⟩ := h.W_grad
  have hCW0 : 0 ≤ CW := by
    have := (norm_nonneg _).trans (hCW 0)
    exact nonneg_of_mul_nonneg_left this (h.W_pos 0)
  refine ⟨CW, hCW0, fun z z' => ?_⟩
  have hWd : Differentiable ℝ W := h.W_contDiff.differentiable (by norm_num)
  have hd : ∀ x, HasFDerivAt (fun y => Real.log (W y)) ((W x)⁻¹ • fderiv ℝ W x) x := fun x => by
    have := (hWd x).hasFDerivAt.log (h.W_pos x).ne'
    simpa [smul_eq_mul] using this
  have hb : ∀ x ∈ (Set.univ : Set Phase), ‖fderiv ℝ (fun y => Real.log (W y)) x‖ ≤ CW := by
    intro x _
    rw [(hd x).fderiv, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (h.W_pos x)),
      inv_mul_le_iff₀ (h.W_pos x), mul_comm]
    exact hCW x
  have key := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun x _ => (hd x).differentiableAt) hb convex_univ (Set.mem_univ z) (Set.mem_univ z')
  rw [Real.norm_eq_abs] at key
  have h3 : Real.log (W z') ≤ CW * ‖z' - z‖ + Real.log (W z) := by
    linarith [le_abs_self (Real.log (W z') - Real.log (W z))]
  have := Real.exp_le_exp.2 h3
  rwa [Real.exp_add, Real.exp_log (h.W_pos z), Real.exp_log (h.W_pos z')] at this

/-- **The choice of `C` in `eq:g`** (rev3 L548, Q7; B.2.8): for `0 < h ≤ 1`,
`|φ_h ∗ f_in - f_in| ≤ C h W`. On `B_h(z)`, `|f_in(z') - f_in(z)| ≤ h sup_{B_h(z)} |∇f_in|` and
`|∇f_in| ≲ W ≤ e^{C} W(z)` there. -/
theorem IsLongDatum.exists_abs_mollify_sub_le (hfin : IsLongDatum W n fin) {ϕ : Phase → ℝ}
    (hϕc : Continuous ϕ) (hϕ0 : ∀ z, 0 ≤ ϕ z)
    (hϕs : ∀ z : Phase, ϕ z ≠ 0 → ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 < 1) (hϕ1 : ∫ z, ϕ z = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ z,
      |(∫ z', (h ^ 6)⁻¹ * ϕ (h⁻¹ • (z - z')) * fin z') - fin z| ≤ C * h * W z := by
  obtain ⟨CF, hCF0, hCF⟩ := hfin.exists_norm_fderiv_fin_le
  obtain ⟨CW, hCW0, hCW⟩ := hfin.exists_W_le_exp
  have hfd : Differentiable ℝ fin := hfin.contDiff_fin.differentiable (by norm_num)
  refine ⟨CF * Real.exp CW + 1, by positivity, fun h hh hh1 z => ?_⟩
  refine abs_mollify_sub_le hϕc hϕ0 hϕs hϕ1 hfin.integrable hh fun z' hz' => ?_
  have hbd : ∀ y ∈ ball z h, ‖fderiv ℝ fin y‖ ≤ CF * Real.exp CW * W z := by
    intro y hy
    have hy' : ‖y - z‖ ≤ 1 := (le_of_lt (mem_ball_iff_norm.1 hy)).trans hh1
    calc ‖fderiv ℝ fin y‖ ≤ CF * W y := hCF y
      _ ≤ CF * (Real.exp (CW * ‖y - z‖) * W z) := mul_le_mul_of_nonneg_left (hCW z y) hCF0
      _ ≤ CF * (Real.exp CW * W z) := by
          gcongr
          · exact (hfin.W_pos z).le
          · nlinarith
      _ = CF * Real.exp CW * W z := by ring
  have key := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun x _ => hfd x) hbd (convex_ball z h) (mem_ball_self hh) (mem_ball_iff_norm.2 hz')
  rw [Real.norm_eq_abs] at key
  refine key.trans ?_
  have hW0 := (hfin.W_pos z).le
  calc CF * Real.exp CW * W z * ‖z' - z‖ ≤ CF * Real.exp CW * W z * h :=
        mul_le_mul_of_nonneg_left hz'.le (by positivity)
    _ ≤ (CF * Real.exp CW + 1) * h * W z := by nlinarith [mul_nonneg hh.le hW0]

end Datum

/-! ### Regularity and size of the mollification -/

/-- The mollification is nonnegative for a nonnegative function (rev3 `eq:g`; risk L). -/
theorem mollify_nonneg_of_nonneg {ϕ g : Phase → ℝ} (hϕ0 : ∀ z, 0 ≤ ϕ z) (hg : ∀ z, 0 ≤ g z)
    {h : ℝ} (hh : 0 < h) (z : Phase) :
    0 ≤ ∫ z', (h ^ 6)⁻¹ * ϕ (h⁻¹ • (z - z')) * g z' :=
  integral_nonneg fun z' => mul_nonneg (mul_nonneg (by positivity) (hϕ0 _)) (hg z')

/-- The rescaled kernel `k_h(y) = h^{-6} ϕ(y/h)` vanishes off the closed ball `B_h`. -/
theorem kernel_hasCompactSupport {ϕ : Phase → ℝ}
    (hϕs : ∀ z : Phase, ϕ z ≠ 0 → ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 < 1) {h : ℝ} (hh : 0 < h) :
    HasCompactSupport (fun y : Phase => (h ^ 6)⁻¹ * ϕ (h⁻¹ • y)) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Phase) h) fun y hy => ?_
  by_contra h0
  have h1 : ϕ (h⁻¹ • y) ≠ 0 := fun h2 => h0 (by simp [h2])
  have h2 := norm_lt_one_of_sq_add_sq_lt_one (hϕs _ h1)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hh), inv_mul_lt_iff₀ hh, mul_one] at h2
  exact hy (mem_closedBall_zero_iff.2 h2.le)

/-- The mollification is the convolution `g ⋆ k_h` (Mathlib's `convolution` with `L = mul`). -/
theorem mollify_eq_convolution {ϕ g : Phase → ℝ} {h : ℝ} :
    (fun z => ∫ z', (h ^ 6)⁻¹ * ϕ (h⁻¹ • (z - z')) * g z') =
      convolution g (fun y : Phase => (h ^ 6)⁻¹ * ϕ (h⁻¹ • y)) (ContinuousLinearMap.mul ℝ ℝ)
        volume := by
  funext z
  rw [convolution_def]
  congr 1; funext t
  simp only [ContinuousLinearMap.mul_apply']
  ring

/-- The rescaled kernel `k_h(y) = h^{-6} ϕ(y/h)` has mass one. -/
theorem integral_kernel {ϕ : Phase → ℝ} (hϕ1 : ∫ z, ϕ z = 1) {h : ℝ} (hh : 0 < h) :
    ∫ y : Phase, (h ^ 6)⁻¹ * ϕ (h⁻¹ • y) = 1 := by
  have : (volume : Measure Phase).IsAddHaarMeasure :=
    inferInstanceAs (Measure.prod volume volume).IsAddHaarMeasure
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg _ _ hh.le, hϕ1]
  have hd : Module.finrank ℝ Phase = 6 := by simp
  rw [hd, smul_eq_mul, mul_one]
  field_simp

/-- **Smoothness of the mollification** (rev3 `eq:g`; B.2.8): `φ_h ∗ g ∈ C²` for `g`
integrable, as the convolution of the locally integrable `g` with the smooth compactly supported
kernel `k_h` (`HasCompactSupport.contDiff_convolution_right`). -/
theorem contDiff_mollify {ϕ g : Phase → ℝ} (hϕc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ϕ)
    (hϕs : ∀ z : Phase, ϕ z ≠ 0 → ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 < 1) (hg : Integrable g) {h : ℝ}
    (hh : 0 < h) :
    ContDiff ℝ 2 (fun z => ∫ z', (h ^ 6)⁻¹ * ϕ (h⁻¹ • (z - z')) * g z') := by
  rw [mollify_eq_convolution]
  have hK : ContDiff ℝ ((2 : ℕ∞) : WithTop ℕ∞) (fun y : Phase => (h ^ 6)⁻¹ * ϕ (h⁻¹ • y)) :=
    contDiff_const.mul ((hϕc.of_le (by exact_mod_cast le_top)).comp (contDiff_const_smul _))
  exact (kernel_hasCompactSupport hϕs hh).contDiff_convolution_right _ hg.locallyIntegrable hK

/-- **Mass of the mollification** (rev3 `eq:g`; B.2.8): `∫ φ_h ∗ g = ∫ g` for `g` integrable
(`integral_convolution`, Fubini, and `∫ k_h = 1`). -/
theorem integral_mollify {ϕ g : Phase → ℝ} (hϕ1 : ∫ z, ϕ z = 1) (hg : Integrable g) {h : ℝ}
    (hh : 0 < h) :
    ∫ z, (∫ z', (h ^ 6)⁻¹ * ϕ (h⁻¹ • (z - z')) * g z') = ∫ z, g z := by
  have : (volume : Measure Phase).IsAddRightInvariant :=
    inferInstanceAs (Measure.prod volume volume).IsAddRightInvariant
  have hK1 := integral_kernel hϕ1 hh
  have hKi : Integrable (fun y : Phase => (h ^ 6)⁻¹ * ϕ (h⁻¹ • y)) :=
    integrable_of_integral_eq_one hK1
  have e := mollify_eq_convolution (ϕ := ϕ) (g := g) (h := h)
  have := integral_convolution (μ := volume) (ν := volume) (ContinuousLinearMap.mul ℝ ℝ) hg hKi
  rw [← e] at this
  rw [this, hK1]
  simp

section MollifierAux

variable {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ}

/-- Auxiliary lemma for the mollification bounds of `eq:g` (B.2.8): `fderiv_conv_kernel_apply`. -/
theorem fderiv_conv_kernel_apply {k u : Phase → ℝ} (hk : ContDiff ℝ 1 k) (hks : HasCompactSupport k)
    (hu : Continuous u) (z w : Phase) :
    DifferentiableAt ℝ (fun z => ∫ t, k (z - t) * u t) z ∧
    fderiv ℝ (fun z => ∫ t, k (z - t) * u t) z w = ∫ t, fderiv ℝ k (z - t) w * u t := by
  have : (volume : Measure Phase).IsAddHaarMeasure :=
    inferInstanceAs (Measure.prod volume volume).IsAddHaarMeasure
  have h := hks.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hu.locallyIntegrable (μ := volume) hk z
  have e : (fun z => ∫ t, k (z - t) * u t) = convolution u k (ContinuousLinearMap.mul ℝ ℝ) volume := by
    funext z; rw [convolution_def]; congr 1; funext t; simp [mul_comm]
  rw [e]
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv, convolution_precompR_apply _ hu.locallyIntegrable (hks.fderiv ℝ) (hk.continuous_fderiv one_ne_zero)]
  rw [convolution_def]
  congr 1; funext t; simp [mul_comm]

/-- Reflection-translation invariance of Lebesgue measure on `Phase`. -/
theorem integral_comp_sub_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Phase → E)
    (z : Phase) : ∫ t, F (z - t) = ∫ t, F t := by
  have : (volume : Measure Phase).IsAddHaarMeasure :=
    inferInstanceAs (Measure.prod volume volume).IsAddHaarMeasure
  have : (volume : Measure Phase).IsAddRightInvariant :=
    inferInstanceAs (Measure.prod volume volume).IsAddRightInvariant
  have e2 : ∀ t, F (z - t) = (fun y => F ((-1 : ℝ) • y)) (t - z) := fun t => by
    simp only [neg_smul, one_smul]; congr 1; abel
  simp_rw [e2]
  rw [integral_sub_right_eq_self (fun y => F ((-1 : ℝ) • y)) z, Measure.integral_comp_smul]
  have hd : Module.finrank ℝ Phase = 6 := by simp
  rw [hd]
  norm_num

/-- Auxiliary lemma for the mollification bounds of `eq:g` (B.2.8): `integral_fderiv_kernel_eq_zero`. -/
theorem integral_fderiv_kernel_eq_zero {k : Phase → ℝ} (hk : ContDiff ℝ 1 k)
    (hks : HasCompactSupport k) (z w : Phase) :
    ∫ t, fderiv ℝ k (z - t) w = 0 := by
  have h := (fderiv_conv_kernel_apply hk hks (continuous_const (y := (1:ℝ))) z w).2
  have e : (fun z => ∫ t : Phase, k (z - t) * (1:ℝ)) = fun _ => ∫ t, k t := by
    funext z; simp only [mul_one]; exact integral_comp_sub_left k z
  rw [e] at h
  simpa using h.symm

/-- Auxiliary lemma for the mollification bounds of `eq:g` (B.2.8): `fderiv_conv_kernel_eq`. -/
theorem fderiv_conv_kernel_eq {k f : Phase → ℝ} (hk : ContDiff ℝ 1 k) (hks : HasCompactSupport k)
    (hf : ContDiff ℝ 1 f) (z v : Phase) :
    fderiv ℝ (fun z => ∫ t, k (z - t) * f t) z v = ∫ t, k (z - t) * fderiv ℝ f t v := by
  have : (volume : Measure Phase).IsAddHaarMeasure :=
    inferInstanceAs (Measure.prod volume volume).IsAddHaarMeasure
  have h1 := (fderiv_conv_kernel_apply hk hks hf.continuous z v).2
  rw [h1]
  have hF : ∀ t, HasFDerivAt (fun t => k (z - t)) (-(fderiv ℝ k (z - t))) t := fun t => by
    have := ((hk.differentiable one_ne_zero) (z - t)).hasFDerivAt.comp t
      ((hasFDerivAt_id t).const_sub z)
    refine this.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    simp
  have hFd : ∀ t, fderiv ℝ (fun t => k (z - t)) t v = -(fderiv ℝ k (z - t) v) := fun t => by
    rw [(hF t).fderiv]; simp
  have hcs : HasCompactSupport (fun t => k (z - t)) := by
    have := hks.comp_homeomorph ((Homeomorph.subLeft z))
    exact this
  have hcs' : HasCompactSupport (fun t => fderiv ℝ k (z - t) v) :=
    ((hks.fderiv ℝ).comp_homeomorph (Homeomorph.subLeft z)).comp_left
      (g := fun A : Phase →L[ℝ] ℝ => A v) (by simp)
  have hFc : Continuous (fun t => k (z - t)) := hk.continuous.comp (continuous_const.sub continuous_id)
  have hk'c : Continuous (fun t => fderiv ℝ k (z - t) v) :=
    ((hk.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id)).clm_apply continuous_const
  have hf'c : Continuous (fun t => fderiv ℝ f t v) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (𝕜 := ℝ)
    (f := fun t => k (z - t)) (g := f) (v := v) ?_ ?_ ?_ ?_ ?_
  · simp_rw [hFd] at key
    simp only [neg_mul, integral_neg, neg_neg] at key
    exact key.symm
  · simp_rw [hFd]
    exact ((hk'c.neg).mul hf.continuous).integrable_of_hasCompactSupport (μ := volume)
      (hcs'.neg.mul_right (f' := f))
  · exact (hFc.mul hf'c).integrable_of_hasCompactSupport (μ := volume) (hcs.mul_right)
  · exact (hFc.mul hf.continuous).integrable_of_hasCompactSupport (μ := volume) (hcs.mul_right)
  · intro x _
    exact (hF x).differentiableAt
  · intro x _
    exact hf.differentiable one_ne_zero x

/-- Compact support of `ϕ` from vanishing off the unit ball. -/
theorem hasCompactSupport_of_ball_support {ϕ : Phase → ℝ}
    (hϕs : ∀ z : Phase, ϕ z ≠ 0 → ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 < 1) : HasCompactSupport ϕ :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Phase) 1) fun y hy => by
      by_contra h0
      exact hy (mem_closedBall_zero_iff.2 (norm_lt_one_of_sq_add_sq_lt_one (hϕs y h0)).le)

/-- Auxiliary lemma for the mollification bounds of `eq:g` (B.2.8): `fderiv_kernel_eq`. -/
theorem fderiv_kernel_eq {ϕ : Phase → ℝ} (hϕc : ContDiff ℝ 1 ϕ) {h : ℝ} (_hh : 0 < h) (y : Phase) :
    fderiv ℝ (fun y => (h ^ 6)⁻¹ * ϕ (h⁻¹ • y)) y =
      ((h ^ 6)⁻¹ * h⁻¹) • (fderiv ℝ ϕ (h⁻¹ • y)) := by
  have h1 : HasFDerivAt (fun y : Phase => ϕ (h⁻¹ • y))
      ((fderiv ℝ ϕ (h⁻¹ • y)).comp (h⁻¹ • ContinuousLinearMap.id ℝ Phase)) y :=
    ((hϕc.differentiable one_ne_zero) (h⁻¹ • y)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).const_smul h⁻¹)
  rw [(h1.const_mul ((h ^ 6)⁻¹)).fderiv]
  refine ContinuousLinearMap.ext fun w => ?_
  simp
  ring

/-- Auxiliary lemma for the mollification bounds of `eq:g` (B.2.8): `integral_norm_fderiv_kernel_le`. -/
theorem integral_norm_fderiv_kernel_le {ϕ : Phase → ℝ} (hϕc : ContDiff ℝ 1 ϕ)
    (hϕcs : HasCompactSupport ϕ) {h : ℝ} (hh : 0 < h) (z : Phase) :
    Integrable (fun t => ‖fderiv ℝ (fun y => (h ^ 6)⁻¹ * ϕ (h⁻¹ • y)) (z - t)‖) ∧
    ∫ t, ‖fderiv ℝ (fun y => (h ^ 6)⁻¹ * ϕ (h⁻¹ • y)) (z - t)‖ ≤
      h⁻¹ * ∫ y, ‖fderiv ℝ ϕ y‖ := by
  have : (volume : Measure Phase).IsAddHaarMeasure :=
    inferInstanceAs (Measure.prod volume volume).IsAddHaarMeasure
  have e : ∀ t, ‖fderiv ℝ (fun y => (h ^ 6)⁻¹ * ϕ (h⁻¹ • y)) (z - t)‖ =
      ((h ^ 6)⁻¹ * h⁻¹) * ‖fderiv ℝ ϕ (h⁻¹ • (z - t))‖ := fun t => by
    rw [fderiv_kernel_eq hϕc hh, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  simp_rw [e]
  have hc : Continuous (fun y => ‖fderiv ℝ ϕ y‖) := (hϕc.continuous_fderiv one_ne_zero).norm
  have hcs : HasCompactSupport (fun y => ‖fderiv ℝ ϕ y‖) := (hϕcs.fderiv ℝ).norm
  have hi : Integrable (fun y : Phase => ‖fderiv ℝ ϕ y‖) := hc.integrable_of_hasCompactSupport hcs
  have hi3 : Integrable (fun t : Phase => ‖fderiv ℝ ϕ (h⁻¹ • (z - t))‖) := by
    refine Continuous.integrable_of_hasCompactSupport (μ := volume)
      (hc.comp (by fun_prop)) ?_
    exact hcs.comp_homeomorph ((Homeomorph.subLeft z).trans
      (Homeomorph.smulOfNeZero (h⁻¹) (inv_ne_zero hh.ne')))
  refine ⟨hi3.const_mul _, ?_⟩
  rw [integral_const_mul, integral_comp_sub_left (fun y => ‖fderiv ℝ ϕ (h⁻¹ • y)‖) z,
    Measure.integral_comp_smul volume (fun y => ‖fderiv ℝ ϕ y‖) h⁻¹]
  have hd : Module.finrank ℝ Phase = 6 := by simp
  rw [hd, smul_eq_mul]
  apply le_of_eq
  rw [inv_pow, inv_inv, abs_of_pos (by positivity)]
  field_simp


/-- Auxiliary lemma for the mollification bounds of `eq:g` (B.2.8): `IsLongDatum.ratio_nonneg`. -/
theorem IsLongDatum.ratio_nonneg (h : IsLongDatum W n fin) (z : Phase) : 0 ≤ fin z / W z :=
  div_nonneg (h.nonneg z) (h.W_pos z).le

/-- Auxiliary lemma for the mollification bounds of `eq:g` (B.2.8): `IsLongDatum.hasFDerivAt_ratio`. -/
theorem IsLongDatum.hasFDerivAt_ratio (h : IsLongDatum W n fin) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) (z : Phase) :
    HasFDerivAt (fun z => fin z / W z)
      (s⁻¹ • ((fin z / W z) ^ (1 - s) • fderiv ℝ (fun z => (fin z / W z) ^ s) z)) z := by
  have hb := (h.holder s hs0 hs1 (1 / 2) (by norm_num) (by norm_num)).1
  have hbd : DifferentiableAt ℝ (fun z => (fin z / W z) ^ s) z := hb.differentiable one_ne_zero z
  have e : (fun z => fin z / W z) = fun z => ((fin z / W z) ^ s) ^ (1 / s) := funext fun y => by
    rw [← Real.rpow_mul (h.ratio_nonneg y)]
    rw [mul_one_div_cancel hs0.ne', Real.rpow_one]
  have hp : (1 : ℝ) ≤ 1 / s := by rw [le_div_iff₀ hs0]; linarith
  have := (Real.hasDerivAt_rpow_const (x := (fin z / W z) ^ s) (p := 1 / s) (Or.inr hp)).comp_hasFDerivAt z hbd.hasFDerivAt
  rw [e]
  have h1 : ((fin z / W z) ^ s) ^ (1 / s - 1) = (fin z / W z) ^ (1 - s) := by
    rw [← Real.rpow_mul (h.ratio_nonneg z)]
    congr 1
    field_simp
  rw [h1, one_div, mul_smul] at this
  simpa [one_div, Function.comp_def] using this

/-- Auxiliary lemma for the mollification bounds of `eq:g` (B.2.8): `rpow_le_mul_rpow_of_le`. -/
theorem rpow_le_mul_rpow_of_le {a A s t : ℝ} (ha : 0 ≤ a) (haA : a ≤ A) (hs : 0 ≤ s)
    (ht : 0 < s + t) : a ^ (s + t) ≤ A ^ s * a ^ t := by
  rw [Real.rpow_add' ha ht.ne']
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha haA hs) (Real.rpow_nonneg ha _)

/-- Auxiliary lemma for the mollification bounds of `eq:g` (B.2.8): `IsLongDatum.exists_ratio_le`. -/
theorem IsLongDatum.exists_ratio_le (h : IsLongDatum W n fin) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z, fin z / W z ≤ A := by
  obtain ⟨A, hA0, hA⟩ := h.exists_fin_le
  exact ⟨A, hA0, fun z => by rw [div_le_iff₀ (h.W_pos z)]; exact hA z⟩

/-- Gradient of the ratio: `|∇a| ≲ a^{1-2s}` and `a` Lipschitz, for `0 < s < 1/2`. -/
theorem IsLongDatum.exists_norm_fderiv_ratio_le (h : IsLongDatum W n fin) {s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖fderiv ℝ (fun z => fin z / W z) z‖ ≤ C * (fin z / W z) ^ (1 - 2 * s) := by
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨A, hA0, hA⟩ := h.exists_ratio_le
  obtain ⟨-, ⟨Cb, hCb⟩, -⟩ := h.holder s hs0 (by linarith) (1 / 2) (by norm_num) (by norm_num)
  have hCb0 : 0 ≤ Cb := (norm_nonneg _).trans (hCb 0).2
  refine ⟨s⁻¹ * (A ^ s * Cb), by positivity, fun z => ?_⟩
  rw [(h.hasFDerivAt_ratio hs0 (by linarith) z).fderiv, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs0), abs_of_nonneg (Real.rpow_nonneg (h.ratio_nonneg z) _)]
  have h1 := rpow_le_mul_rpow_of_le (h.ratio_nonneg z) (hA z) hs0.le
    (t := 1 - 2 * s) (by linarith) 
  have h2 : (fin z / W z) ^ (1 - s) ≤ A ^ s * (fin z / W z) ^ (1 - 2 * s) := by
    have e : s + (1 - 2 * s) = 1 - s := by ring
    rw [e] at h1; exact h1
  have h3 := (hCb z).2
  calc s⁻¹ * ((fin z / W z) ^ (1 - s) * ‖fderiv ℝ (fun z => (fin z / W z) ^ s) z‖)
      ≤ s⁻¹ * ((A ^ s * (fin z / W z) ^ (1 - 2 * s)) * Cb) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h2 h3 (norm_nonneg _)
          (mul_nonneg (by positivity) (Real.rpow_nonneg (h.ratio_nonneg z) _))) (inv_nonneg.2 hs0.le)
    _ = _ := by ring

/-- Auxiliary lemma for the mollification bounds of `eq:g` (B.2.8): `IsLongDatum.exists_lipschitz_ratio`. -/
theorem IsLongDatum.exists_lipschitz_ratio (h : IsLongDatum W n fin) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z t, |fin t / W t - fin z / W z| ≤ L * ‖t - z‖ := by
  obtain ⟨C, hC0, hC⟩ := h.exists_norm_fderiv_ratio_le (s := 1 / 4) (by norm_num)
  obtain ⟨A, hA0, hA⟩ := h.exists_ratio_le
  refine ⟨C * A ^ (1 - 2 * (1 / 4 : ℝ)), by positivity, fun z t => ?_⟩
  have hd : ∀ x, HasFDerivAt (fun z => fin z / W z) (fderiv ℝ (fun z => fin z / W z) x) x :=
    fun x => ((h.hasFDerivAt_ratio (s := 1 / 4) (by norm_num) (by norm_num) x).differentiableAt).hasFDerivAt
  have hb : ∀ x ∈ (Set.univ : Set Phase), ‖fderiv ℝ (fun z => fin z / W z) x‖ ≤
      C * A ^ (1 - 2 * (1 / 4 : ℝ)) := by
    intro x _
    refine (hC x).trans ?_
    gcongr
    · exact h.ratio_nonneg x
    · exact hA x
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun x _ => (hd x).differentiableAt) hb convex_univ (Set.mem_univ z) (Set.mem_univ t)
  rw [Real.norm_eq_abs] at this
  linarith

/-- Auxiliary lemma for the mollification bounds of `eq:g` (B.2.8): `abs_rpow_sub_rpow_le`. -/
theorem abs_rpow_sub_rpow_le {p : ℝ} (hp : 1 ≤ p) {x y M : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxM : x ≤ M) (hyM : y ≤ M) : |x ^ p - y ^ p| ≤ p * M ^ (p - 1) * |x - y| := by
  have hM : 0 ≤ M := hx.trans hxM
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := fun t : ℝ => t ^ p) (f' := fun t => p * t ^ (p - 1)) (s := Set.Icc 0 M)
    (C := p * M ^ (p - 1))
    (fun t ht => (Real.hasDerivAt_rpow_const (Or.inr hp)).hasDerivWithinAt)
    (fun t ht => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg ht.1 _))]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1 ht.2 (by linarith)) (by linarith))
    (convex_Icc 0 M) (x := y) (y := x) ⟨hy, hyM⟩ ⟨hx, hxM⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at key
  exact key

/-- Auxiliary lemma for the mollification bounds of `eq:g` (B.2.8): `pow_le_rpow_of_le_one`. -/
theorem pow_le_rpow_of_le_one {r : ℝ} {α : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hα : α ≤ 1) :
    r ≤ r ^ α := by
  rcases hr0.eq_or_lt with rfl | hpos
  · by_cases hα0 : α = 0
    · simp [hα0]
    · simp [Real.zero_rpow hα0]
  · calc r = r ^ (1 : ℝ) := (Real.rpow_one r).symm
      _ ≤ r ^ α := Real.rpow_le_rpow_of_exponent_ge hpos hr1 hα

/-- Auxiliary lemma for the mollification bounds of `eq:g` (B.2.8): `IsLongDatum.exists_holder_fderiv_ratio`. -/
theorem IsLongDatum.exists_holder_fderiv_ratio (h : IsLongDatum W n fin) {s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) (1 / 2)) {α : NNReal} (hα0 : 0 < α) (hα1 : (α : ℝ) < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z t : Phase, ‖t - z‖ ≤ 1 →
      ‖fderiv ℝ (fun z => fin z / W z) t - fderiv ℝ (fun z => fin z / W z) z‖ ≤
        C * (fin z / W z + ‖t - z‖) ^ (1 - 2 * s) * ‖t - z‖ ^ (α : ℝ) := by
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨A, hA0, hA⟩ := h.exists_ratio_le
  obtain ⟨L, hL0, hL⟩ := h.exists_lipschitz_ratio
  obtain ⟨hb1, ⟨Cb, hCb⟩, ⟨Hb, hHb⟩⟩ := h.holder s hs0 (by linarith) α hα0 hα1
  have hCb0 : 0 ≤ Cb := (norm_nonneg _).trans (hCb 0).2
  set b : Phase → ℝ := fun z => (fin z / W z) ^ s with hbdef
  have hbL : ∀ z t, |b t - b z| ≤ Cb * ‖t - z‖ := by
    have hbd : ∀ x ∈ (Set.univ : Set Phase), ‖fderiv ℝ b x‖ ≤ Cb := fun x _ => (hCb x).2
    intro z t
    have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun x _ => (hb1.differentiable one_ne_zero) x) hbd convex_univ (Set.mem_univ z)
      (Set.mem_univ t)
    rw [Real.norm_eq_abs] at this
    linarith
  set K : ℝ := max 1 L with hK
  have hK1 : 1 ≤ K := le_max_left _ _
  set p : ℝ := (1 - s) / s with hp
  have hp1 : 1 ≤ p := by rw [hp, le_div_iff₀ hs0]; linarith
  have hbp : ∀ x : ℝ, 0 ≤ x → (x ^ s) ^ p = x ^ (1 - s) := fun x hx => by
    rw [← Real.rpow_mul hx, hp, mul_div_cancel₀ _ hs0.ne']
  have hexp : s * (p - 1) = 1 - 2 * s := by rw [hp]; field_simp; ring
  refine ⟨s⁻¹ * (p * K ^ (1 - 2 * s) * Cb * Cb + A ^ s * Hb), by positivity, fun z t hr => ?_⟩
  set r := ‖t - z‖ with hr_def
  have hr0 : 0 ≤ r := norm_nonneg _
  have hD : ∀ x, fderiv ℝ (fun z => fin z / W z) x =
      s⁻¹ • ((b x) ^ p • fderiv ℝ b x) := fun x => by
    rw [(h.hasFDerivAt_ratio hs0 (by linarith) x).fderiv, hbdef]
    simp only []
    rw [hbp _ (h.ratio_nonneg x)]
  rw [hD t, hD z, ← smul_sub s⁻¹ ((b t) ^ p • fderiv ℝ b t) ((b z) ^ p • fderiv ℝ b z)]
  have hsplit : (b t) ^ p • fderiv ℝ b t - (b z) ^ p • fderiv ℝ b z =
      ((b t) ^ p - (b z) ^ p) • fderiv ℝ b t + (b z) ^ p • (fderiv ℝ b t - fderiv ℝ b z) := by
    refine ContinuousLinearMap.ext fun w => ?_
    simp
    ring
  rw [hsplit, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs0)]
  set az := fin z / W z with haz
  have haz0 : 0 ≤ az := h.ratio_nonneg z
  have hK0 : 0 ≤ K := by linarith
  have hat : fin t / W t ≤ az + K * r := by
    have := hL z t
    rw [abs_le] at this
    have : L * r ≤ K * r := mul_le_mul_of_nonneg_right (le_max_right _ _) hr0
    nlinarith [(abs_le.1 (hL z t)).2]
  have hM : (az + K * r) ^ (1 - 2 * s) ≤ K ^ (1 - 2 * s) * (az + r) ^ (1 - 2 * s) := by
    rw [← Real.mul_rpow (by linarith) (by positivity)]
    apply Real.rpow_le_rpow (by positivity) _ (by linarith)
    nlinarith [h.ratio_nonneg z]
  -- term 1
  have hbt : b t ≤ (az + K * r) ^ s := Real.rpow_le_rpow (h.ratio_nonneg t) hat hs0.le
  have hbz : b z ≤ (az + K * r) ^ s := Real.rpow_le_rpow (h.ratio_nonneg z)
    (by nlinarith) hs0.le
  have hT1 := abs_rpow_sub_rpow_le hp1 (Real.rpow_nonneg (h.ratio_nonneg t) s)
    (Real.rpow_nonneg (h.ratio_nonneg z) s) hbt hbz
  have hMp : ((az + K * r) ^ s) ^ (p - 1) = (az + K * r) ^ (1 - 2 * s) := by
    rw [← Real.rpow_mul (by nlinarith [h.ratio_nonneg z]), hexp]
  rw [hMp] at hT1
  have hrα : r ≤ r ^ (α : ℝ) := pow_le_rpow_of_le_one hr0 hr (hα1.le)
  have hS : 0 ≤ (az + r) ^ (1 - 2 * s) := Real.rpow_nonneg (by linarith [h.ratio_nonneg z]) _
  have hT1' : |b t ^ p - b z ^ p| ≤ p * K ^ (1 - 2 * s) * (az + r) ^ (1 - 2 * s) * (Cb * r) := by
    refine hT1.trans ?_
    have := hbL z t
    calc p * (az + K * r) ^ (1 - 2 * s) * |b t - b z|
        ≤ p * (K ^ (1 - 2 * s) * (az + r) ^ (1 - 2 * s)) * (Cb * r) := by
          gcongr
      _ = _ := by ring
  have hbz2 : b z ^ p ≤ A ^ s * (az + r) ^ (1 - 2 * s) := by
    rw [hbdef]; simp only []
    rw [hbp _ (h.ratio_nonneg z)]
    have h1 := rpow_le_mul_rpow_of_le (h.ratio_nonneg z) (hA z) hs0.le (t := 1 - 2 * s)
      (by linarith)
    have e : s + (1 - 2 * s) = 1 - s := by ring
    rw [e] at h1
    refine h1.trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow haz0 (by linarith) (by linarith))
      (by positivity)
  have hH : ‖fderiv ℝ b t - fderiv ℝ b z‖ ≤ Hb * r ^ (α : ℝ) := by
    have := hHb.dist_le t z
    rw [dist_eq_norm, dist_eq_norm] at this
    exact this
  calc s⁻¹ * ‖((b t) ^ p - (b z) ^ p) • fderiv ℝ b t + (b z) ^ p • (fderiv ℝ b t - fderiv ℝ b z)‖
      ≤ s⁻¹ * (|b t ^ p - b z ^ p| * Cb + b z ^ p * (Hb * r ^ (α : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (inv_nonneg.2 hs0.le)
        · rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hCb t).2 (abs_nonneg _)
        · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.rpow_nonneg (h.ratio_nonneg z) _) _)]
          exact mul_le_mul_of_nonneg_left hH (Real.rpow_nonneg (Real.rpow_nonneg (h.ratio_nonneg z) _) _)
    _ ≤ s⁻¹ * (p * K ^ (1 - 2 * s) * (az + r) ^ (1 - 2 * s) * (Cb * r) * Cb +
          A ^ s * (az + r) ^ (1 - 2 * s) * (Hb * r ^ (α : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (inv_nonneg.2 hs0.le)
        · exact mul_le_mul_of_nonneg_right hT1' hCb0
        · exact mul_le_mul_of_nonneg_right hbz2 (by positivity)
    _ ≤ _ := by
        have e1 : p * K ^ (1 - 2 * s) * (az + r) ^ (1 - 2 * s) * (Cb * r) * Cb ≤
            p * K ^ (1 - 2 * s) * (az + r) ^ (1 - 2 * s) * (Cb * r ^ (α : ℝ)) * Cb := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hrα hCb0) (by positivity)) hCb0
        have e2 : s⁻¹ * (p * K ^ (1 - 2 * s) * Cb * Cb + A ^ s * (Hb : ℝ)) *
            (az + r) ^ (1 - 2 * s) * r ^ (α : ℝ) =
            s⁻¹ * (p * K ^ (1 - 2 * s) * (az + r) ^ (1 - 2 * s) * (Cb * r ^ (α : ℝ)) * Cb +
              A ^ s * (az + r) ^ (1 - 2 * s) * (Hb * r ^ (α : ℝ))) := by ring
        rw [e2]
        exact mul_le_mul_of_nonneg_left (add_le_add e1 le_rfl) (inv_nonneg.2 hs0.le)

/-- Auxiliary lemma for the mollification bounds of `eq:g` (B.2.8): `IsLongDatum.fderiv_fin_eq`. -/
theorem IsLongDatum.fderiv_fin_eq (h : IsLongDatum W n fin) (z : Phase) :
    fderiv ℝ fin z = (fin z / W z) • fderiv ℝ W z + W z • fderiv ℝ (fun z => fin z / W z) z := by
  have hWd : DifferentiableAt ℝ W z := (h.W_contDiff.differentiable (by norm_num)) z
  have hAd : DifferentiableAt ℝ (fun z => fin z / W z) z :=
    (h.hasFDerivAt_ratio (s := 1 / 2) (by norm_num) (by norm_num) z).differentiableAt
  have e : fin = fun y => W y * (fin y / W y) := funext fun y => by
    field_simp [(h.W_pos y).ne']
  have := hWd.hasFDerivAt.mul hAd.hasFDerivAt
  have e2 : fderiv ℝ fin z = fderiv ℝ (fun y => W y * (fin y / W y)) z :=
    congrArg (fun f => fderiv ℝ f z) e
  rw [e2]
  exact (this.fderiv).trans (add_comm _ _)

/-- Auxiliary lemma for the mollification bounds of `eq:g` (B.2.8): `IsLongDatum.exists_norm_fderiv_fderiv_W_le`. -/
theorem IsLongDatum.exists_norm_fderiv_fderiv_W_le (h : IsLongDatum W n fin) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖fderiv ℝ (fderiv ℝ W) z‖ ≤ C * W z := by
  obtain ⟨C, hC⟩ := h.W_hess
  refine ⟨max C 0, le_max_right _ _, fun z => ?_⟩
  have e : ‖fderiv ℝ (fderiv ℝ W) z‖ = ‖iteratedFDeriv ℝ 2 W z‖ := by
    rw [← norm_iteratedFDeriv_fderiv]
    simp
  rw [e]
  exact (hC z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (h.W_pos z).le)

/-- Auxiliary lemma for the mollification bounds of `eq:g` (B.2.8): `IsLongDatum.exists_ball_bounds`. -/
theorem IsLongDatum.exists_ball_bounds (h : IsLongDatum W n fin) {s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) (1 / 2)) {α : NNReal} (hα0 : 0 < α) (hα1 : (α : ℝ) < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∀ z t : Phase, ‖t - z‖ ≤ ρ →
      ‖fderiv ℝ fin t‖ ≤ C * W z * (fin z / W z + ρ) ^ (1 - 2 * s) ∧
      ‖fderiv ℝ fin t - fderiv ℝ fin z‖ ≤
        C * W z * (fin z / W z + ρ) ^ (1 - 2 * s) * ρ ^ (α : ℝ) := by
  have hs' := hs
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨A, hA0, hA⟩ := h.exists_ratio_le
  obtain ⟨L, hL0, hL⟩ := h.exists_lipschitz_ratio
  obtain ⟨Ca, hCa0, hCa⟩ := h.exists_norm_fderiv_ratio_le hs'
  obtain ⟨C5, hC50, hC5⟩ := h.exists_holder_fderiv_ratio hs' hα0 hα1
  obtain ⟨CW1, hCW1⟩ := h.W_grad
  obtain ⟨CW2, hCW20, hCW2⟩ := h.exists_norm_fderiv_fderiv_W_le
  obtain ⟨CE, hCE0, hCE⟩ := h.exists_W_le_exp
  have hCW10 : 0 ≤ CW1 := by
    have := (norm_nonneg _).trans (hCW1 0)
    exact nonneg_of_mul_nonneg_left this (h.W_pos 0)
  set e : ℝ := 1 - 2 * s with he
  have he0 : 0 < e := by rw [he]; linarith
  set K : ℝ := max 1 L with hK
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK0 : 0 ≤ K := by linarith
  set eW : ℝ := Real.exp CE with heW
  have heW1 : 1 ≤ eW := Real.one_le_exp hCE0
  set G1 : ℝ := CW1 * eW with hG1
  set G2 : ℝ := CW2 * eW with hG2
  have hG1p : 0 ≤ G1 := by positivity
  have hG2p : 0 ≤ G2 := by positivity
  have hKe : 0 ≤ K ^ e := Real.rpow_nonneg hK0 _
  have hA2 : 0 ≤ A ^ (2 * s) := Real.rpow_nonneg hA0 _
  refine ⟨K ^ e * (A ^ (2 * s) * G1 + eW * Ca) +
    K ^ e * (Ca * G1 + A ^ (2 * s) * G2 + G1 * Ca + C5), by positivity,
    fun ρ hρ hρ1 z t ht => ?_⟩
  set az : ℝ := fin z / W z with haz
  have haz0 : 0 ≤ az := h.ratio_nonneg z
  have hWz := (h.W_pos z).le
  set Q : ℝ := (az + ρ) ^ e with hQ
  have hQ0 : 0 ≤ Q := Real.rpow_nonneg (by linarith) _
  set r : ℝ := ‖t - z‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hrρ : r ≤ ρ := ht
  have hat : ∀ x, ‖x - z‖ ≤ ρ → fin x / W x ≤ K * (az + ρ) := by
    intro x hx
    have h1 := (abs_le.1 (hL z x)).2
    have : L * ‖x - z‖ ≤ K * ρ := mul_le_mul (le_max_right _ _) hx (norm_nonneg _) hK0
    nlinarith
  have hax : ∀ x, ‖x - z‖ ≤ ρ → (fin x / W x) ^ e ≤ K ^ e * Q := by
    intro x hx
    rw [hQ, ← Real.mul_rpow hK0 (by linarith)]
    exact Real.rpow_le_rpow (h.ratio_nonneg x) (hat x hx) he0.le
  have hax1 : ∀ x, ‖x - z‖ ≤ ρ → fin x / W x ≤ A ^ (2 * s) * (K ^ e * Q) := by
    intro x hx
    have h1 := rpow_le_mul_rpow_of_le (h.ratio_nonneg x) (hA x) (by linarith : 0 ≤ 2 * s)
      (t := e) (by rw [he]; linarith)
    have e1 : 2 * s + e = 1 := by rw [he]; ring
    rw [e1, Real.rpow_one] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hax x hx) hA2)
  have hWx : ∀ x, ‖x - z‖ ≤ ρ → W x ≤ eW * W z := by
    intro x hx
    refine (hCE z x).trans (mul_le_mul_of_nonneg_right ?_ hWz)
    exact Real.exp_le_exp.2 (by nlinarith [norm_nonneg (x - z)])
  have hgW : ∀ x, ‖x - z‖ ≤ ρ → ‖fderiv ℝ W x‖ ≤ G1 * W z := by
    intro x hx
    exact (hCW1 x).trans (by rw [hG1, mul_assoc]; exact mul_le_mul_of_nonneg_left (hWx x hx) hCW10)
  have hgW2 : ∀ x, ‖x - z‖ ≤ ρ → ‖fderiv ℝ (fderiv ℝ W) x‖ ≤ G2 * W z := by
    intro x hx
    exact (hCW2 x).trans (by rw [hG2, mul_assoc]; exact mul_le_mul_of_nonneg_left (hWx x hx) hCW20)
  have hga : ∀ x, ‖x - z‖ ≤ ρ → ‖fderiv ℝ (fun z => fin z / W z) x‖ ≤ Ca * (K ^ e * Q) := by
    intro x hx
    exact (hCa x).trans (mul_le_mul_of_nonneg_left (hax x hx) hCa0)
  have hmem : ∀ x, ‖x - z‖ ≤ ρ ↔ x ∈ closedBall z ρ := fun x => by
    rw [mem_closedBall_iff_norm]
  have hz : z ∈ closedBall z ρ := mem_closedBall_self hρ.le
  have ht' : t ∈ closedBall z ρ := (hmem t).1 ht
  have hWd : Differentiable ℝ W := h.W_contDiff.differentiable (by norm_num)
  have hdW : ‖W t - W z‖ ≤ G1 * W z * r := by
    have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := W) (s := closedBall z ρ)
      (fun x _ => hWd x) (fun x hx => hgW x ((hmem x).2 hx)) (convex_closedBall z ρ) hz ht'
    exact this
  have hdW2 : ‖fderiv ℝ W t - fderiv ℝ W z‖ ≤ G2 * W z * r := by
    have hd2 : Differentiable ℝ (fderiv ℝ W) :=
      (h.W_contDiff.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
    have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ W)
      (s := closedBall z ρ)
      (fun x _ => hd2 x) (fun x hx => hgW2 x ((hmem x).2 hx)) (convex_closedBall z ρ) hz ht'
    exact this
  have hda : |fin t / W t - fin z / W z| ≤ Ca * (K ^ e * Q) * r := by
    have hd : Differentiable ℝ (fun z => fin z / W z) := fun x =>
      (h.hasFDerivAt_ratio (s := 1 / 2) (by norm_num) (by norm_num) x).differentiableAt
    have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fun z => fin z / W z)
      (s := closedBall z ρ)
      (fun x _ => hd x) (fun x hx => hga x ((hmem x).2 hx)) (convex_closedBall z ρ) hz ht'
    rw [Real.norm_eq_abs] at this
    exact this
  have hrα : r ≤ ρ ^ (α : ℝ) := hrρ.trans (pow_le_rpow_of_le_one hρ.le hρ1 hα1.le)
  have hgt := hga t ht
  have hgWt := hgW t ht
  have hat1 := hax1 t ht
  have hWt := hWx t ht
  have hKe1 : 1 ≤ K ^ e := Real.one_le_rpow hK1 he0.le
  have hat0 : 0 ≤ fin t / W t := h.ratio_nonneg t
  have hWQ : 0 ≤ W z * Q := mul_nonneg hWz hQ0
  have hρα : 0 ≤ ρ ^ (α : ℝ) := Real.rpow_nonneg hρ.le _
  have hQ' : (az + r) ^ e ≤ Q := Real.rpow_le_rpow (by linarith) (by linarith) he0.le
  have hrα' : r ^ (α : ℝ) ≤ ρ ^ (α : ℝ) := Real.rpow_le_rpow hr0 hrρ (by positivity)
  constructor
  · rw [h.fderiv_fin_eq t]
    calc ‖(fin t / W t) • fderiv ℝ W t + W t • fderiv ℝ (fun z => fin z / W z) t‖
        ≤ (fin t / W t) * ‖fderiv ℝ W t‖ + W t * ‖fderiv ℝ (fun z => fin z / W z) t‖ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hat0]
          · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (h.W_pos t).le]
      _ ≤ (A ^ (2 * s) * (K ^ e * Q)) * (G1 * W z) + (eW * W z) * (Ca * (K ^ e * Q)) := by
          gcongr
      _ = K ^ e * (A ^ (2 * s) * G1 + eW * Ca) * W z * Q := by ring
      _ ≤ _ := by
          have : 0 ≤ K ^ e * (Ca * G1 + A ^ (2 * s) * G2 + G1 * Ca + C5) := by positivity
          nlinarith [mul_nonneg this hWQ]
  · have hid : fderiv ℝ fin t - fderiv ℝ fin z =
        (fin t / W t - fin z / W z) • fderiv ℝ W t +
        (fin z / W z) • (fderiv ℝ W t - fderiv ℝ W z) +
        (W t - W z) • fderiv ℝ (fun z => fin z / W z) t +
        W z • (fderiv ℝ (fun z => fin z / W z) t - fderiv ℝ (fun z => fin z / W z) z) := by
      rw [h.fderiv_fin_eq t, h.fderiv_fin_eq z]
      refine ContinuousLinearMap.ext fun w => ?_
      simp
      ring
    have hH := hC5 z t (ht.trans hρ1)
    rw [hid]
    have n1 : ‖(fin t / W t - fin z / W z) • fderiv ℝ W t‖ ≤
        (Ca * (K ^ e * Q) * ρ ^ (α : ℝ)) * (G1 * W z) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul ((hda.trans (mul_le_mul_of_nonneg_left hrα (by positivity)))) (hgWt)
        (norm_nonneg _) (by positivity)
    have n2 : ‖(fin z / W z) • (fderiv ℝ W t - fderiv ℝ W z)‖ ≤
        (A ^ (2 * s) * (K ^ e * Q)) * (G2 * W z * ρ ^ (α : ℝ)) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg haz0]
      exact mul_le_mul (hax1 z (by simp; exact hρ.le)) (hdW2.trans (mul_le_mul_of_nonneg_left hrα
        (by positivity))) (norm_nonneg _) (by positivity)
    have n3 : ‖(W t - W z) • fderiv ℝ (fun z => fin z / W z) t‖ ≤
        (G1 * W z * ρ ^ (α : ℝ)) * (Ca * (K ^ e * Q)) := by
      rw [norm_smul]
      exact mul_le_mul (hdW.trans (mul_le_mul_of_nonneg_left hrα (by positivity))) hgt
        (norm_nonneg _) (by positivity)
    have n4 : ‖W z • (fderiv ℝ (fun z => fin z / W z) t - fderiv ℝ (fun z => fin z / W z) z)‖ ≤
        W z * (C5 * Q * ρ ^ (α : ℝ)) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hWz]
      have h4 : C5 * (az + r) ^ e * r ^ (α : ℝ) ≤ C5 * Q * ρ ^ (α : ℝ) := by gcongr
      exact mul_le_mul_of_nonneg_left (hH.trans h4) hWz
    calc _ ≤ ‖(fin t / W t - fin z / W z) • fderiv ℝ W t‖ +
          ‖(fin z / W z) • (fderiv ℝ W t - fderiv ℝ W z)‖ +
          ‖(W t - W z) • fderiv ℝ (fun z => fin z / W z) t‖ +
          ‖W z • (fderiv ℝ (fun z => fin z / W z) t - fderiv ℝ (fun z => fin z / W z) z)‖ :=
          norm_add₄_le
      _ ≤ (Ca * (K ^ e * Q) * ρ ^ (α : ℝ)) * (G1 * W z) +
              (A ^ (2 * s) * (K ^ e * Q)) * (G2 * W z * ρ ^ (α : ℝ)) +
              (G1 * W z * ρ ^ (α : ℝ)) * (Ca * (K ^ e * Q)) + W z * (C5 * Q * ρ ^ (α : ℝ)) :=
          add_le_add (add_le_add (add_le_add n1 n2) n3) n4
      _ ≤ (K ^ e * (A ^ (2 * s) * G1 + eW * Ca) +
    K ^ e * (Ca * G1 + A ^ (2 * s) * G2 + G1 * Ca + C5)) * W z * Q * ρ ^ (α : ℝ) := by
          have hP : 0 ≤ W z * Q * ρ ^ (α : ℝ) := mul_nonneg hWQ hρα
          have e1 : (Ca * (K ^ e * Q) * ρ ^ (α : ℝ)) * (G1 * W z) +
              (A ^ (2 * s) * (K ^ e * Q)) * (G2 * W z * ρ ^ (α : ℝ)) +
              (G1 * W z * ρ ^ (α : ℝ)) * (Ca * (K ^ e * Q)) + W z * (C5 * Q * ρ ^ (α : ℝ)) =
              (K ^ e * (Ca * G1 + A ^ (2 * s) * G2 + G1 * Ca) + C5) * (W z * Q * ρ ^ (α : ℝ)) := by
            ring
          have hc : 0 ≤ K ^ e * (A ^ (2 * s) * G1 + eW * Ca) := by positivity
          have hc2 : (K ^ e * (Ca * G1 + A ^ (2 * s) * G2 + G1 * Ca) + C5) ≤
              K ^ e * (Ca * G1 + A ^ (2 * s) * G2 + G1 * Ca + C5) := by
            have h5 := le_mul_of_one_le_left hC50 hKe1
            exact (add_le_add_right h5 _).trans (le_of_eq (mul_add _ _ _).symm)
          rw [e1]
          have := mul_le_mul_of_nonneg_right hc2 hP
          calc _ ≤ K ^ e * (Ca * G1 + A ^ (2 * s) * G2 + G1 * Ca + C5) * (W z * Q * ρ ^ (α : ℝ)) :=
                this
            _ ≤ (K ^ e * (A ^ (2 * s) * G1 + eW * Ca) +
    K ^ e * (Ca * G1 + A ^ (2 * s) * G2 + G1 * Ca + C5)) * (W z * Q * ρ ^ (α : ℝ)) :=
                mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc) hP
            _ = _ := by ring

/-- Auxiliary lemma for the mollification bounds of `eq:g` (B.2.8): `kernel_eq_zero_of_le`. -/
theorem kernel_eq_zero_of_le {ϕ : Phase → ℝ}
    (hϕs : ∀ z : Phase, ϕ z ≠ 0 → ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 < 1) {h : ℝ} (hh : 0 < h) {y : Phase}
    (hy : h ≤ ‖y‖) : (h ^ 6)⁻¹ * ϕ (h⁻¹ • y) = 0 := by
  by_contra h0
  have h1 : ϕ (h⁻¹ • y) ≠ 0 := fun h2 => h0 (by simp [h2])
  have h2 := norm_lt_one_of_sq_add_sq_lt_one (hϕs _ h1)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hh), inv_mul_lt_iff₀ hh, mul_one] at h2
  linarith

/-- Auxiliary lemma for the mollification bounds of `eq:g` (B.2.8): `fderiv_kernel_eq_zero_of_lt`. -/
theorem fderiv_kernel_eq_zero_of_lt {ϕ : Phase → ℝ}
    (hϕs : ∀ z : Phase, ϕ z ≠ 0 → ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 < 1) {h : ℝ} (hh : 0 < h) {y : Phase}
    (hy : h < ‖y‖) : fderiv ℝ (fun y => (h ^ 6)⁻¹ * ϕ (h⁻¹ • y)) y = 0 := by
  have hev : (fun y => (h ^ 6)⁻¹ * ϕ (h⁻¹ • y)) =ᶠ[nhds y] fun _ => (0 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with x hx
    exact kernel_eq_zero_of_le hϕs hh (le_of_lt hx)
  rw [hev.fderiv_eq]; simp

/-- Facts on the shifted kernel. -/
theorem kernel_shift_facts {ϕ : Phase → ℝ} (hϕ0 : ∀ z, 0 ≤ ϕ z)
    (hϕs : ∀ z : Phase, ϕ z ≠ 0 → ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 < 1) (hϕ1 : ∫ z, ϕ z = 1) {h : ℝ}
    (hh : 0 < h) (z : Phase) :
    (∀ t, 0 ≤ (h ^ 6)⁻¹ * ϕ (h⁻¹ • (z - t))) ∧
    (∀ t, (h ^ 6)⁻¹ * ϕ (h⁻¹ • (z - t)) ≠ 0 → ‖t - z‖ < h) ∧
    ∫ t, (h ^ 6)⁻¹ * ϕ (h⁻¹ • (z - t)) = 1 ∧
    Integrable (fun t => (h ^ 6)⁻¹ * ϕ (h⁻¹ • (z - t))) := by
  have hk1 := integral_mollifierKernel hϕ1 hh z
  refine ⟨fun t => mul_nonneg (by positivity) (hϕ0 _), fun t ht => ?_, hk1,
    integrable_of_integral_eq_one hk1⟩
  by_contra hcon
  rw [not_lt] at hcon
  apply ht
  have : h ≤ ‖z - t‖ := by rw [← norm_neg, neg_sub]; exact hcon
  exact kernel_eq_zero_of_le hϕs hh this

/-- Auxiliary lemma for the mollification bounds of `eq:g` (B.2.8): `norm_fderiv_mollify_le`. -/
theorem norm_fderiv_mollify_le {ϕ f : Phase → ℝ} (hϕc : ContDiff ℝ 1 ϕ) (hϕ0 : ∀ z, 0 ≤ ϕ z)
    (hϕs : ∀ z : Phase, ϕ z ≠ 0 → ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 < 1) (hϕ1 : ∫ z, ϕ z = 1)
    (hf : ContDiff ℝ 1 f) {h : ℝ} (hh : 0 < h) (z : Phase) {M : ℝ}
    (hM : ∀ t, ‖t - z‖ ≤ h → ‖fderiv ℝ f t‖ ≤ M) :
    ‖fderiv ℝ (fun z => ∫ z', (h ^ 6)⁻¹ * ϕ (h⁻¹ • (z - z')) * f z') z‖ ≤ M := by
  have hk : ContDiff ℝ 1 (fun y : Phase => (h ^ 6)⁻¹ * ϕ (h⁻¹ • y)) :=
    contDiff_const.mul (hϕc.comp (contDiff_const_smul _))
  have hks := kernel_hasCompactSupport hϕs hh
  obtain ⟨hk0, hksupp, hk1, hki⟩ := kernel_shift_facts hϕ0 hϕs hϕ1 hh z
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z (by simp [hh.le]))
  refine ContinuousLinearMap.opNorm_le_bound _ hM0 fun v => ?_
  have e := fderiv_conv_kernel_eq hk hks hf z v
  change ‖(fderiv ℝ (fun z => ∫ t, (fun y : Phase => (h ^ 6)⁻¹ * ϕ (h⁻¹ • y)) (z - t) * f t) z) v‖ ≤ _
  rw [e]
  calc ‖∫ t, (h ^ 6)⁻¹ * ϕ (h⁻¹ • (z - t)) * fderiv ℝ f t v‖
      ≤ ∫ t, (h ^ 6)⁻¹ * ϕ (h⁻¹ • (z - t)) * (M * ‖v‖) := by
        refine norm_integral_le_of_norm_le (hki.mul_const _) (ae_of_all _ fun t => ?_)
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hk0 t)]
        by_cases h0 : (h ^ 6)⁻¹ * ϕ (h⁻¹ • (z - t)) = 0
        · simp [h0]
        · refine mul_le_mul_of_nonneg_left ?_ (hk0 t)
          exact ((fderiv ℝ f t).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right (hM t (hksupp t h0).le) (norm_nonneg _))
    _ = M * ‖v‖ := by rw [integral_mul_const, hk1, one_mul]

/-- Auxiliary lemma for the mollification bounds of `eq:g` (B.2.8): `norm_hess_mollify_le`. -/
theorem norm_hess_mollify_le {ϕ f : Phase → ℝ} (hϕc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ϕ)
    (_hϕ0 : ∀ z, 0 ≤ ϕ z)
    (hϕs : ∀ z : Phase, ϕ z ≠ 0 → ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 < 1) (_hϕ1 : ∫ z, ϕ z = 1)
    (hf : ContDiff ℝ 1 f) (hfi : Integrable f) {h : ℝ} (hh : 0 < h) (z : Phase) {M : ℝ}
    (hM : ∀ t, ‖t - z‖ ≤ h → ‖fderiv ℝ f t - fderiv ℝ f z‖ ≤ M) :
    ‖iteratedFDeriv ℝ 2 (fun z => ∫ z', (h ^ 6)⁻¹ * ϕ (h⁻¹ • (z - z')) * f z') z‖ ≤
      h⁻¹ * (∫ y, ‖fderiv ℝ ϕ y‖) * M := by
  set k : Phase → ℝ := fun y => (h ^ 6)⁻¹ * ϕ (h⁻¹ • y) with hkdef
  set g : Phase → ℝ := fun z => ∫ z', (h ^ 6)⁻¹ * ϕ (h⁻¹ • (z - z')) * f z' with hg
  have hϕc1 : ContDiff ℝ 1 ϕ := hϕc.of_le (by exact_mod_cast le_top)
  have hk : ContDiff ℝ 1 k := contDiff_const.mul (hϕc1.comp (contDiff_const_smul _))
  have hks := kernel_hasCompactSupport hϕs hh
  have hg2 : ContDiff ℝ 2 g := contDiff_mollify hϕc hϕs hfi hh
  have hDg : DifferentiableAt ℝ (fderiv ℝ g) z :=
    (hg2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z
  have hI := integral_norm_fderiv_kernel_le hϕc1 (hasCompactSupport_of_ball_support hϕs) hh z
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z (by simp [hh.le]))
  have hIϕ : 0 ≤ ∫ y, ‖fderiv ℝ ϕ y‖ := integral_nonneg fun y => norm_nonneg _
  have e : ‖iteratedFDeriv ℝ 2 g z‖ = ‖fderiv ℝ (fderiv ℝ g) z‖ := by
    rw [← norm_iteratedFDeriv_fderiv]
    simp
  rw [e]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hu : Continuous (fun t => fderiv ℝ f t v) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hfun : (fun y => fderiv ℝ g y v) = fun z' => ∫ t, k (z' - t) * fderiv ℝ f t v := by
    funext z'
    exact fderiv_conv_kernel_eq hk hks hf z' v
  have h1 := hDg.hasFDerivAt.clm_apply (hasFDerivAt_const v z)
  have h3 := (fderiv_conv_kernel_apply hk hks hu z w).2
  rw [← hfun, h1.fderiv] at h3
  simp at h3
  rw [h3]
  have h0 := integral_fderiv_kernel_eq_zero hk hks z w
  have e2 : ∫ t, fderiv ℝ k (z - t) w * fderiv ℝ f t v =
      ∫ t, fderiv ℝ k (z - t) w * (fderiv ℝ f t v - fderiv ℝ f z v) := by
    have hcsA : HasCompactSupport (fun t => fderiv ℝ k (z - t) w) :=
      ((hks.fderiv ℝ).comp_homeomorph (Homeomorph.subLeft z)).comp_left
        (g := fun A : Phase →L[ℝ] ℝ => A w) (by simp)
    have hcA : Continuous (fun t => fderiv ℝ k (z - t) w) :=
      ((hk.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id)).clm_apply
        continuous_const
    have iA : Integrable (fun t => fderiv ℝ k (z - t) w) :=
      hcA.integrable_of_hasCompactSupport (μ := volume) hcsA
    have iAu : Integrable (fun t => fderiv ℝ k (z - t) w * fderiv ℝ f t v) :=
      (hcA.mul hu).integrable_of_hasCompactSupport (μ := volume) (hcsA.mul_right)
    simp_rw [mul_sub]
    rw [integral_sub iAu (iA.mul_const _), integral_mul_const, h0, zero_mul, sub_zero]
  rw [e2]
  calc ‖∫ t, fderiv ℝ k (z - t) w * (fderiv ℝ f t v - fderiv ℝ f z v)‖
      ≤ ∫ t, ‖fderiv ℝ k (z - t)‖ * (‖w‖ * (M * ‖v‖)) := by
        refine norm_integral_le_of_norm_le (hI.1.mul_const _) (ae_of_all _ fun t => ?_)
        by_cases h0 : fderiv ℝ k (z - t) = 0
        · simp [h0]
        · have hle : ‖z - t‖ ≤ h := by
            by_contra hcon
            exact h0 (fderiv_kernel_eq_zero_of_lt hϕs hh (not_le.1 hcon))
          have ht : ‖t - z‖ ≤ h := by rw [← norm_neg, neg_sub]; exact hle
          rw [norm_mul]
          have hA : ‖fderiv ℝ k (z - t) w‖ ≤ ‖fderiv ℝ k (z - t)‖ * ‖w‖ :=
            (fderiv ℝ k (z - t)).le_opNorm w
          have hB : ‖fderiv ℝ f t v - fderiv ℝ f z v‖ ≤ M * ‖v‖ := by
            have : fderiv ℝ f t v - fderiv ℝ f z v = (fderiv ℝ f t - fderiv ℝ f z) v := by simp
            rw [this]
            exact (((fderiv ℝ f t - fderiv ℝ f z)).le_opNorm v).trans
              (mul_le_mul_of_nonneg_right (hM t ht) (norm_nonneg _))
          calc ‖fderiv ℝ k (z - t) w‖ * ‖fderiv ℝ f t v - fderiv ℝ f z v‖
              ≤ (‖fderiv ℝ k (z - t)‖ * ‖w‖) * (M * ‖v‖) :=
                mul_le_mul hA hB (norm_nonneg _) (by positivity)
            _ = _ := by ring
    _ = (∫ t, ‖fderiv ℝ k (z - t)‖) * (‖w‖ * (M * ‖v‖)) := by rw [integral_mul_const]
    _ ≤ (h⁻¹ * ∫ y, ‖fderiv ℝ ϕ y‖) * (‖w‖ * (M * ‖v‖)) :=
        mul_le_mul_of_nonneg_right hI.2 (by positivity)
    _ = _ := by ring

/-- Auxiliary lemma for the mollification bounds of `eq:g` (B.2.8): `rpow_mul_rpow_eq`. -/
theorem rpow_mul_rpow_eq {w f h : ℝ} (hw : 0 < w) (hf : 0 ≤ f / w) (hh : 0 ≤ h) {s : ℝ}
    (_hs : s < 1 / 2) :
    (f + h * w) ^ (1 - 2 * s) * w ^ (2 * s) = w * (f / w + h) ^ (1 - 2 * s) := by
  have e : f + h * w = w * (f / w + h) := by field_simp
  rw [e, Real.mul_rpow hw.le (by linarith), mul_assoc, mul_comm ((f / w + h) ^ (1 - 2 * s)),
    ← mul_assoc, ← Real.rpow_add hw]
  have : (1 - 2 * s + 2 * s) = 1 := by ring
  rw [this, Real.rpow_one]

end MollifierAux

section DatumBounds

variable {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ}

/-- **Gradient of the mollified datum** (rev3 L556-561; B.2.8; risk H): for `0 < s < 1/2` there is
`C` with `|∇(φ_h ∗ f_in)| ≤ C (f_in + h W)^{1-2s} W^{2s}` for `0 < h ≤ 1`.
Informal proof: write `a = f_in/W`, `b_σ = a^σ ∈ C_b^{1,α}` (`holder`). With `σ = 2s`,
`∇a = σ⁻¹ a^{1-σ} ∇b_σ`, so `|∇a| ≤ C a^{1-2s}`; also `a ≤ A` (`exists_fin_le`) and `a` is
Lipschitz (`σ = 1/2`), so `sup_{B_h(z)} a ≤ a(z) + L h`. Then
`|∇f_in| ≤ |∇W| a + W |∇a| ≲ W a^{1-2s}`, and `∇(φ_h ∗ f_in) = φ_h ∗ ∇f_in` gives
`|∇(φ_h ∗ f_in)(z)| ≲ sup_{B_h(z)} W a^{1-2s} ≲ W(z) (a(z) + h)^{1-2s}`
(`exists_W_le_exp`), which is `(f_in + h W)^{1-2s} W^{2s}` at `z`.
Lean route: `HasCompactSupport.hasFDerivAt_convolution_right` (with `mollify_eq_convolution`) puts
the derivative on the kernel, `∇(f_in ⋆ k_h)(z) = ∫ f_in(t) ∇k_h(z - t) dt
= ∫ (f_in(t) - f_in(z)) ∇k_h(z - t) dt` (`∫ ∇k_h = 0`), `∫ |∇k_h| = h⁻¹ ∫ |∇ϕ|`, and
`|f_in(t) - f_in(z)| ≤ h sup_{B_h(z)} |∇f_in|` (as in `exists_abs_mollify_sub_le`). -/
theorem IsLongDatum.exists_norm_fderiv_mollify_le (hfin : IsLongDatum W n fin) {ϕ : Phase → ℝ}
    (hϕc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ϕ) (hϕ0 : ∀ z, 0 ≤ ϕ z)
    (hϕs : ∀ z : Phase, ϕ z ≠ 0 → ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 < 1) (hϕ1 : ∫ z, ϕ z = 1)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ z,
      ‖fderiv ℝ (fun z => ∫ z', (h ^ 6)⁻¹ * ϕ (h⁻¹ • (z - z')) * fin z') z‖ ≤
        C * (fin z + h * W z) ^ (1 - 2 * s) * W z ^ (2 * s) := by
  obtain ⟨C, hC0, hC⟩ := hfin.exists_ball_bounds hs (α := (1 / 2 : NNReal))
    (by norm_num) (by norm_num)
  have hϕc1 : ContDiff ℝ 1 ϕ := hϕc.of_le (by exact_mod_cast le_top)
  refine ⟨C, hC0, fun h hh hh1 z => ?_⟩
  have := norm_fderiv_mollify_le hϕc1 hϕ0 hϕs hϕ1 hfin.contDiff_fin hh z
    (M := C * W z * (fin z / W z + h) ^ (1 - 2 * s)) (fun t ht => (hC h hh hh1 z t ht).1)
  refine this.trans (le_of_eq ?_)
  rw [mul_assoc C ((fin z + h * W z) ^ (1 - 2 * s)),
    rpow_mul_rpow_eq (hfin.W_pos z) (hfin.ratio_nonneg z) hh.le hs.2, mul_assoc]

/-- **Hessian of the mollified datum** (rev3 L556-561; B.2.8; risk H): for `0 < s < 1/2` and
`0 < α < 1` there is `C` with `h^{1-α} |∇²(φ_h ∗ f_in)| ≤ C (f_in + h W)^{1-2s} W^{2s}` for
`0 < h ≤ 1`.
Informal proof: `∇²(φ_h ∗ f_in)(z) = ∫ ∇φ_h(z - z') ⊗ (∇f_in(z') - ∇f_in(z)) dz'` (`∫ ∇φ_h = 0`)
and `∫ |∇φ_h| ≲ h^{-1}`. On `B_h(z)`, `∇f_in = a ∇W + W ∇a` with `|∇W|, |∇²W| ≲ W`,
`|∇a| ≲ a^{1-2s}` and the `α`-Hölder quotient of `∇a` on `B_h(z)` bounded by
`C_s (sup_{B_h(z)} a)^{1-2s}` (chain rule `∇a = s⁻¹ b_s^{1/s-1} ∇b_s` with `b_s = a^s ∈ C^{1,α}`
and `1/s - 1 ≥ 1`); hence `|∇f_in(z') - ∇f_in(z)| ≲ h^α W(z) (a(z) + h)^{1-2s}`, and
`h^{1-α} |∇²(φ_h ∗ f_in)(z)| ≲ W(z) (a(z) + h)^{1-2s}`.
Lean route: `∇²(f_in ⋆ k_h)(z) = ∫ ∇²k_h(z - t) [f_in(t) - f_in(z) - ∇f_in(z)(t - z)] dt`
(the zeroth and first moments of `∇²k_h` vanish), `∫ |∇²k_h| = h⁻² ∫ |∇²ϕ|`, and the Taylor
remainder is `≤ h sup_{B_h(z)} |∇f_in - ∇f_in(z)| ≲ h^{1+α} W(z) (a(z) + h)^{1-2s}`. -/
theorem IsLongDatum.exists_norm_hess_mollify_le (hfin : IsLongDatum W n fin) {ϕ : Phase → ℝ}
    (hϕc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ϕ) (hϕ0 : ∀ z, 0 ≤ ϕ z)
    (hϕs : ∀ z : Phase, ϕ z ≠ 0 → ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 < 1) (hϕ1 : ∫ z, ϕ z = 1)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) (1 / 2)) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ z,
      h ^ (1 - α) *
          ‖iteratedFDeriv ℝ 2 (fun z => ∫ z', (h ^ 6)⁻¹ * ϕ (h⁻¹ • (z - z')) * fin z') z‖ ≤
        C * (fin z + h * W z) ^ (1 - 2 * s) * W z ^ (2 * s) := by
  have hα0 : 0 < α.toNNReal := Real.toNNReal_pos.2 hα.1
  have hα1 : ((α.toNNReal : NNReal) : ℝ) < 1 := by rw [Real.coe_toNNReal _ hα.1.le]; exact hα.2
  obtain ⟨C, hC0, hC⟩ := hfin.exists_ball_bounds hs hα0 hα1
  have hϕc1 : ContDiff ℝ 1 ϕ := hϕc.of_le (by exact_mod_cast le_top)
  set I : ℝ := ∫ y, ‖fderiv ℝ ϕ y‖ with hI
  have hI0 : 0 ≤ I := integral_nonneg fun y => norm_nonneg _
  refine ⟨I * C, by positivity, fun h hh hh1 z => ?_⟩
  have hαe : ((α.toNNReal : NNReal) : ℝ) = α := Real.coe_toNNReal _ hα.1.le
  have := norm_hess_mollify_le hϕc hϕ0 hϕs hϕ1 hfin.contDiff_fin hfin.integrable hh z
    (M := C * W z * (fin z / W z + h) ^ (1 - 2 * s) * h ^ α)
    (fun t ht => by have := (hC h hh hh1 z t ht).2; rwa [hαe] at this)
  calc h ^ (1 - α) * ‖iteratedFDeriv ℝ 2 (fun z => ∫ z', (h ^ 6)⁻¹ * ϕ (h⁻¹ • (z - z')) * fin z') z‖
      ≤ h ^ (1 - α) * (h⁻¹ * I * (C * W z * (fin z / W z + h) ^ (1 - 2 * s) * h ^ α)) :=
        mul_le_mul_of_nonneg_left this (Real.rpow_nonneg hh.le _)
    _ = I * C * (W z * (fin z / W z + h) ^ (1 - 2 * s)) := by
        have e : h ^ (1 - α) * h ^ α = h := by
          rw [← Real.rpow_add hh]; simp
        calc _ = (h ^ (1 - α) * h ^ α) * h⁻¹ * (I * C * (W z * (fin z / W z + h) ^ (1 - 2 * s))) := by ring
          _ = _ := by rw [e, mul_inv_cancel₀ hh.ne', one_mul]
    _ = _ := by
        rw [mul_assoc I C, mul_assoc (I * C), ← rpow_mul_rpow_eq (hfin.W_pos z) (hfin.ratio_nonneg z) hh.le hs.2]
        ring

end DatumBounds

end CoulombCutoff
