module

public import CoulombCutoff.Setting.Data
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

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
  sorry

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
  sorry

end DatumBounds

end CoulombCutoff
