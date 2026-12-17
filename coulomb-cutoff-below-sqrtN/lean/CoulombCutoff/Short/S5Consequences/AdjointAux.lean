module

public import CoulombCutoff.Short.S2Log.FieldError
public import CoulombCutoff.Short.S2Log.Bootstrap
public import CoulombCutoff.Infra.Potential.SupBound
public import CoulombCutoff.Infra.Potential.Derivative
public import CoulombCutoff.Infra.Potential.Hessian
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Poisson estimates for the source of the adjoint equation

Infrastructure for A.S5.9 (`adjointSource_C2b`, rev4 L806-808, Remark 7): for `g ∈ C²_b` with
radius `Λ` and the classical solution `f` at a time `r` with the bounds `VPBounds` of
`eq:bounds`, the source `A(x) = ∫ K(y - x)·∇_w g(y,w) f_r(y,w) dy dw` is `C²_b` with radius
`C_A Λ`, `C_A` depending only on `ω` and the constants of `VPBounds`.

Route (harness/notes/A.S5.9-11.md, piece 1): Fubini, `A = -∑_k ⟪e_k, K ∗ j_k⟫` with the current
`j_k(y) = ∫ ∂_{w_k} g(y,w) f_r(y,w) dw`; `j_k ∈ C¹` by differentiation under `∫ dw`, and after
one integration by parts in `w` (with the symmetry of `∇²g`)
`∇_y j_k = ∫ (∂_{w_k} g ∇_y f_r - ∇_y g ∂_{w_k} f_r) dw` involves only first derivatives of `g`,
so `∇ j_k` is Lipschitz (`|∇² f_r| ≤ (C + C²) f_r`), hence `1/2`-Hölder; then the Poisson
estimates `norm_kernelConv_le_one`, `fderiv_kernelConv_apply` and
`norm_iteratedFDeriv_two_kernelConv_le`.
Differs from the paper: none in substance (the paper applies the Hölder estimate to "the velocity
integral of `f_s ∇_w b_s`"; the integration by parts makes this legitimate for `f_r ∈ C²`).

Main declarations: `VPBounds.norm_fderiv_fderiv_f_le`, `contDiff_integral_slice`,
`adjointSourceAux_C2b`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

section FBounds
variable {ω c' C : ℝ} {f : ℝ → Phase → ℝ} {r : ℝ}

/-- `f_r ∈ C²` under `VPBounds` (`f_r = exp (log f_r)`; A.S5.9 helper). -/
lemma VPBounds.contDiff_two_f (hb : VPBounds ω f r c' C) : ContDiff ℝ 2 (f r) := by
  have e : f r = fun z => Real.exp (Real.log (f r z)) := funext hb.f_eq_exp
  rw [e]
  exact hb.logContDiff.exp

/-- `‖∇ f_r‖ ≤ C f_r` under `VPBounds` (A.S5.9 helper). -/
lemma VPBounds.norm_fderiv_f_le (hb : VPBounds ω f r c' C) (z : Phase) :
    ‖fderiv ℝ (f r) z‖ ≤ C * f r z := by
  rw [(hb.hasFDerivAt_f z).fderiv, norm_smul, Real.norm_eq_abs, abs_of_pos (hb.pos z), mul_comm]
  exact mul_le_mul_of_nonneg_right (hb.grad_log_le z) (hb.pos z).le

/-- `‖∇² f_r‖ ≤ (C + C²) f_r` under `VPBounds` (A.S5.9 helper). -/
lemma VPBounds.norm_fderiv_fderiv_f_le (hb : VPBounds ω f r c' C) (z : Phase) :
    ‖fderiv ℝ (fderiv ℝ (f r)) z‖ ≤ (C + C ^ 2) * f r z := by
  set L : Phase → (Phase →L[ℝ] ℝ) := fun z => fderiv ℝ (fun z => Real.log (f r z)) z with hL
  have hC0 : 0 ≤ C := hb.C_pos.le
  have hLd : Differentiable ℝ L :=
    hb.logContDiff.fderiv_right (m := 1) (by norm_num) |>.differentiable (by norm_num)
  have hfd : Differentiable ℝ (f r) := fun z => (hb.hasFDerivAt_f z).differentiableAt
  have hfun : fderiv ℝ (f r) = fun z => f r z • L z := funext fun z => (hb.hasFDerivAt_f z).fderiv
  have hD : HasFDerivAt (fun z => f r z • L z)
      (f r z • fderiv ℝ L z + (fderiv ℝ (f r) z).smulRight (L z)) z :=
    (hfd z).hasFDerivAt.smul (hLd z).hasFDerivAt
  have e2 : ‖fderiv ℝ L z‖ ≤ C := by
    have := hb.hess_log_le z
    rwa [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at this
  rw [hfun, hD.fderiv]
  refine (norm_add_le (f r z • fderiv ℝ L z) ((fderiv ℝ (f r) z).smulRight (L z))).trans ?_
  have e5 : ‖f r z • fderiv ℝ L z‖ ≤ f r z * ‖fderiv ℝ L z‖ := by
    refine (ContinuousLinearMap.opNorm_smul_le (f r z) (fderiv ℝ L z)).trans (le_of_eq ?_)
    rw [Real.norm_eq_abs, abs_of_pos (hb.pos z)]
  rw [ContinuousLinearMap.norm_smulRight_apply]
  have e3 : ‖L z‖ ≤ C := hb.grad_log_le z
  have e4 := hb.norm_fderiv_f_le z
  have hpos := hb.pos z
  calc ‖f r z • fderiv ℝ L z‖ + ‖fderiv ℝ (f r) z‖ * ‖L z‖
      ≤ f r z * C + (C * f r z) * C :=
        add_le_add (e5.trans (mul_le_mul_of_nonneg_left e2 hpos.le))
          (mul_le_mul e4 e3 (norm_nonneg _) (mul_nonneg hC0 hpos.le))
    _ = (C + C ^ 2) * f r z := by ring

end FBounds

/-- Differentiation under `∫ dw` (A.S5.9 helper): if `H ∈ C¹(ℝ³ × ℝ³)` and `|H|, ‖∇H‖ ≤ β(w)`
with `β` integrable, then `y ↦ ∫ H(y,w) dw` is `C¹` with derivative `∫ ∇H(y,w) ∘ inl dw`. -/
theorem contDiff_integral_slice {H : Phase → ℝ} (hH : ContDiff ℝ 1 H) {β : Pos → ℝ}
    (hβ : Integrable β) (hHb : ∀ z, |H z| ≤ β z.2) (hDb : ∀ z, ‖fderiv ℝ H z‖ ≤ β z.2) :
    ContDiff ℝ 1 (fun y => ∫ w, H (y, w)) ∧
      ∀ y, fderiv ℝ (fun y => ∫ w, H (y, w)) y =
        ∫ w, (fderiv ℝ H (y, w)).comp (ContinuousLinearMap.inl ℝ Pos Pos) := by
  have hHc : Continuous H := hH.continuous
  have hDc : Continuous (fderiv ℝ H) := hH.continuous_fderiv one_ne_zero
  have hinl : ‖ContinuousLinearMap.inl ℝ Pos Pos‖ ≤ 1 := ContinuousLinearMap.norm_inl_le_one ℝ Pos Pos
  have hF'b : ∀ z, ‖(fderiv ℝ H z).comp (ContinuousLinearMap.inl ℝ Pos Pos)‖ ≤ β z.2 := fun z =>
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (by nlinarith [hDb z, norm_nonneg (fderiv ℝ H z), norm_nonneg (ContinuousLinearMap.inl ℝ Pos Pos)])
  have hderiv : ∀ y, HasFDerivAt (fun y => ∫ w, H (y, w))
      (∫ w, (fderiv ℝ H (y, w)).comp (ContinuousLinearMap.inl ℝ Pos Pos)) y := by
    intro y0
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := volume)
      (F := fun y w => H (y, w))
      (F' := fun y w => (fderiv ℝ H (y, w)).comp (ContinuousLinearMap.inl ℝ Pos Pos))
      (x₀ := y0) (s := Set.univ) (bound := β) Filter.univ_mem ?_ ?_ ?_ ?_ hβ ?_
    · exact Filter.Eventually.of_forall fun y =>
        (hHc.comp (Continuous.prodMk_right y)).aestronglyMeasurable
    · refine Integrable.mono' hβ (hHc.comp (Continuous.prodMk_right y0)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun w => ?_)
      rw [Real.norm_eq_abs]; exact hHb (y0, w)
    · exact ((ContinuousLinearMap.compL ℝ Pos Phase ℝ).flip (ContinuousLinearMap.inl ℝ Pos Pos)
        |>.continuous.comp (hDc.comp (Continuous.prodMk_right y0))).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun w y _ => hF'b (y, w)
    · exact Filter.Eventually.of_forall fun w y _ =>
        ((hH.differentiable one_ne_zero (y, w)).hasFDerivAt).comp y (hasFDerivAt_prodMk_left y w)
  refine ⟨contDiff_one_iff_fderiv.2 ⟨fun y => (hderiv y).differentiableAt, ?_⟩,
    fun y => (hderiv y).fderiv⟩
  have e : fderiv ℝ (fun y => ∫ w, H (y, w)) =
      fun y => ∫ w, (fderiv ℝ H (y, w)).comp (ContinuousLinearMap.inl ℝ Pos Pos) :=
    funext fun y => (hderiv y).fderiv
  rw [e]
  refine continuous_of_dominated (bound := β) (fun y => ?_) (fun y => ?_) hβ ?_
  · exact ((ContinuousLinearMap.compL ℝ Pos Phase ℝ).flip (ContinuousLinearMap.inl ℝ Pos Pos)
        |>.continuous.comp (hDc.comp (Continuous.prodMk_right y))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun w => hF'b (y, w)
  · exact Filter.Eventually.of_forall fun w =>
      ((ContinuousLinearMap.compL ℝ Pos Phase ℝ).flip (ContinuousLinearMap.inl ℝ Pos Pos)
        |>.continuous.comp (hDc.comp (Continuous.prodMk_left w)))

/-- `z ↦ ∇g(z) v` has derivative `w ↦ ∇²g(z) w v` for `g ∈ C²` (A.S5.9 helper). -/
lemma hasFDerivAt_fderiv_apply_const {g : Phase → ℝ} (hg : ContDiff ℝ 2 g) (v z : Phase) :
    HasFDerivAt (fun z => fderiv ℝ g z v) ((fderiv ℝ (fderiv ℝ g) z).flip v) z := by
  have hDg : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) z) z :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z).hasFDerivAt
  simpa using hDg.clm_apply (hasFDerivAt_const v z)

/-- A continuous function of `w` bounded by `K e^{-c'|w|}` is integrable (A.S5.9 helper). -/
lemma integrable_of_abs_le_exp {c' : ℝ} (hc' : 0 < c') {φ : Pos → ℝ} (hφ : Continuous φ) {K : ℝ}
    (hK : ∀ w, |φ w| ≤ K * Real.exp (-(c' * ‖w‖))) : Integrable φ :=
  Integrable.mono' ((integrable_exp_neg_norm hc').const_mul K) hφ.aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hK w)

section Current
variable {ω c' C : ℝ} {f : ℝ → Phase → ℝ} {r : ℝ}

/-- The current `j(y) = ∫ ∇g(y,w)(0,e) f_r(y,w) dw` (A.S5.9 helper): it is `C¹` with
`|j| ≤ Λ ρ_r` and `‖∇j‖ ≤ Λ (1 + C) ρ_r`. -/
theorem current_contDiff (hb : VPBounds ω f r c' C) (hc' : 0 < c') {g : Phase → ℝ}
    (hg : ContDiff ℝ 2 g) {Λ : ℝ} (hg1 : ∀ z, ‖fderiv ℝ g z‖ ≤ Λ)
    (hg2 : ∀ z, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ Λ) {e : Pos} (he : ‖e‖ ≤ 1) :
    ContDiff ℝ 1 (fun y => ∫ w, fderiv ℝ g (y, w) (0, e) * f r (y, w)) ∧
    (∀ y, |∫ w, fderiv ℝ g (y, w) (0, e) * f r (y, w)| ≤ Λ * spatialDensity f r y) ∧
    (∀ y, ‖fderiv ℝ (fun y => ∫ w, fderiv ℝ g (y, w) (0, e) * f r (y, w)) y‖ ≤
      Λ * (1 + C) * spatialDensity f r y) ∧
    ∀ y u, fderiv ℝ (fun y => ∫ w, fderiv ℝ g (y, w) (0, e) * f r (y, w)) y u =
      ∫ w, (fderiv ℝ g (y, w) (0, e) * fderiv ℝ (f r) (y, w) (u, 0) +
        f r (y, w) * fderiv ℝ (fderiv ℝ g) (y, w) (u, 0) (0, e)) := by
  set F := f r with hF
  have hC0 : 0 ≤ C := hb.C_pos.le
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hg1 0)
  have hF2 : ContDiff ℝ 2 F := hb.contDiff_two_f
  have hFpos : ∀ z, 0 < F z := hb.pos
  have hDF : ∀ z, ‖fderiv ℝ F z‖ ≤ C * F z := hb.norm_fderiv_f_le
  have h0e : ‖((0 : Pos), e)‖ ≤ 1 := by simpa [Prod.norm_def] using he
  set H : Phase → ℝ := fun z => fderiv ℝ g z (0, e) * F z with hH
  have hHd : ∀ z, HasFDerivAt H (fderiv ℝ g z (0, e) • fderiv ℝ F z +
      F z • (fderiv ℝ (fderiv ℝ g) z).flip (0, e)) z := fun z =>
    (hasFDerivAt_fderiv_apply_const hg (0, e) z).mul
      ((hF2.differentiable (by norm_num) z).hasFDerivAt)
  have hHc1 : ContDiff ℝ 1 H :=
    ((hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).mul
      (hF2.of_le (by norm_num))
  have hgv : ∀ z (v : Phase), |fderiv ℝ g z v| ≤ Λ * ‖v‖ := fun z v => by
    rw [← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hg1 z) (norm_nonneg _))
  have hge : ∀ z, |fderiv ℝ g z (0, e)| ≤ Λ := fun z =>
    (hgv z _).trans (by nlinarith [norm_nonneg ((0 : Pos), e)])
  have hHb : ∀ z, |H z| ≤ Λ * F z := fun z => by
    simp only [hH]
    rw [abs_mul, abs_of_pos (hFpos z)]
    exact mul_le_mul_of_nonneg_right (hge z) (hFpos z).le
  have hDHb : ∀ z, ‖fderiv ℝ H z‖ ≤ Λ * (1 + C) * F z := fun z => by
    rw [(hHd z).fderiv]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖fderiv ℝ g z (0, e) • fderiv ℝ F z‖ ≤ Λ * (C * F z) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hge z) (hDF z) (norm_nonneg _) hΛ
    have h2 : ‖F z • (fderiv ℝ (fderiv ℝ g) z).flip (0, e)‖ ≤ F z * Λ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hFpos z)]
      refine mul_le_mul_of_nonneg_left ?_ (hFpos z).le
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [ContinuousLinearMap.opNorm_flip]
      nlinarith [hg2 z, norm_nonneg (fderiv ℝ (fderiv ℝ g) z), norm_nonneg ((0 : Pos), e)]
    nlinarith
  have hβ : Integrable (fun w : Pos => Λ * (1 + C) * (C * Real.exp (-(c' * ‖w‖)))) :=
    ((integrable_exp_neg_norm hc').const_mul C).const_mul _
  have hFdec : ∀ z, F z ≤ C * Real.exp (-(c' * ‖z.2‖)) := hb.decay
  obtain ⟨hj1, hjD⟩ := contDiff_integral_slice hHc1 hβ
    (fun z => (hHb z).trans (by
      have := hFdec z
      have := hFpos z
      nlinarith [Real.exp_pos (-(c' * ‖z.2‖)), mul_nonneg hΛ hC0]))
    (fun z => (hDHb z).trans (by
      have := hFdec z
      exact mul_le_mul_of_nonneg_left this (by positivity)))
  have hinl : ‖ContinuousLinearMap.inl ℝ Pos Pos‖ ≤ 1 :=
    ContinuousLinearMap.norm_inl_le_one ℝ Pos Pos
  refine ⟨hj1, fun y => ?_, fun y => ?_, fun y u => ?_⟩
  · rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((hb.integrable_f_slice hc' y).const_mul Λ)
      (Filter.Eventually.of_forall fun w => ?_)).trans (le_of_eq ?_)
    · rw [Real.norm_eq_abs]; exact hHb (y, w)
    · rw [integral_const_mul]; rfl
  · rw [hjD y]
    refine (norm_integral_le_of_norm_le ((hb.integrable_f_slice hc' y).const_mul (Λ * (1 + C)))
      (Filter.Eventually.of_forall fun w => ?_)).trans (le_of_eq ?_)
    · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have := hDHb (y, w)
      nlinarith [norm_nonneg (fderiv ℝ H (y, w)), norm_nonneg (ContinuousLinearMap.inl ℝ Pos Pos)]
    · rw [integral_const_mul]; rfl
  · have hDHc : Continuous (fderiv ℝ H) := hHc1.continuous_fderiv one_ne_zero
    have hLint : Integrable (fun w =>
        (fderiv ℝ H (y, w)).comp (ContinuousLinearMap.inl ℝ Pos Pos)) := by
      refine Integrable.mono' ((hb.integrable_f_slice hc' y).const_mul (Λ * (1 + C)))
        (((ContinuousLinearMap.compL ℝ Pos Phase ℝ).flip (ContinuousLinearMap.inl ℝ Pos Pos)
          |>.continuous.comp (hDHc.comp (Continuous.prodMk_right y))).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun w => ?_)
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have := hDHb (y, w)
      nlinarith [norm_nonneg (fderiv ℝ H (y, w)), norm_nonneg (ContinuousLinearMap.inl ℝ Pos Pos)]
    rw [hjD y, ContinuousLinearMap.integral_apply hLint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only
    rw [ContinuousLinearMap.comp_apply, (hHd (y, w)).fderiv]
    simp

/-- `|x y| ≤ X Y` from `|x| ≤ X`, `|y| ≤ Y` (A.S5.9 helper). -/
lemma abs_mul_le_of_abs_le {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

/-- Integration by parts in `w` for the derivative of the current (A.S5.9 helper):
`∇j(y) u = ∫ (∇g(0,e) ∇f_r(u,0) - ∇g(u,0) ∇f_r(0,e)) dw`; only first derivatives of `g` occur. -/
theorem current_fderiv_eq (hb : VPBounds ω f r c' C) (hc' : 0 < c') {g : Phase → ℝ}
    (hg : ContDiff ℝ 2 g) {Λ : ℝ} (hg1 : ∀ z, ‖fderiv ℝ g z‖ ≤ Λ)
    (hg2 : ∀ z, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ Λ) {e : Pos} (he : ‖e‖ ≤ 1) (y u : Pos) :
    fderiv ℝ (fun y => ∫ w, fderiv ℝ g (y, w) (0, e) * f r (y, w)) y u =
      ∫ w, (fderiv ℝ g (y, w) (0, e) * fderiv ℝ (f r) (y, w) (u, 0) -
        fderiv ℝ g (y, w) (u, 0) * fderiv ℝ (f r) (y, w) (0, e)) := by
  obtain ⟨-, -, -, hform⟩ := current_contDiff hb hc' hg hg1 hg2 he
  rw [hform y u]
  set F := f r with hF
  have hC0 : 0 ≤ C := hb.C_pos.le
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hg1 0)
  have hF2 : ContDiff ℝ 2 F := hb.contDiff_two_f
  have hFpos : ∀ z, 0 < F z := hb.pos
  have hDgc : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by norm_num)
  have hD2gc : Continuous (fderiv ℝ (fderiv ℝ g)) :=
    (hg.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have hDFc : Continuous (fderiv ℝ F) := hF2.continuous_fderiv (by norm_num)
  have hFc : Continuous F := hb.continuous_f
  have h0e : ‖((0 : Pos), e)‖ ≤ 1 := by simpa [Prod.norm_def] using he
  have hu0 : ‖(u, (0 : Pos))‖ = ‖u‖ := by simp [Prod.norm_def]
  set E : Pos → ℝ := fun w => Real.exp (-(c' * ‖w‖)) with hE
  have hE0 : ∀ w, 0 < E w := fun w => Real.exp_pos _
  have hFle : ∀ w, F (y, w) ≤ C * E w := fun w => hb.decay (y, w)
  have hgv : ∀ z (v : Phase), |fderiv ℝ g z v| ≤ Λ * ‖v‖ := fun z v => by
    rw [← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hg1 z) (norm_nonneg _))
  have hg2v : ∀ z (v v' : Phase), |fderiv ℝ (fderiv ℝ g) z v v'| ≤ Λ * ‖v‖ * ‖v'‖ :=
    fun z v v' => by
      rw [← Real.norm_eq_abs]
      refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
      gcongr
      exact hg2 z
  have hFv : ∀ w (v : Phase), |fderiv ℝ F (y, w) v| ≤ C * (C * E w) * ‖v‖ := fun w v => by
    rw [← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (hb.norm_fderiv_f_le (y, w)).trans (mul_le_mul_of_nonneg_left (hFle w) hC0)
  have hFa : ∀ w, |F (y, w)| ≤ C * E w := fun w => by
    rw [abs_of_pos (hFpos _)]; exact hFle w
  -- continuity of the pieces in `w`
  have cg : ∀ v : Phase, Continuous (fun w : Pos => fderiv ℝ g (y, w) v) := fun v =>
    (hDgc.comp (Continuous.prodMk_right y)).clm_apply continuous_const
  have cg2 : ∀ v v' : Phase, Continuous (fun w : Pos => fderiv ℝ (fderiv ℝ g) (y, w) v v') :=
    fun v v' => ((hD2gc.comp (Continuous.prodMk_right y)).clm_apply continuous_const).clm_apply
      continuous_const
  have cF : ∀ v : Phase, Continuous (fun w : Pos => fderiv ℝ F (y, w) v) := fun v =>
    (hDFc.comp (Continuous.prodMk_right y)).clm_apply continuous_const
  have cF0 : Continuous (fun w : Pos => F (y, w)) := hFc.comp (Continuous.prodMk_right y)
  -- integrability
  have ia : Integrable (fun w => fderiv ℝ g (y, w) (0, e) * fderiv ℝ F (y, w) (u, 0)) :=
    integrable_of_abs_le_exp hc' ((cg _).mul (cF _)) (K := Λ * (C * C * ‖u‖)) fun w =>
      (abs_mul_le_of_abs_le ((hgv _ _).trans (mul_le_of_le_one_right hΛ h0e)) (hFv w _)).trans
        (le_of_eq (by rw [hu0]; ring))
  have ib : Integrable (fun w => F (y, w) * fderiv ℝ (fderiv ℝ g) (y, w) (0, e) (u, 0)) :=
    integrable_of_abs_le_exp hc' (cF0.mul (cg2 _ _)) (K := C * (Λ * ‖u‖)) fun w => by
      have h2 : |fderiv ℝ (fderiv ℝ g) (y, w) (0, e) (u, 0)| ≤ Λ * ‖u‖ := by
        refine (hg2v _ _ _).trans ?_
        rw [hu0]; exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hΛ h0e) (norm_nonneg u)
      exact (abs_mul_le_of_abs_le (hFa w) h2).trans (le_of_eq (by ring))
  have ic : Integrable (fun w => fderiv ℝ g (y, w) (u, 0) * fderiv ℝ F (y, w) (0, e)) :=
    integrable_of_abs_le_exp hc' ((cg _).mul (cF _)) (K := Λ * ‖u‖ * (C * C)) fun w =>
      (abs_mul_le_of_abs_le (hgv _ _) ((hFv w _).trans
        (mul_le_of_le_one_right (by positivity) h0e))).trans (le_of_eq (by rw [hu0]; ring))
  have id : Integrable (fun w => F (y, w) * fderiv ℝ g (y, w) (u, 0)) :=
    integrable_of_abs_le_exp hc' (cF0.mul (cg _)) (K := C * (Λ * ‖u‖)) fun w =>
      (abs_mul_le_of_abs_le (hFa w) (hgv _ _)).trans (le_of_eq (by rw [hu0]; ring))
  -- symmetry of `∇²g`
  have hsym : ∀ w, fderiv ℝ (fderiv ℝ g) (y, w) (u, 0) (0, e) =
      fderiv ℝ (fderiv ℝ g) (y, w) (0, e) (u, 0) := fun w =>
    (hg.contDiffAt.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])) _ _
  simp_rw [hsym]
  -- integration by parts in `w` along `e`
  have hφ₁ : ∀ w, HasFDerivAt (fun w => F (y, w))
      ((fderiv ℝ F (y, w)).comp (ContinuousLinearMap.inr ℝ Pos Pos)) w := fun w =>
    ((hF2.differentiable (by norm_num) (y, w)).hasFDerivAt).comp w (hasFDerivAt_prodMk_right y w)
  have hφ₂ : ∀ w, HasFDerivAt (fun w => fderiv ℝ g (y, w) (u, 0))
      (((fderiv ℝ (fderiv ℝ g) (y, w)).flip (u, 0)).comp (ContinuousLinearMap.inr ℝ Pos Pos)) w :=
    fun w => (hasFDerivAt_fderiv_apply_const hg (u, 0) (y, w)).comp w (hasFDerivAt_prodMk_right y w)
  have e1 : ∀ w, fderiv ℝ (fun w => F (y, w)) w e = fderiv ℝ F (y, w) (0, e) := fun w => by
    rw [(hφ₁ w).fderiv]; simp
  have e2 : ∀ w, fderiv ℝ (fun w => fderiv ℝ g (y, w) (u, 0)) w e =
      fderiv ℝ (fderiv ℝ g) (y, w) (0, e) (u, 0) := fun w => by
    rw [(hφ₂ w).fderiv]; simp
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun w => F (y, w)) (g := fun w => fderiv ℝ g (y, w) (u, 0)) (v := e)
    (by simp_rw [e1]; exact (ic.congr (Filter.Eventually.of_forall fun w => by simp only; ring)))
    (by simp_rw [e2]; exact ib) id (fun w _ => (hφ₁ w).differentiableAt)
    (fun w _ => (hφ₂ w).differentiableAt)
  simp_rw [e1, e2] at hibp
  rw [integral_add ia ib, hibp, ← integral_neg, ← integral_add ia]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only; ring
  · exact (ic.congr (Filter.Eventually.of_forall fun w => by simp only; ring)).neg

/-- `w ↦ ∇g(y,w) v · ∇f_r(y,w) v'` is integrable (A.S5.9 helper). -/
lemma integrable_fderiv_mul_fderiv_f (hb : VPBounds ω f r c' C) (hc' : 0 < c') {g : Phase → ℝ}
    (hg : ContDiff ℝ 1 g) {Λ : ℝ} (hg1 : ∀ z, ‖fderiv ℝ g z‖ ≤ Λ) (y : Pos) (v v' : Phase) :
    Integrable (fun w => fderiv ℝ g (y, w) v * fderiv ℝ (f r) (y, w) v') := by
  have hC0 : 0 ≤ C := hb.C_pos.le
  have hDgc : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  have hDFc : Continuous (fderiv ℝ (f r)) := hb.contDiff_two_f.continuous_fderiv (by norm_num)
  refine integrable_of_abs_le_exp hc'
    (((hDgc.comp (Continuous.prodMk_right y)).clm_apply continuous_const).mul
      ((hDFc.comp (Continuous.prodMk_right y)).clm_apply continuous_const))
    (K := Λ * ‖v‖ * (C * C * ‖v'‖)) fun w => ?_
  have h1 : |fderiv ℝ g (y, w) v| ≤ Λ * ‖v‖ := by
    rw [← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hg1 _) (norm_nonneg _))
  have h2 : |fderiv ℝ (f r) (y, w) v'| ≤ C * (C * Real.exp (-(c' * ‖w‖))) * ‖v'‖ := by
    rw [← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (hb.norm_fderiv_f_le (y, w)).trans (mul_le_mul_of_nonneg_left (hb.decay (y, w)) hC0)
  exact (abs_mul_le_of_abs_le h1 h2).trans (le_of_eq (by ring))

/-- `∇j` is Lipschitz with constant `2Λ(C² + (C + C²)C) ∫ e^{-c'|w|}` (A.S5.9 helper; from the
integration by parts formula `current_fderiv_eq`). -/
theorem current_fderiv_lipschitz (hb : VPBounds ω f r c' C) (hc' : 0 < c') {g : Phase → ℝ}
    (hg : ContDiff ℝ 2 g) {Λ : ℝ} (hg1 : ∀ z, ‖fderiv ℝ g z‖ ≤ Λ)
    (hg2 : ∀ z, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ Λ) {e : Pos} (he : ‖e‖ ≤ 1) (y y' : Pos) :
    ‖fderiv ℝ (fun y => ∫ w, fderiv ℝ g (y, w) (0, e) * f r (y, w)) y -
      fderiv ℝ (fun y => ∫ w, fderiv ℝ g (y, w) (0, e) * f r (y, w)) y'‖ ≤
      (2 * Λ * (C * C + (C + C ^ 2) * C) * ∫ w : Pos, Real.exp (-(c' * ‖w‖))) * ‖y - y'‖ := by
  set F := f r with hF
  have hC0 : 0 ≤ C := hb.C_pos.le
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hg1 0)
  have hF2 : ContDiff ℝ 2 F := hb.contDiff_two_f
  have hg1' : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  set E : Pos → ℝ := fun w => Real.exp (-(c' * ‖w‖)) with hE
  have hE0 : ∀ w, 0 < E w := fun w => Real.exp_pos _
  set I := ∫ w : Pos, E w with hI
  have hI0 : 0 ≤ I := integral_nonneg fun w => (hE0 w).le
  have h0e : ‖((0 : Pos), e)‖ ≤ 1 := by simpa [Prod.norm_def] using he
  set K0 := 2 * Λ * (C * C + (C + C ^ 2) * C) with hK0
  have hK00 : 0 ≤ K0 := by positivity
  -- mean value estimates in `y` at fixed `w`
  have hlipg : ∀ w, ‖fderiv ℝ g (y, w) - fderiv ℝ g (y', w)‖ ≤ Λ * ‖y - y'‖ := fun w => by
    have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ g)
      (s := Set.univ) (x := (y', w)) (y := (y, w)) (C := Λ)
      (fun z _ => (hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z)
      (fun z _ => hg2 z) convex_univ trivial trivial
    simpa [Prod.norm_def] using this
  have hlipF : ∀ w, ‖fderiv ℝ F (y, w) - fderiv ℝ F (y', w)‖ ≤
      (C + C ^ 2) * (C * E w) * ‖y - y'‖ := fun w => by
    have hd : ∀ x : Pos, HasFDerivAt (fun x => fderiv ℝ F (x, w))
        ((fderiv ℝ (fderiv ℝ F) (x, w)).comp (ContinuousLinearMap.inl ℝ Pos Pos)) x := fun x =>
      ((hF2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (x, w)).hasFDerivAt.comp
        x (hasFDerivAt_prodMk_left x w)
    refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fun x => fderiv ℝ F (x, w))
      (s := Set.univ) (x := y') (y := y) (fun x _ => (hd x).differentiableAt) (fun x _ => ?_)
      convex_univ trivial trivial
    rw [(hd x).fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have h1 := hb.norm_fderiv_fderiv_f_le (x, w)
    have h2 : F (x, w) ≤ C * E w := hb.decay (x, w)
    have h3 : ‖ContinuousLinearMap.inl ℝ Pos Pos‖ ≤ 1 := ContinuousLinearMap.norm_inl_le_one ℝ Pos Pos
    calc ‖fderiv ℝ (fderiv ℝ F) (x, w)‖ * ‖ContinuousLinearMap.inl ℝ Pos Pos‖
        ≤ ((C + C ^ 2) * F (x, w)) * 1 :=
          mul_le_mul h1 h3 (norm_nonneg _) (by have := hb.pos (x, w); positivity)
      _ ≤ (C + C ^ 2) * (C * E w) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hgv : ∀ z (v : Phase), |fderiv ℝ g z v| ≤ Λ * ‖v‖ := fun z v => by
    rw [← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hg1 z) (norm_nonneg _))
  have hFv : ∀ x w (v : Phase), |fderiv ℝ F (x, w) v| ≤ C * (C * E w) * ‖v‖ := fun x w v => by
    rw [← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (hb.norm_fderiv_f_le (x, w)).trans (mul_le_mul_of_nonneg_left (hb.decay (x, w)) hC0)
  have hdiffv : ∀ (L L' : Phase →L[ℝ] ℝ) (D : ℝ) (v : Phase), ‖L - L'‖ ≤ D →
      |L v - L' v| ≤ D * ‖v‖ := fun L L' D v h => by
    rw [← Real.norm_eq_abs, show L v - L' v = (L - L') v from rfl]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  have hu0 : ‖(u, (0 : Pos))‖ = ‖u‖ := by simp [Prod.norm_def]
  set δ := ‖y - y'‖ with hδ
  set n := ‖u‖ with hn
  have hδ0 : 0 ≤ δ := norm_nonneg _
  have hn0 : 0 ≤ n := norm_nonneg _
  have iP : ∀ x : Pos, Integrable (fun w => fderiv ℝ g (x, w) (0, e) * fderiv ℝ F (x, w) (u, 0) -
      fderiv ℝ g (x, w) (u, 0) * fderiv ℝ F (x, w) (0, e)) := fun x =>
    (integrable_fderiv_mul_fderiv_f hb hc' hg1' hg1 x _ _).sub
      (integrable_fderiv_mul_fderiv_f hb hc' hg1' hg1 x _ _)
  rw [show ∀ (A B : Pos →L[ℝ] ℝ) (v : Pos), (A - B) v = A v - B v from fun _ _ _ => rfl,
    current_fderiv_eq hb hc' hg hg1 hg2 he y u,
    current_fderiv_eq hb hc' hg hg1 hg2 he y' u, ← integral_sub (iP y) (iP y')]
  have hpt : ∀ w, ‖(fderiv ℝ g (y, w) (0, e) * fderiv ℝ F (y, w) (u, 0) -
      fderiv ℝ g (y, w) (u, 0) * fderiv ℝ F (y, w) (0, e)) -
      (fderiv ℝ g (y', w) (0, e) * fderiv ℝ F (y', w) (u, 0) -
      fderiv ℝ g (y', w) (u, 0) * fderiv ℝ F (y', w) (0, e))‖ ≤ K0 * δ * n * E w := fun w => by
    set a := fderiv ℝ g (y, w) (0, e)
    set a' := fderiv ℝ g (y', w) (0, e)
    set b := fderiv ℝ F (y, w) (u, 0)
    set b' := fderiv ℝ F (y', w) (u, 0)
    set c := fderiv ℝ g (y, w) (u, 0)
    set c' := fderiv ℝ g (y', w) (u, 0)
    set d := fderiv ℝ F (y, w) (0, e)
    set d' := fderiv ℝ F (y', w) (0, e)
    have ha : |a - a'| ≤ Λ * δ := (hdiffv _ _ _ _ (hlipg w)).trans (mul_le_of_le_one_right (by positivity) h0e)
    have hb' : |b| ≤ C * (C * E w) * n := (hFv y w _).trans (le_of_eq (by rw [hu0]))
    have ha' : |a'| ≤ Λ := (hgv _ _).trans (mul_le_of_le_one_right hΛ h0e)
    have hbb : |b - b'| ≤ (C + C ^ 2) * (C * E w) * δ * n :=
      (hdiffv _ _ _ _ (hlipF w)).trans (le_of_eq (by rw [hu0]))
    have hc : |c - c'| ≤ Λ * δ * n := (hdiffv _ _ _ _ (hlipg w)).trans (le_of_eq (by rw [hu0]))
    have hd : |d| ≤ C * (C * E w) := (hFv y w _).trans (mul_le_of_le_one_right (by
      have := hE0 w; positivity) h0e)
    have hc' : |c'| ≤ Λ * n := (hgv _ _).trans (le_of_eq (by rw [hu0]))
    have hdd : |d - d'| ≤ (C + C ^ 2) * (C * E w) * δ :=
      (hdiffv _ _ _ _ (hlipF w)).trans (mul_le_of_le_one_right (by have := hE0 w; positivity) h0e)
    have eq : (a * b - c * d) - (a' * b' - c' * d') =
        ((a - a') * b + a' * (b - b')) - ((c - c') * d + c' * (d - d')) := by ring
    rw [Real.norm_eq_abs, eq]
    refine (abs_sub _ _).trans ?_
    refine (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_mul_le_of_abs_le ha hb')
      (abs_mul_le_of_abs_le ha' hbb))) ((abs_add_le _ _).trans (add_le_add (abs_mul_le_of_abs_le hc hd)
      (abs_mul_le_of_abs_le hc' hdd)))).trans (le_of_eq ?_)
    rw [hK0]; ring
  calc ‖∫ w, ((fderiv ℝ g (y, w) (0, e) * fderiv ℝ F (y, w) (u, 0) -
      fderiv ℝ g (y, w) (u, 0) * fderiv ℝ F (y, w) (0, e)) -
      (fderiv ℝ g (y', w) (0, e) * fderiv ℝ F (y', w) (u, 0) -
      fderiv ℝ g (y', w) (u, 0) * fderiv ℝ F (y', w) (0, e)))‖
      ≤ ∫ w, K0 * δ * n * E w :=
        norm_integral_le_of_norm_le ((integrable_exp_neg_norm hc').const_mul _)
          (Filter.Eventually.of_forall hpt)
    _ = K0 * I * δ * n := by rw [integral_const_mul]; ring

end Current

section Source
variable {ω c' C : ℝ} {f : ℝ → Phase → ℝ} {r : ℝ}

/-- Under `VPBounds`, `z' ↦ ‖K(z'.1 - x)‖ f_r(z')` is integrable (near/far split at radius one:
`f_r ≤ C e^{-c'|w|}` near `x`, `‖K‖ ≤ |ω|` away from `x`; A.S5.9 helper). -/
theorem integrable_norm_coulombKernel_mul {ω c' C : ℝ} {f : ℝ → Phase → ℝ} {r : ℝ}
    (hb : VPBounds ω f r c' C) (hc' : 0 < c') (x : Pos) :
    Integrable (fun z' : Phase => ‖coulombKernel ω (z'.1 - x)‖ * f r z') := by
  have hnear : Integrable (fun y : Pos =>
      ‖coulombKernel ω (y - x)‖ * (Metric.ball x 1).indicator 1 y) := by
    refine (aux_near_int ω one_pos x).congr (Filter.Eventually.of_forall fun y => ?_)
    simp only
    rw [norm_coulombKernel_eq, norm_coulombKernel_eq, norm_sub_rev]
  have hprod : Integrable (fun z' : Phase =>
      (‖coulombKernel ω (z'.1 - x)‖ * (Metric.ball x 1).indicator 1 z'.1) *
        (C * Real.exp (-(c' * ‖z'.2‖)))) :=
    hnear.mul_prod ((integrable_exp_neg_norm hc').const_mul C)
  refine Integrable.mono' (hprod.add (hb.integrable_f.const_mul |ω|)) ?_ ?_
  · exact ((measurable_coulombKernel ω).comp (measurable_fst.sub_const x)).norm.aestronglyMeasurable.mul
      hb.continuous_f.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun z' => ?_
    have hf0 : 0 ≤ f r z' := (hb.pos z').le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) hf0)]
    show _ ≤ ‖coulombKernel ω (z'.1 - x)‖ * (Metric.ball x 1).indicator 1 z'.1 *
      (C * Real.exp (-(c' * ‖z'.2‖))) + |ω| * f r z'
    by_cases hy : z'.1 ∈ Metric.ball x 1
    · have h1 : f r z' ≤ C * Real.exp (-(c' * ‖z'.2‖)) := hb.decay z'
      have h2 : 0 ≤ |ω| * f r z' := mul_nonneg (abs_nonneg _) hf0
      simp only [Set.indicator_of_mem hy, Pi.one_apply, mul_one]
      nlinarith [mul_le_mul_of_nonneg_left h1 (norm_nonneg (coulombKernel ω (z'.1 - x)))]
    · simp only [Set.indicator_of_notMem hy, mul_zero, zero_mul, zero_add]
      have hK : ‖coulombKernel ω (z'.1 - x)‖ ≤ |ω| := by
        rw [norm_coulombKernel_eq]
        have h1 : 1 ≤ ‖z'.1 - x‖ := by simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hy
        have : ‖z'.1 - x‖ ^ (-(2 : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
        nlinarith [abs_nonneg ω]
      exact mul_le_mul_of_nonneg_right hK hf0

/-- The integrand of `adjointSource` is integrable for a bounded measurable test field
(A.S5.9 helper). -/
theorem integrable_adjointSource_integrand {ω c' C : ℝ} {f : ℝ → Phase → ℝ} {r : ℝ}
    (hb : VPBounds ω f r c' C) (hc' : 0 < c') (x : Pos) {ψ : Phase → Pos} {Λ : ℝ}
    (hψm : AEStronglyMeasurable ψ) (hψ : ∀ z, ‖ψ z‖ ≤ Λ) :
    Integrable (fun z' : Phase => inner ℝ (coulombKernel ω (z'.1 - x)) (ψ z') * f r z') := by
  refine Integrable.mono' ((integrable_norm_coulombKernel_mul hb hc' x).const_mul Λ) ?_ ?_
  · exact ((((measurable_coulombKernel ω).comp (measurable_fst.sub_const x)).aestronglyMeasurable).inner
      hψm).mul hb.continuous_f.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun z' => ?_
    have hf0 : 0 ≤ f r z' := (hb.pos z').le
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hf0]
    calc |inner ℝ (coulombKernel ω (z'.1 - x)) (ψ z')| * f r z'
        ≤ (‖coulombKernel ω (z'.1 - x)‖ * Λ) * f r z' := by
          refine mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm _ _).trans ?_) hf0
          exact mul_le_mul_of_nonneg_left (hψ z') (norm_nonneg _)
      _ = Λ * (‖coulombKernel ω (z'.1 - x)‖ * f r z') := by ring

/-- `⟪K, ∇_v ℓ⟫ = ∑_k ⟪e_k, K⟫ ℓ(0, e_k)` (A.S5.9 helper). -/
lemma inner_velGrad_eq_sum (ℓ : Phase →L[ℝ] ℝ) (K : Pos) :
    inner ℝ K (velGrad ℓ) = ∑ k, inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ k) K *
      ℓ (0, EuclideanSpace.basisFun (Fin 3) ℝ k) := by
  rw [real_inner_comm, velGrad_apply, InnerProductSpace.toDual_symm_apply]
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr' K]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul]
  rfl

/-- The `k`-th current `j_k(y) = ∫ ∂_{w_k} g(y,w) f_r(y,w) dw` is integrable and bounded by
`Λ C ∫ e^{-c'|w|}` (A.S5.9 helper). -/
lemma current_integrable_bound (hb : VPBounds ω f r c' C) (hc' : 0 < c') {g : Phase → ℝ}
    (hg : ContDiff ℝ 2 g) {Λ : ℝ} (hg1 : ∀ z, ‖fderiv ℝ g z‖ ≤ Λ)
    (hg2 : ∀ z, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ Λ) {e : Pos} (he : ‖e‖ ≤ 1) :
    Integrable (fun y => ∫ w, fderiv ℝ g (y, w) (0, e) * f r (y, w)) ∧
    (∀ y, |∫ w, fderiv ℝ g (y, w) (0, e) * f r (y, w)| ≤
      Λ * (C * ∫ v : Pos, Real.exp (-(c' * ‖v‖)))) ∧
    ∫ y, |∫ w, fderiv ℝ g (y, w) (0, e) * f r (y, w)| ≤ Λ := by
  obtain ⟨hj1, hj0, -, -⟩ := current_contDiff hb hc' hg hg1 hg2 he
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hg1 0)
  have hint : Integrable (fun y => ∫ w, fderiv ℝ g (y, w) (0, e) * f r (y, w)) :=
    Integrable.mono' (hb.integrable_rho.const_mul Λ) hj1.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hj0 y)
  have hρ1 : ∫ y, spatialDensity f r y = 1 := by
    have := hb.integral_eq_one
    rw [show (volume : Measure Phase) = (volume : Measure Pos).prod volume from rfl,
      integral_prod _ hb.integrable_f] at this
    exact this
  refine ⟨hint, fun y => (hj0 y).trans (mul_le_mul_of_nonneg_left (hb.rho_le hc' y) hΛ), ?_⟩
  calc ∫ y, |∫ w, fderiv ℝ g (y, w) (0, e) * f r (y, w)| ≤ ∫ y, Λ * spatialDensity f r y :=
        integral_mono hint.abs (hb.integrable_rho.const_mul Λ) hj0
    _ = Λ := by rw [integral_const_mul, hρ1, mul_one]

/-- Fubini form of the adjoint source (A.S5.9 helper): with `e_k` the standard basis,
`∫ ⟪K(z'.1 - x), ∇_v g(z')⟫ f_r(z') dz' = -∑_k ⟪e_k, (K ∗ j_k)(x)⟫`. -/
theorem adjointSourceAux_eq (hb : VPBounds ω f r c' C) (hc' : 0 < c') {g : Phase → ℝ}
    (hg : ContDiff ℝ 2 g) {Λ : ℝ} (hg1 : ∀ z, ‖fderiv ℝ g z‖ ≤ Λ)
    (hg2 : ∀ z, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ Λ) (x : Pos) :
    ∫ z', inner ℝ (coulombKernel ω (z'.1 - x)) (velGrad (fderiv ℝ g z')) * f r z' =
      -∑ k, inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ k) (kernelConv ω
        (fun y => ∫ w, fderiv ℝ g (y, w) (0, EuclideanSpace.basisFun (Fin 3) ℝ k) * f r (y, w))
        x) := by
  set b := EuclideanSpace.basisFun (Fin 3) ℝ with hbdef
  have hbn : ∀ k, ‖b k‖ ≤ 1 := fun k => (b.norm_eq_one k).le
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hg1 0)
  have hDgc : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by norm_num)
  have hKm : Measurable (fun z' : Phase => coulombKernel ω (z'.1 - x)) :=
    (measurable_coulombKernel ω).comp (measurable_fst.sub_const x)
  -- expand the inner product in the standard basis
  have e1 : ∀ z' : Phase, inner ℝ (coulombKernel ω (z'.1 - x)) (velGrad (fderiv ℝ g z')) * f r z' =
      ∑ k, inner ℝ (b k) (coulombKernel ω (z'.1 - x)) * (fderiv ℝ g z' (0, b k) * f r z') :=
    fun z' => by
      rw [inner_velGrad_eq_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
  have hterm : ∀ k, Integrable (fun z' : Phase =>
      inner ℝ (b k) (coulombKernel ω (z'.1 - x)) * (fderiv ℝ g z' (0, b k) * f r z')) := by
    intro k
    refine Integrable.mono' ((integrable_norm_coulombKernel_mul hb hc' x).const_mul Λ)
      ((measurable_const.inner hKm).aestronglyMeasurable.mul
        ((hDgc.clm_apply continuous_const).mul hb.continuous_f).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z' => ?_)
    have h1 : |inner ℝ (b k) (coulombKernel ω (z'.1 - x))| ≤ ‖coulombKernel ω (z'.1 - x)‖ :=
      (abs_real_inner_le_norm _ _).trans (by nlinarith [hbn k, norm_nonneg (coulombKernel ω (z'.1 - x))])
    have h2 : |fderiv ℝ g z' (0, b k) * f r z'| ≤ Λ * f r z' := by
      rw [abs_mul, abs_of_pos (hb.pos z')]
      refine mul_le_mul_of_nonneg_right ?_ (hb.pos z').le
      rw [← Real.norm_eq_abs]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      have : ‖((0 : Pos), b k)‖ ≤ 1 := by simp [Prod.norm_def]
      nlinarith [hg1 z', norm_nonneg (fderiv ℝ g z'), norm_nonneg ((0 : Pos), b k)]
    rw [Real.norm_eq_abs]
    exact (abs_mul_le_of_abs_le h1 h2).trans (le_of_eq (by ring))
  simp_rw [e1]
  rw [integral_finsetSum _ fun k _ => hterm k, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨hjint, hjb, -⟩ := current_integrable_bound hb hc' hg hg1 hg2 (hbn k)
  set j : Pos → ℝ := fun y => ∫ w, fderiv ℝ g (y, w) (0, b k) * f r (y, w) with hj
  -- Fubini
  rw [show (volume : Measure Phase) = (volume : Measure Pos).prod volume from rfl,
    integral_prod _ (hterm k)]
  have e2 : ∀ y, ∫ w, inner ℝ (b k) (coulombKernel ω ((y, w).1 - x)) *
      (fderiv ℝ g (y, w) (0, b k) * f r (y, w)) = -inner ℝ (b k) (j y • coulombKernel ω (x - y)) :=
    fun y => by
      simp only
      rw [integral_const_mul]
      have hK : coulombKernel ω (y - x) = -coulombKernel ω (x - y) := by
        rw [← neg_sub x y]; simp only [coulombKernel, norm_neg, smul_neg]
      rw [hK, inner_neg_right, inner_smul_right]
      ring
  simp_rw [e2]
  rw [integral_neg, integral_inner (integrable_kernelConv_integrand ω hjint hjb x)]
  rfl

/-- `∫ ρ_r = 1` under `VPBounds` (A.S5.9 helper). -/
lemma VPBounds.integral_spatialDensity_eq_one (hb : VPBounds ω f r c' C) :
    ∫ y, spatialDensity f r y = 1 := by
  have := hb.integral_eq_one
  rw [show (volume : Measure Phase) = (volume : Measure Pos).prod volume from rfl,
    integral_prod _ hb.integrable_f] at this
  exact this

end Source

/-- Poisson estimates for one component (A.S5.9 helper): `K ∗ j_k ∈ C²` with
`‖∇^m (K ∗ j_k)‖ ≤ K_b Λ` (`m ≤ 2`), `K_b` depending only on `ω, c', C`. -/
theorem kernelConv_current_C2b (ω c' C : ℝ) (hc' : 0 < c') :
    ∃ Kb : ℝ, 0 ≤ Kb ∧ ∀ (f : ℝ → Phase → ℝ) (r : ℝ), VPBounds ω f r c' C →
      ∀ (g : Phase → ℝ) (Λ : ℝ), ContDiff ℝ 2 g → (∀ z, ‖fderiv ℝ g z‖ ≤ Λ) →
      (∀ z, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ Λ) → ∀ e : Pos, ‖e‖ ≤ 1 →
      ContDiff ℝ 2 (kernelConv ω (fun y => ∫ w, fderiv ℝ g (y, w) (0, e) * f r (y, w))) ∧
      ∀ m ≤ 2, ∀ x, ‖iteratedFDeriv ℝ m
        (kernelConv ω (fun y => ∫ w, fderiv ℝ g (y, w) (0, e) * f r (y, w))) x‖ ≤ Kb * Λ := by
  obtain ⟨CH, hCH⟩ := norm_iteratedFDeriv_two_kernelConv_le (α := 1 / 2) (by norm_num) (by norm_num)
  set I := ∫ v : Pos, Real.exp (-(c' * ‖v‖)) with hI
  have hI0 : 0 ≤ I := integral_nonneg fun v => (Real.exp_pos _).le
  set R0 := C * I with hR0
  set R1 := (1 + C) * C * I with hR1
  set L := 2 * (C * C + (C + C ^ 2) * C) * I with hL
  set H := L + 2 * R1 with hH
  set k0 := |ω| * (4 * Real.pi * R0 + 1) with hk0
  set k1 := |ω| * (4 * Real.pi * R1 + (1 + C)) with hk1
  set k2 := |CH| * |ω| * (R1 + H + (1 + C)) with hk2
  refine ⟨|k0| + |k1| + |k2|, by positivity, fun f r hb g Λ hg hg1 hg2 e he => ?_⟩
  have hC0 : 0 ≤ C := hb.C_pos.le
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hg1 0)
  obtain ⟨hj1, -, hjDρ, -⟩ := current_contDiff hb hc' hg hg1 hg2 he
  obtain ⟨hjint, hjb, hjL1⟩ := current_integrable_bound hb hc' hg hg1 hg2 he
  set j : Pos → ℝ := fun y => ∫ w, fderiv ℝ g (y, w) (0, e) * f r (y, w) with hj
  have hjb' : ∀ y, |j y| ≤ Λ * R0 := hjb
  have hjD : ∀ y, ‖fderiv ℝ j y‖ ≤ Λ * R1 := fun y =>
    (hjDρ y).trans (by
      have := hb.rho_le hc' y
      have h0 := hb.rho_nonneg y
      rw [hR1]
      calc Λ * (1 + C) * spatialDensity f r y ≤ Λ * (1 + C) * (C * I) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = Λ * ((1 + C) * C * I) := by ring)
  have hjDint : Integrable (fun y => fderiv ℝ j y) :=
    Integrable.mono' (hb.integrable_rho.const_mul (Λ * (1 + C)))
      (hj1.continuous_fderiv one_ne_zero).aestronglyMeasurable
      (Filter.Eventually.of_forall hjDρ)
  have hjDL1 : ∫ y, ‖fderiv ℝ j y‖ ≤ Λ * (1 + C) :=
    (integral_mono hjDint.norm (hb.integrable_rho.const_mul (Λ * (1 + C))) hjDρ).trans
      (le_of_eq (by rw [integral_const_mul, hb.integral_spatialDensity_eq_one, mul_one]))
  have hlip : ∀ y y', ‖fderiv ℝ j y - fderiv ℝ j y'‖ ≤ Λ * L * ‖y - y'‖ := fun y y' =>
    (current_fderiv_lipschitz hb hc' hg hg1 hg2 he y y').trans (le_of_eq (by rw [hL]; ring))
  have hHold : ∀ y y', ‖fderiv ℝ j y - fderiv ℝ j y'‖ ≤ (Λ * H) * ‖y - y'‖ ^ (1 / 2 : ℝ) := by
    intro y y'
    have hL0 : 0 ≤ L := by rw [hL]; positivity
    have hR10 : 0 ≤ R1 := by rw [hR1]; positivity
    by_cases h1 : ‖y - y'‖ ≤ 1
    · have := Real.self_le_rpow_of_le_one (norm_nonneg (y - y')) h1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
      refine (hlip y y').trans ?_
      calc Λ * L * ‖y - y'‖ ≤ Λ * L * ‖y - y'‖ ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ ≤ Λ * H * ‖y - y'‖ ^ (1 / 2 : ℝ) := by
            gcongr
            rw [hH]; linarith
    · have h2 : 1 ≤ ‖y - y'‖ ^ (1 / 2 : ℝ) :=
        Real.one_le_rpow (le_of_lt (not_le.1 h1)) (by norm_num)
      calc ‖fderiv ℝ j y - fderiv ℝ j y'‖ ≤ ‖fderiv ℝ j y‖ + ‖fderiv ℝ j y'‖ := norm_sub_le _ _
        _ ≤ Λ * R1 + Λ * R1 := add_le_add (hjD y) (hjD y')
        _ ≤ Λ * H * 1 := by rw [hH]; nlinarith
        _ ≤ Λ * H * ‖y - y'‖ ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left h2 (by rw [hH]; positivity)
  obtain ⟨hG2, hG2b⟩ := hCH ω j (Λ * R0) (Λ * R1) (Λ * H) hj1 hjint hjDint hjb' hjD hHold
  refine ⟨hG2, fun m hm x => ?_⟩
  have hk0' : k0 * Λ ≤ (|k0| + |k1| + |k2|) * Λ :=
    mul_le_mul_of_nonneg_right ((le_abs_self k0).trans (by linarith [abs_nonneg k1, abs_nonneg k2])) hΛ
  have hk1' : k1 * Λ ≤ (|k0| + |k1| + |k2|) * Λ :=
    mul_le_mul_of_nonneg_right ((le_abs_self k1).trans (by linarith [abs_nonneg k0, abs_nonneg k2])) hΛ
  have hk2' : k2 * Λ ≤ (|k0| + |k1| + |k2|) * Λ :=
    mul_le_mul_of_nonneg_right ((le_abs_self k2).trans (by linarith [abs_nonneg k0, abs_nonneg k1])) hΛ
  interval_cases m
  · rw [norm_iteratedFDeriv_zero]
    refine (norm_kernelConv_le_one ω hjint hjb' x).trans (le_trans ?_ hk0')
    rw [hk0]
    have : 4 * Real.pi * (Λ * R0) + ∫ y, |j y| ≤ (4 * Real.pi * R0 + 1) * Λ := by nlinarith
    calc |ω| * (4 * Real.pi * (Λ * R0) + ∫ y, |j y|) ≤ |ω| * ((4 * Real.pi * R0 + 1) * Λ) :=
          mul_le_mul_of_nonneg_left this (abs_nonneg ω)
      _ = |ω| * (4 * Real.pi * R0 + 1) * Λ := by ring
  · rw [norm_iteratedFDeriv_one]
    refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_).trans hk1'
    rw [fderiv_kernelConv_apply ω hj1 hjint hjDint hjb' hjD x v]
    have hbv : ∀ y, |fderiv ℝ j y v| ≤ Λ * R1 * ‖v‖ := fun y => by
      rw [← Real.norm_eq_abs]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hjD y) (norm_nonneg _))
    have hint_v := integrable_fderiv_apply hjDint v
    have hL1v : ∫ y, |fderiv ℝ j y v| ≤ ‖v‖ * (Λ * (1 + C)) := by
      refine (integral_mono hint_v.abs (hjDint.norm.mul_const ‖v‖) fun y => ?_).trans ?_
      · rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _
      · rw [integral_mul_const, mul_comm]
        exact mul_le_mul_of_nonneg_left hjDL1 (norm_nonneg _)
    refine (norm_kernelConv_le_one ω hint_v hbv x).trans ?_
    rw [hk1]
    have hv0 := norm_nonneg v
    have : 4 * Real.pi * (Λ * R1 * ‖v‖) + ∫ y, |fderiv ℝ j y v| ≤
        (4 * Real.pi * R1 + (1 + C)) * Λ * ‖v‖ := by nlinarith
    calc |ω| * (4 * Real.pi * (Λ * R1 * ‖v‖) + ∫ y, |fderiv ℝ j y v|)
        ≤ |ω| * ((4 * Real.pi * R1 + (1 + C)) * Λ * ‖v‖) :=
          mul_le_mul_of_nonneg_left this (abs_nonneg ω)
      _ = |ω| * (4 * Real.pi * R1 + (1 + C)) * Λ * ‖v‖ := by ring
  · refine (hG2b x).trans (le_trans ?_ hk2')
    rw [hk2]
    have hX : 0 ≤ Λ * R1 + Λ * H + ∫ z, ‖fderiv ℝ j z‖ := by
      have : 0 ≤ ∫ z, ‖fderiv ℝ j z‖ := integral_nonneg fun _ => norm_nonneg _
      have hR10 : 0 ≤ R1 := by rw [hR1]; positivity
      have hH0 : 0 ≤ H := by rw [hH, hL]; positivity
      positivity
    calc CH * |ω| * (Λ * R1 + Λ * H + ∫ z, ‖fderiv ℝ j z‖)
        ≤ |CH| * |ω| * (Λ * R1 + Λ * H + ∫ z, ‖fderiv ℝ j z‖) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self CH) (abs_nonneg ω)) hX
      _ ≤ |CH| * |ω| * ((R1 + H + (1 + C)) * Λ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith
      _ = |CH| * |ω| * (R1 + H + (1 + C)) * Λ := by ring

/-- **Poisson estimates for the adjoint source** (A.S5.9, rev4 L806-808): for `g ∈ C²` with
`‖∇^k g‖ ≤ Λ` (`k ≤ 2`) and `VPBounds ω f r c' C`, the source
`A(x) = ∫ ⟪K(z'.1 - x), ∇_v g(z')⟫ f_r(z') dz'` is `C²` with `‖∇^k A‖ ≤ C_A Λ` (`k ≤ 2`),
`C_A` depending only on `ω, c', C`. -/
theorem adjointSourceAux_C2b (ω c' C : ℝ) (hc' : 0 < c') :
    ∃ CA : ℝ, 0 ≤ CA ∧ ∀ (f : ℝ → Phase → ℝ) (r : ℝ), VPBounds ω f r c' C →
      ∀ (g : Phase → ℝ) (Λ : ℝ), ContDiff ℝ 2 g →
      (∀ k : ℕ, k ≤ 2 → ∀ z, ‖iteratedFDeriv ℝ k g z‖ ≤ Λ) →
      ContDiff ℝ 2 (fun x => ∫ z', inner ℝ (coulombKernel ω (z'.1 - x))
        (velGrad (fderiv ℝ g z')) * f r z') ∧
      ∀ k : ℕ, k ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ k (fun x => ∫ z', inner ℝ
        (coulombKernel ω (z'.1 - x)) (velGrad (fderiv ℝ g z')) * f r z') x‖ ≤ CA * Λ := by
  obtain ⟨Kb, hKb, hK⟩ := kernelConv_current_C2b ω c' C hc'
  refine ⟨3 * Kb, by positivity, fun f r hb g Λ hg hgb => ?_⟩
  have hg1 : ∀ z, ‖fderiv ℝ g z‖ ≤ Λ := fun z => by
    simpa [norm_iteratedFDeriv_one] using hgb 1 (by norm_num) z
  have hg2 : ∀ z, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ Λ := fun z => by
    have := hgb 2 le_rfl z
    rwa [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at this
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hg1 0)
  set b := EuclideanSpace.basisFun (Fin 3) ℝ with hbdef
  set G : Fin 3 → Pos → Pos := fun k =>
    kernelConv ω (fun y => ∫ w, fderiv ℝ g (y, w) (0, b k) * f r (y, w)) with hGdef
  have hG : ∀ k, ContDiff ℝ 2 (G k) ∧ ∀ m ≤ 2, ∀ x, ‖iteratedFDeriv ℝ m (G k) x‖ ≤ Kb * Λ :=
    fun k => hK f r hb g Λ hg hg1 hg2 (b k) (b.norm_eq_one k).le
  have hA : (fun x => ∫ z', inner ℝ (coulombKernel ω (z'.1 - x))
      (velGrad (fderiv ℝ g z')) * f r z') = -(fun x => ∑ k, (innerSL ℝ (b k)) (G k x)) := by
    funext x
    rw [adjointSourceAux_eq hb hc' hg hg1 hg2 x]
    simp only [hGdef, Pi.neg_apply, innerSL_apply_apply]
    rfl
  have hcomp : ∀ k, ContDiff ℝ 2 (fun x => (innerSL ℝ (b k)) (G k x)) := fun k =>
    (innerSL ℝ (b k)).contDiff.comp (hG k).1
  rw [hA]
  refine ⟨(ContDiff.sum fun k _ => hcomp k).neg, fun m hm x => ?_⟩
  rw [iteratedFDeriv_neg_apply, norm_neg,
    iteratedFDeriv_sum (fun k _ => (hcomp k).of_le (by exact_mod_cast hm)), Finset.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k, ‖iteratedFDeriv ℝ m (fun x => (innerSL ℝ (b k)) (G k x)) x‖
      ≤ ∑ _k : Fin 3, Kb * Λ := Finset.sum_le_sum fun k _ => by
        refine ((innerSL ℝ (b k)).norm_iteratedFDeriv_comp_left (hG k).1.contDiffAt
          (by exact_mod_cast hm)).trans ?_
        rw [innerSL_apply_norm, b.norm_eq_one, one_mul]
        exact (hG k).2 m hm x
    _ = 3 * Kb * Λ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end CoulombCutoff
