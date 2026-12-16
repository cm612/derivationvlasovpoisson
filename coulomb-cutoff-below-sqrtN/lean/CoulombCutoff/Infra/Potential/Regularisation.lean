module

public import CoulombCutoff.Infra.Potential.RegularisationKernel

/-!
# Regularised potentials `K_ε ∗ ρ` and the uniform Hölder bound of their gradients

Infrastructure I3, node A.I3.5 (PLAN §3), convolution part (c), (d), (e) of the plan for
`exists_regularisation` (rev4 L279-295; Gilbarg--Trudinger Lemma 4.4), with `ω = 1`.
For `ρ ∈ L¹`, `|ρ| ≤ R`, `|ρ(x) - ρ(y)| ≤ H |x - y|^α`, `0 < α < 1`:
* `regPot ε ρ = K_ε ∗ ρ` has derivative `regGrad ε ρ = (∇K_ε) ∗ ρ`, which is continuous;
* `‖K ∗ ρ - K_ε ∗ ρ‖ ≤ 8π R ε`;
* Cauchy: `‖(∇K_ε - ∇K_δ) ∗ ρ‖ ≤ A H δ^α` for `ε ≤ δ` (zero mean of `∇K_ε - ∇K_δ`);
* Hölder: `‖∇K_ε ∗ ρ (x) - ∇K_ε ∗ ρ (y)‖ ≤ C (H + ‖ρ‖₁) |x - y|^α` for `ε ≤ 1`.

Route for the Hölder bound (differs from the paper's split at `2|x - y|` with spherical
cancellation): with `r = |x - y|`, for `r > 1/2` use the sup bound; otherwise compare `∇K_ε` with
`∇K_δ`, `δ = max(ε, 2r)` (Cauchy bound, `≲ H r^α`), write `∇K_δ = (∇K_δ - ∇K_1) + ∇K_1`, use that
`∇K_δ - ∇K_1` has zero mean to subtract `ρ(x)`, and the mean value bound
`|∇K_δ(z) - ∇K_δ(z - h)| ≲ r (δ + |z|)⁻⁴` (valid since `2r ≤ δ`); `∫ |z|^α (δ + |z|)⁻⁴ ≲ δ^{α-1}`.
The smooth part `∇K_1 ∗ ρ` is Lipschitz with constant `≲ ‖ρ‖₁`.

Main declarations: `regPot`, `regGrad`, `hasFDerivAt_regPot`, `continuous_regGrad`,
`norm_kernelConv_sub_regPot_le`, `exists_regGrad_cauchy`, `exists_regGrad_holder`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Metric

/-- The regularised potential `K_ε ∗ ρ (x) = ∫ ρ(w) K_ε(x - w) dw` (`ω = 1`). -/
noncomputable def regPot (ε : ℝ) (ρ : Pos → ℝ) (x : Pos) : Pos :=
  ∫ w, ρ w • regKernel ε (x - w)

/-- The regularised field gradient `(∇K_ε) ∗ ρ (x) = ∫ ρ(w) ∇K_ε(x - w) dw` (`ω = 1`). -/
noncomputable def regGrad (ε : ℝ) (ρ : Pos → ℝ) (x : Pos) : Pos →L[ℝ] Pos :=
  ∫ w, ρ w • fderiv ℝ (regKernel ε) (x - w)

/-- From `a (ε + t)ⁿ ≤ C` to `a ≤ C ε⁻ⁿ`. -/
lemma le_mul_inv_pow_of_mul_add_pow_le {a C ε t : ℝ} {n : ℕ} (hε : 0 < ε) (ht : 0 ≤ t)
    (ha : 0 ≤ a) (h : a * (ε + t) ^ n ≤ C) : a ≤ C * (ε ^ n)⁻¹ := by
  rw [le_mul_inv_iff₀ (by positivity)]
  calc a * ε ^ n ≤ a * (ε + t) ^ n := by gcongr; linarith
    _ ≤ C := h

/-- From `a (ε + t)ⁿ ≤ C` to `a ≤ C t⁻ⁿ`. -/
lemma le_mul_inv_pow_of_mul_add_pow_le' {a C ε t : ℝ} {n : ℕ} (hε : 0 ≤ ε) (ht : 0 < t)
    (ha : 0 ≤ a) (h : a * (ε + t) ^ n ≤ C) : a ≤ C * (t ^ n)⁻¹ := by
  rw [le_mul_inv_iff₀ (by positivity)]
  calc a * t ^ n ≤ a * (ε + t) ^ n := by gcongr; linarith
    _ ≤ C := h

/-- A Hölder constant is nonnegative. -/
lemma holder_const_nonneg {ρ : Pos → ℝ} {H α : ℝ}
    (hH : ∀ x y, |ρ x - ρ y| ≤ H * ‖x - y‖ ^ α) : 0 ≤ H := by
  obtain ⟨v, hv⟩ := exists_ne (0 : Pos)
  have h1 := hH v 0
  have h2 : 0 < ‖v - 0‖ ^ α := Real.rpow_pos_of_pos (by simpa using hv) _
  by_contra hneg
  push Not at hneg
  have : H * ‖v - 0‖ ^ α < 0 := mul_neg_of_neg_of_pos hneg h2
  linarith [abs_nonneg (ρ v - ρ 0)]

/-- `∇K_ε = ∇K` outside `B̄_{2ε}`. -/
lemma fderiv_regKernel_eq {ε : ℝ} (hε : 0 < ε) {z : Pos} (hz : 2 * ε < ‖z‖) :
    fderiv ℝ (regKernel ε) z = fderiv ℝ (coulombKernel 1) z := by
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
    (show z ∈ {w : Pos | 2 * ε < ‖w‖} from hz)] with w hw
  exact regKernel_eq_of_le hε (le_of_lt hw)

/-- `‖∇K_ε‖ ≤ C₁ ε⁻³`. -/
lemma norm_fderiv_regKernel_le {C₁ ε : ℝ} (hε : 0 < ε)
    (hC₁ : ∀ z, ‖fderiv ℝ (regKernel ε) z‖ * (ε + ‖z‖) ^ 3 ≤ C₁) (z : Pos) :
    ‖fderiv ℝ (regKernel ε) z‖ ≤ C₁ * (ε ^ 3)⁻¹ :=
  le_mul_inv_pow_of_mul_add_pow_le hε (norm_nonneg z) (norm_nonneg _) (hC₁ z)

/-- Integrability of `w ↦ ρ(w) K_ε(x - w)`. -/
lemma integrable_regPot_integrand (ε : ℝ) {ρ : Pos → ℝ} (hint : Integrable ρ) (x : Pos) :
    Integrable (fun w => ρ w • regKernel ε (x - w)) :=
  Integrable.smul_bdd (f := fun w => regKernel ε (x - w)) hint (ε⁻¹ ^ 2)
    ((contDiff_regKernel ε).continuous.comp
      ((continuous_const (y := x)).sub continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => norm_regKernel_le ε _)

/-- Integrability of `w ↦ ρ(w) ∇K_ε(x - w)`. -/
lemma integrable_regGrad_integrand {C₁ ε : ℝ} (hε : 0 < ε)
    (hC₁ : ∀ z, ‖fderiv ℝ (regKernel ε) z‖ * (ε + ‖z‖) ^ 3 ≤ C₁) {ρ : Pos → ℝ}
    (hint : Integrable ρ) (x : Pos) :
    Integrable (fun w => ρ w • fderiv ℝ (regKernel ε) (x - w)) :=
  Integrable.smul_bdd (f := fun w => fderiv ℝ (regKernel ε) (x - w)) hint (C₁ * (ε ^ 3)⁻¹)
    ((continuous_fderiv_regKernel ε).comp
      ((continuous_const (y := x)).sub continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => norm_fderiv_regKernel_le hε hC₁ _)

/-- Integrability of `z ↦ ρ(x - z) ∇K_ε(z)`. -/
lemma integrable_regGrad_integrand' {C₁ ε : ℝ} (hε : 0 < ε)
    (hC₁ : ∀ z, ‖fderiv ℝ (regKernel ε) z‖ * (ε + ‖z‖) ^ 3 ≤ C₁) {ρ : Pos → ℝ}
    (hint : Integrable ρ) (x : Pos) :
    Integrable (fun z => ρ (x - z) • fderiv ℝ (regKernel ε) z) :=
  Integrable.smul_bdd (f := fderiv ℝ (regKernel ε)) (hint.comp_sub_left x) (C₁ * (ε ^ 3)⁻¹)
    (continuous_fderiv_regKernel ε).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => norm_fderiv_regKernel_le hε hC₁ _)

/-- `regGrad` in the difference variable: `∫ ρ(x - z) ∇K_ε(z) dz`. -/
lemma regGrad_eq (ε : ℝ) (ρ : Pos → ℝ) (x : Pos) :
    regGrad ε ρ x = ∫ z, ρ (x - z) • fderiv ℝ (regKernel ε) z := by
  rw [regGrad, ← integral_sub_left_eq_self
    (fun z => ρ (x - z) • fderiv ℝ (regKernel ε) z) volume x]
  simp

/-- `K_ε ∗ ρ` has derivative `(∇K_ε) ∗ ρ` (dominated convergence; `∇K_ε` bounded, `ρ ∈ L¹`). -/
lemma hasFDerivAt_regPot {ε : ℝ} (hε : 0 < ε) {ρ : Pos → ℝ} (hint : Integrable ρ) (x : Pos) :
    HasFDerivAt (regPot ε ρ) (regGrad ε ρ x) x := by
  obtain ⟨C₁, C₂, -, -, hC⟩ := exists_regKernel_bounds
  have hC₁ : ∀ z, ‖fderiv ℝ (regKernel ε) z‖ * (ε + ‖z‖) ^ 3 ≤ C₁ := fun z => (hC ε hε z).1
  have hKd := differentiable_regKernel ε
  have hKc := continuous_fderiv_regKernel ε
  let F : Pos → Pos → Pos := fun x w => ρ w • regKernel ε (x - w)
  let F' : Pos → Pos → Pos →L[ℝ] Pos := fun x w => ρ w • fderiv ℝ (regKernel ε) (x - w)
  have hbound : ∀ x w, ‖F' x w‖ ≤ ‖ρ w‖ * (C₁ * (ε ^ 3)⁻¹) := fun x w => by
    simp only [F']
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_fderiv_regKernel_le hε hC₁ _) (norm_nonneg _)
  have hFmeas : ∀ x, AEStronglyMeasurable (F x) volume := fun x =>
    hint.aestronglyMeasurable.smul
      ((contDiff_regKernel ε).continuous.comp
        ((continuous_const (y := x)).sub continuous_id)).aestronglyMeasurable
  have hF'meas : AEStronglyMeasurable (F' x) volume :=
    hint.aestronglyMeasurable.smul
      (hKc.comp ((continuous_const (y := x)).sub continuous_id)).aestronglyMeasurable
  have hD := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume) (F := F) (F' := F')
    (bound := fun w => ‖ρ w‖ * (C₁ * (ε ^ 3)⁻¹)) (x₀ := x) (s := Set.univ) Filter.univ_mem
    (Filter.Eventually.of_forall hFmeas) (integrable_regPot_integrand ε hint x) hF'meas
    (Filter.Eventually.of_forall fun w x' _ => hbound x' w) (hint.norm.mul_const _)
    (Filter.Eventually.of_forall fun w x' _ => by
      have h1 : HasFDerivAt (fun x' : Pos => x' - w) (ContinuousLinearMap.id ℝ Pos) x' :=
        (hasFDerivAt_id x').sub_const w
      have h2 := (hKd (x' - w)).hasFDerivAt.comp x' h1
      exact h2.const_smul (ρ w))
  exact hD

/-- `(∇K_ε) ∗ ρ` is continuous (dominated convergence). -/
lemma continuous_regGrad {ε : ℝ} (hε : 0 < ε) {ρ : Pos → ℝ} (hint : Integrable ρ) :
    Continuous (regGrad ε ρ) := by
  obtain ⟨C₁, C₂, -, -, hC⟩ := exists_regKernel_bounds
  have hC₁ : ∀ z, ‖fderiv ℝ (regKernel ε) z‖ * (ε + ‖z‖) ^ 3 ≤ C₁ := fun z => (hC ε hε z).1
  have hKc := continuous_fderiv_regKernel ε
  refine continuous_of_dominated (bound := fun w => ‖ρ w‖ * (C₁ * (ε ^ 3)⁻¹))
    (fun x => hint.aestronglyMeasurable.smul
      (hKc.comp ((continuous_const (y := x)).sub continuous_id)).aestronglyMeasurable)
    (fun x => Filter.Eventually.of_forall fun w => ?_) (hint.norm.mul_const _)
    (Filter.Eventually.of_forall fun w => by
      have := hKc
      fun_prop)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (norm_fderiv_regKernel_le hε hC₁ _) (norm_nonneg _)

/-- (e) `‖K ∗ ρ - K_ε ∗ ρ‖ ≤ 8π R ε` (`K - K_ε` is supported in `B_{2ε}`, `|K - K_ε| ≤ |K|`). -/
lemma norm_kernelConv_sub_regPot_le {ε : ℝ} (hε : 0 < ε) {ρ : Pos → ℝ} {R : ℝ}
    (hint : Integrable ρ) (hR : ∀ x, |ρ x| ≤ R) (x : Pos) :
    ‖kernelConv 1 ρ x - regPot ε ρ x‖ ≤ 8 * Real.pi * R * ε := by
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR 0)
  have h2ε : 0 < 2 * ε := by positivity
  rw [kernelConv, regPot, ← integral_sub (integrable_kernelConv_integrand 1 hint hR x)
    (integrable_regPot_integrand ε hint x)]
  have hb := (aux_near_int 1 h2ε x).const_mul R
  refine (norm_integral_le_of_norm_le hb (Filter.Eventually.of_forall fun w => ?_)).trans ?_
  · rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    by_cases hw : w ∈ ball x (2 * ε)
    · rw [Set.indicator_of_mem hw, Pi.one_apply, mul_one]
      have e : coulombKernel 1 (x - w) - regKernel ε (x - w) =
          kcut (ε⁻¹ • (x - w)) • coulombKernel 1 (x - w) := by
        rw [regKernel_eq_cutoff hε, sub_smul, one_smul, sub_sub_cancel]
      rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg kcut.nonneg]
      calc |ρ w| * (kcut (ε⁻¹ • (x - w)) * ‖coulombKernel 1 (x - w)‖)
          ≤ R * (1 * ‖coulombKernel 1 (x - w)‖) :=
            mul_le_mul (hR w) (mul_le_mul_of_nonneg_right kcut.le_one (norm_nonneg _))
              (mul_nonneg kcut.nonneg (norm_nonneg _)) hR0
        _ = R * ‖coulombKernel 1 (x - w)‖ := by ring
    · rw [Set.indicator_of_notMem hw, mul_zero, mul_zero]
      have : 2 * ε ≤ ‖x - w‖ := by
        simpa [mem_ball, dist_eq_norm, norm_sub_rev, not_lt] using hw
      rw [regKernel_eq_of_le hε this, sub_self, norm_zero, mul_zero]
  · rw [integral_const_mul, aux_near_integral 1 h2ε x, abs_one]
    linarith

/-- Subtracting `ρ(x)` against a kernel of zero mean. -/
lemma integral_smul_sub_eq {D : Pos → Pos →L[ℝ] Pos} (hD : Integrable D) (h0 : ∫ z, D z = 0)
    {ρ : Pos → ℝ} {R : ℝ} (hint : Integrable ρ) (hR : ∀ x, |ρ x| ≤ R) (x : Pos) :
    ∫ z, ρ (x - z) • D z = ∫ z, (ρ (x - z) - ρ x) • D z := by
  have h1 : Integrable (fun z => ρ (x - z) • D z) :=
    Integrable.bdd_smul (f := D) (φ := fun z => ρ (x - z)) hD R
      (hint.comp_sub_left x).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hR _)
  have h2 : Integrable (fun z => ρ x • D z) := hD.smul (ρ x)
  have e : ∀ z, (ρ (x - z) - ρ x) • D z = ρ (x - z) • D z - ρ x • D z := fun z => by
    ext v
    simp [sub_smul]
  have h3 : ∫ z, ρ x • D z = 0 := by
    have : ∫ z, ρ x • D z = ρ x • ∫ z, D z := integral_smul (ρ x) D
    rw [this, h0]
    ext v
    simp
  simp_rw [e]
  rw [integral_sub h1 h2, h3, sub_zero]

/-- (c) Cauchy estimate: for `0 < ε ≤ δ`, `‖(∇K_ε - ∇K_δ) ∗ ρ (x)‖ ≤ 2 C₁ H 4π (3δ)^α / α`. -/
lemma norm_regGrad_sub_le {α : ℝ} (hα0 : 0 < α) {C₁ : ℝ} (hC₁0 : 0 ≤ C₁)
    (hC₁ : ∀ ε, 0 < ε → ∀ z, ‖fderiv ℝ (regKernel ε) z‖ * (ε + ‖z‖) ^ 3 ≤ C₁)
    {ρ : Pos → ℝ} {R H : ℝ} (hint : Integrable ρ) (hR : ∀ x, |ρ x| ≤ R) (hH0 : 0 ≤ H)
    (hH : ∀ x y, |ρ x - ρ y| ≤ H * ‖x - y‖ ^ α) {ε δ : ℝ} (hε : 0 < ε) (hεδ : ε ≤ δ)
    (x : Pos) :
    ‖regGrad ε ρ x - regGrad δ ρ x‖ ≤ 2 * C₁ * H * (4 * Real.pi * (3 * δ) ^ α / α) := by
  have hδ : 0 < δ := hε.trans_le hεδ
  rw [regGrad_eq, regGrad_eq, ← integral_sub (integrable_regGrad_integrand' hε (hC₁ ε hε) hint x)
    (integrable_regGrad_integrand' hδ (hC₁ δ hδ) hint x)]
  have e : ∀ z : Pos, ρ (x - z) • fderiv ℝ (regKernel ε) z - ρ (x - z) • fderiv ℝ (regKernel δ) z
      = ρ (x - z) • (fderiv ℝ (regKernel ε) z - fderiv ℝ (regKernel δ) z) :=
    fun z => (smul_sub _ _ _).symm
  simp_rw [e]
  rw [integral_smul_sub_eq (integrable_fderiv_regKernel_sub hε hδ)
    (integral_fderiv_regKernel_sub hε hδ) hint hR x]
  have h3δ : 0 < 3 * δ := by positivity
  have hb : Integrable (fun z : Pos => 2 * C₁ * H *
      (ball (0 : Pos) (3 * δ)).indicator (fun z => ‖z‖ ^ (-(3 - α))) z) :=
    ((integrable_indicator_iff measurableSet_ball).mpr
      (integrableOn_rpow_norm_ball (s := 3 - α) (by linarith) h3δ)).const_mul _
  have hval : ∫ z : Pos, 2 * C₁ * H *
      (ball (0 : Pos) (3 * δ)).indicator (fun z => ‖z‖ ^ (-(3 - α))) z =
      2 * C₁ * H * (4 * Real.pi * (3 * δ) ^ α / α) := by
    rw [integral_const_mul, integral_indicator measurableSet_ball,
      integral_rpow_norm_ball (by linarith) h3δ, sub_sub_cancel]
  refine (norm_integral_le_of_norm_le hb (Filter.Eventually.of_forall fun z => ?_)).trans hval.le
  have hnn : 0 ≤ 2 * C₁ * H *
      (ball (0 : Pos) (3 * δ)).indicator (fun z => ‖z‖ ^ (-(3 - α))) z :=
    mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => by positivity) _)
  by_cases hz3 : 3 * δ ≤ ‖z‖
  · have h1 : fderiv ℝ (regKernel ε) z - fderiv ℝ (regKernel δ) z = 0 := by
      rw [fderiv_regKernel_eq hε (by linarith), fderiv_regKernel_eq hδ (by linarith), sub_self]
    rw [h1, norm_smul, norm_zero, mul_zero]
    exact hnn
  · by_cases hz0 : z = 0
    · subst hz0
      rw [sub_zero, sub_self, norm_smul, norm_zero, zero_mul]
      exact hnn
    · push Not at hz3
      have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      rw [Set.indicator_of_mem (mem_ball_zero_iff.mpr hz3), norm_smul, Real.norm_eq_abs]
      have hρ : |ρ (x - z) - ρ x| ≤ H * ‖z‖ ^ α := by
        have := hH (x - z) x
        rwa [sub_sub_cancel_left, norm_neg] at this
      have hD : ‖fderiv ℝ (regKernel ε) z - fderiv ℝ (regKernel δ) z‖ ≤
          2 * C₁ * (‖z‖ ^ 3)⁻¹ := by
        have a := le_mul_inv_pow_of_mul_add_pow_le' hε.le hzpos (norm_nonneg _) (hC₁ ε hε z)
        have b := le_mul_inv_pow_of_mul_add_pow_le' hδ.le hzpos (norm_nonneg _) (hC₁ δ hδ z)
        linarith [norm_sub_le (fderiv ℝ (regKernel ε) z) (fderiv ℝ (regKernel δ) z)]
      calc |ρ (x - z) - ρ x| * ‖fderiv ℝ (regKernel ε) z - fderiv ℝ (regKernel δ) z‖
          ≤ (H * ‖z‖ ^ α) * (2 * C₁ * (‖z‖ ^ 3)⁻¹) :=
            mul_le_mul hρ hD (norm_nonneg _) (by positivity)
        _ = 2 * C₁ * H * ‖z‖ ^ (-(3 - α)) := by
            rw [Real.rpow_neg hzpos.le, Real.rpow_sub hzpos, Real.rpow_ofNat]
            field_simp

/-- `‖(∇K_1) ∗ ρ‖ ≤ C₁ ‖ρ‖₁`. -/
lemma norm_regGrad_one_le {C₁ : ℝ}
    (hC₁ : ∀ z, ‖fderiv ℝ (regKernel 1) z‖ * (1 + ‖z‖) ^ 3 ≤ C₁) {ρ : Pos → ℝ}
    (hint : Integrable ρ) (x : Pos) :
    ‖regGrad 1 ρ x‖ ≤ C₁ * ∫ w, |ρ w| := by
  have hb : Integrable (fun w => |ρ w| * C₁) := hint.abs.mul_const C₁
  refine (norm_integral_le_of_norm_le hb (Filter.Eventually.of_forall fun w => ?_)).trans ?_
  · rw [norm_smul, Real.norm_eq_abs]
    have := norm_fderiv_regKernel_le one_pos hC₁ (x - w)
    rw [one_pow, inv_one, mul_one] at this
    exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
  · rw [integral_mul_const, mul_comm]

/-- Sup bound: for `0 < ε ≤ 1`, `‖(∇K_ε) ∗ ρ‖ ≤ 2 C₁ H 4π 3^α / α + C₁ ‖ρ‖₁`. -/
lemma norm_regGrad_le {α : ℝ} (hα0 : 0 < α) {C₁ : ℝ} (hC₁0 : 0 ≤ C₁)
    (hC₁ : ∀ ε, 0 < ε → ∀ z, ‖fderiv ℝ (regKernel ε) z‖ * (ε + ‖z‖) ^ 3 ≤ C₁)
    {ρ : Pos → ℝ} {R H : ℝ} (hint : Integrable ρ) (hR : ∀ x, |ρ x| ≤ R) (hH0 : 0 ≤ H)
    (hH : ∀ x y, |ρ x - ρ y| ≤ H * ‖x - y‖ ^ α) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (x : Pos) :
    ‖regGrad ε ρ x‖ ≤ 2 * C₁ * H * (4 * Real.pi * 3 ^ α / α) + C₁ * ∫ w, |ρ w| := by
  have h1 := norm_regGrad_sub_le hα0 hC₁0 hC₁ hint hR hH0 hH hε hε1 x
  rw [mul_one] at h1
  have h2 := norm_regGrad_one_le (hC₁ 1 one_pos) hint x
  calc ‖regGrad ε ρ x‖ = ‖(regGrad ε ρ x - regGrad 1 ρ x) + regGrad 1 ρ x‖ := by
        rw [sub_add_cancel]
    _ ≤ ‖regGrad ε ρ x - regGrad 1 ρ x‖ + ‖regGrad 1 ρ x‖ := norm_add_le _ _
    _ ≤ _ := add_le_add h1 h2

/-- `(∇K_1) ∗ ρ` is Lipschitz with constant `C₂ ‖ρ‖₁`. -/
lemma norm_regGrad_one_sub_le {C₁ C₂ : ℝ}
    (hC₁ : ∀ z, ‖fderiv ℝ (regKernel 1) z‖ * (1 + ‖z‖) ^ 3 ≤ C₁)
    (hC₂ : ∀ z, ‖fderiv ℝ (fderiv ℝ (regKernel 1)) z‖ * (1 + ‖z‖) ^ 4 ≤ C₂) {ρ : Pos → ℝ}
    (hint : Integrable ρ) (x y : Pos) :
    ‖regGrad 1 ρ x - regGrad 1 ρ y‖ ≤ C₂ * ‖x - y‖ * ∫ w, |ρ w| := by
  have hL : ∀ a b : Pos,
      ‖fderiv ℝ (regKernel 1) a - fderiv ℝ (regKernel 1) b‖ ≤ C₂ * ‖a - b‖ := fun a b => by
    refine convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun u _ => differentiable_fderiv_regKernel 1 u) (fun u _ => ?_) (Set.mem_univ b)
      (Set.mem_univ a)
    have := le_mul_inv_pow_of_mul_add_pow_le one_pos (norm_nonneg u)
      (ContinuousLinearMap.opNorm_nonneg _) (hC₂ u)
    rwa [one_pow, inv_one, mul_one] at this
  rw [regGrad, regGrad, ← integral_sub (integrable_regGrad_integrand one_pos hC₁ hint x)
    (integrable_regGrad_integrand one_pos hC₁ hint y)]
  have hb : Integrable (fun w => |ρ w| * (C₂ * ‖x - y‖)) := hint.abs.mul_const _
  refine (norm_integral_le_of_norm_le hb (Filter.Eventually.of_forall fun w => ?_)).trans ?_
  · have e : ρ w • fderiv ℝ (regKernel 1) (x - w) - ρ w • fderiv ℝ (regKernel 1) (y - w) =
        ρ w • (fderiv ℝ (regKernel 1) (x - w) - fderiv ℝ (regKernel 1) (y - w)) :=
      (smul_sub _ _ _).symm
    rw [e, norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have := hL (x - w) (y - w)
    rwa [sub_sub_sub_cancel_right] at this
  · rw [integral_mul_const]
    linarith [show (∫ w, |ρ w|) * (C₂ * ‖x - y‖) = C₂ * ‖x - y‖ * ∫ w, |ρ w| by ring]

/-- (d) Hölder bound at the matched scale: for `0 < δ ≤ 1` and `2|x - y| ≤ δ`,
`‖∇K_δ ∗ ρ (x) - ∇K_δ ∗ ρ (y)‖ ≤ 32 C₂ H |x - y| δ^{α-1} I + C₂ |x - y| ‖ρ‖₁`,
`I = ∫ (1 + |w|)^{-(4-α)}`. -/
lemma norm_regGrad_sub_le_of_two_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {C₁ C₂ : ℝ}
    (hC₂0 : 0 ≤ C₂)
    (hC₁ : ∀ ε, 0 < ε → ∀ z, ‖fderiv ℝ (regKernel ε) z‖ * (ε + ‖z‖) ^ 3 ≤ C₁)
    (hC₂ : ∀ ε, 0 < ε → ∀ z, ‖fderiv ℝ (fderiv ℝ (regKernel ε)) z‖ * (ε + ‖z‖) ^ 4 ≤ C₂)
    {ρ : Pos → ℝ} {R H : ℝ} (hint : Integrable ρ) (hR : ∀ x, |ρ x| ≤ R) (hH0 : 0 ≤ H)
    (hH : ∀ x y, |ρ x - ρ y| ≤ H * ‖x - y‖ ^ α) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {x y : Pos} (hxy : 2 * ‖x - y‖ ≤ δ) :
    ‖regGrad δ ρ x - regGrad δ ρ y‖ ≤
      32 * C₂ * H * ‖x - y‖ * δ ^ (α - 1) * (∫ w : Pos, (1 + ‖w‖) ^ (-(4 - α))) +
        C₂ * ‖x - y‖ * ∫ w, |ρ w| := by
  obtain ⟨h, hh⟩ : ∃ h, h = x - y := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Pos → Pos →L[ℝ] Pos,
      D = fun z => fderiv ℝ (regKernel δ) z - fderiv ℝ (regKernel 1) z := ⟨_, rfl⟩
  have hDi : Integrable D := hD ▸ integrable_fderiv_regKernel_sub hδ one_pos
  have hD0 : ∫ z, D z = 0 := hD ▸ integral_fderiv_regKernel_sub hδ one_pos
  have hDhi : Integrable (fun z => D (z - h)) := hDi.comp_sub_right h
  have hDh0 : ∫ z, D (z - h) = 0 := by
    rw [integral_sub_right_eq_self (fun z => D z) h]
    exact hD0
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR 0)
  have hbd : ∀ z, ‖ρ (x - z) - ρ x‖ ≤ 2 * R := fun z => by
    rw [Real.norm_eq_abs]
    linarith [abs_sub (ρ (x - z)) (ρ x), hR (x - z), hR x]
  have hmeas : AEStronglyMeasurable (fun z => ρ (x - z) - ρ x) volume :=
    (hint.comp_sub_left x).aestronglyMeasurable.sub aestronglyMeasurable_const
  have int1 : Integrable (fun z => (ρ (x - z) - ρ x) • D z) :=
    Integrable.bdd_smul (f := D) (φ := fun z => ρ (x - z) - ρ x) hDi (2 * R) hmeas
      (Filter.Eventually.of_forall hbd)
  have int2 : Integrable (fun z => (ρ (x - z) - ρ x) • D (z - h)) :=
    Integrable.bdd_smul (f := fun z => D (z - h)) (φ := fun z => ρ (x - z) - ρ x) hDhi (2 * R)
      hmeas (Filter.Eventually.of_forall hbd)
  have hAx : regGrad δ ρ x - regGrad 1 ρ x = ∫ z, (ρ (x - z) - ρ x) • D z := by
    rw [regGrad_eq, regGrad_eq, ← integral_sub (integrable_regGrad_integrand' hδ (hC₁ δ hδ) hint x)
      (integrable_regGrad_integrand' one_pos (hC₁ 1 one_pos) hint x),
      ← integral_smul_sub_eq hDi hD0 hint hR x]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [hD]
    exact (smul_sub _ _ _).symm
  have hAy : regGrad δ ρ y - regGrad 1 ρ y = ∫ z, (ρ (x - z) - ρ x) • D (z - h) := by
    rw [regGrad_eq, regGrad_eq, ← integral_sub (integrable_regGrad_integrand' hδ (hC₁ δ hδ) hint y)
      (integrable_regGrad_integrand' one_pos (hC₁ 1 one_pos) hint y)]
    have e1 : ∫ z, (ρ (y - z) • fderiv ℝ (regKernel δ) z - ρ (y - z) • fderiv ℝ (regKernel 1) z)
        = ∫ z, ρ (y - z) • D z :=
      integral_congr_ae (Filter.Eventually.of_forall fun z => by
        simp only [hD]
        exact (smul_sub _ _ _).symm)
    rw [e1, ← integral_sub_right_eq_self (fun z => ρ (y - z) • D z) h,
      ← integral_smul_sub_eq hDhi hDh0 hint hR x]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    have : y - (z - h) = x - z := by rw [hh]; abel
    simp only [this]
  have hdecomp : regGrad δ ρ x - regGrad δ ρ y =
      ((regGrad δ ρ x - regGrad 1 ρ x) - (regGrad δ ρ y - regGrad 1 ρ y)) +
        (regGrad 1 ρ x - regGrad 1 ρ y) := by abel
  rw [hdecomp, hAx, hAy, ← integral_sub int1 int2]
  refine (norm_add_le _ _).trans (add_le_add ?_
    (norm_regGrad_one_sub_le (hC₁ 1 one_pos) (hC₂ 1 one_pos) hint x y))
  have hbi : Integrable (fun z : Pos => 32 * C₂ * H * ‖h‖ * (δ + ‖z‖) ^ (-(4 - α))) :=
    (integrable_add_norm_rpow hα1 hδ).const_mul _
  have hval : ∫ z : Pos, 32 * C₂ * H * ‖h‖ * (δ + ‖z‖) ^ (-(4 - α)) =
      32 * C₂ * H * ‖x - y‖ * δ ^ (α - 1) * (∫ w : Pos, (1 + ‖w‖) ^ (-(4 - α))) := by
    rw [integral_const_mul, integral_add_norm_rpow hδ, hh]
    ring
  refine (norm_integral_le_of_norm_le hbi (Filter.Eventually.of_forall fun z => ?_)).trans hval.le
  have e : (ρ (x - z) - ρ x) • D z - (ρ (x - z) - ρ x) • D (z - h) =
      (ρ (x - z) - ρ x) • (D z - D (z - h)) := (smul_sub _ _ _).symm
  rw [e, norm_smul, Real.norm_eq_abs]
  have hp : 0 < δ + ‖z‖ := by positivity
  have hρ : |ρ (x - z) - ρ x| ≤ H * (δ + ‖z‖) ^ α := by
    have := hH (x - z) x
    rw [sub_sub_cancel_left, norm_neg] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hH0)
    exact Real.rpow_le_rpow (norm_nonneg _) (by linarith) hα0.le
  have hDd : ‖D z - D (z - h)‖ ≤ 32 * C₂ * ‖h‖ * ((δ + ‖z‖) ^ 4)⁻¹ := by
    rw [hD]
    have e2 : (fderiv ℝ (regKernel δ) z - fderiv ℝ (regKernel 1) z) -
        (fderiv ℝ (regKernel δ) (z - h) - fderiv ℝ (regKernel 1) (z - h)) =
        (fderiv ℝ (regKernel δ) z - fderiv ℝ (regKernel δ) (z - h)) -
          (fderiv ℝ (regKernel 1) z - fderiv ℝ (regKernel 1) (z - h)) := by abel
    simp only
    rw [e2]
    have a := norm_fderiv_regKernel_sub_le hδ (hC₂ δ hδ) (z := z) (h := h) (by rw [hh]; exact hxy)
    have b := norm_fderiv_regKernel_sub_le one_pos (hC₂ 1 one_pos) (z := z) (h := h)
      (by rw [hh]; linarith)
    have c : ((1 + ‖z‖) ^ 4)⁻¹ ≤ ((δ + ‖z‖) ^ 4)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ hp.le (by linarith) 4)
    have c' : 16 * C₂ * ‖h‖ * ((1 + ‖z‖) ^ 4)⁻¹ ≤ 16 * C₂ * ‖h‖ * ((δ + ‖z‖) ^ 4)⁻¹ :=
      mul_le_mul_of_nonneg_left c (by positivity)
    linarith [norm_sub_le (fderiv ℝ (regKernel δ) z - fderiv ℝ (regKernel δ) (z - h))
      (fderiv ℝ (regKernel 1) z - fderiv ℝ (regKernel 1) (z - h))]
  calc |ρ (x - z) - ρ x| * ‖D z - D (z - h)‖
      ≤ (H * (δ + ‖z‖) ^ α) * (32 * C₂ * ‖h‖ * ((δ + ‖z‖) ^ 4)⁻¹) :=
        mul_le_mul hρ hDd (norm_nonneg _) (by positivity)
    _ = 32 * C₂ * H * ‖h‖ * (δ + ‖z‖) ^ (-(4 - α)) := by
        rw [Real.rpow_neg hp.le, Real.rpow_sub hp, Real.rpow_ofNat]
        field_simp

/-- (c) Cauchy estimate, uniform form: there is `A` (depending only on `α`) with
`‖(∇K_ε - ∇K_δ) ∗ ρ‖ ≤ A H δ^α` for `0 < ε ≤ δ`. -/
theorem exists_regGrad_cauchy {α : ℝ} (hα0 : 0 < α) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (ρ : Pos → ℝ) (R H : ℝ), Integrable ρ → (∀ x, |ρ x| ≤ R) →
      (∀ x y, |ρ x - ρ y| ≤ H * ‖x - y‖ ^ α) → ∀ ε δ : ℝ, 0 < ε → ε ≤ δ → ∀ x,
        ‖regGrad ε ρ x - regGrad δ ρ x‖ ≤ A * H * δ ^ α := by
  obtain ⟨C₁, C₂, hC₁0, -, hC⟩ := exists_regKernel_bounds
  refine ⟨2 * C₁ * (4 * Real.pi * 3 ^ α / α), by positivity,
    fun ρ R H hint hR hH ε δ hε hεδ x => ?_⟩
  have := norm_regGrad_sub_le hα0 hC₁0 (fun ε hε z => (hC ε hε z).1) hint hR
    (holder_const_nonneg hH) hH hε hεδ x
  rw [Real.mul_rpow (by norm_num) (hε.le.trans hεδ)] at this
  calc _ ≤ _ := this
    _ = _ := by ring

/-- Bookkeeping: `a H t + b M t ≤ K (H + M) t` for `a, b ≤ K` and `H, M, t ≥ 0`. -/
lemma add_mul_le_of_le {a b K H M t : ℝ} (ha : a ≤ K) (hb : b ≤ K) (hH : 0 ≤ H) (hM : 0 ≤ M)
    (ht : 0 ≤ t) : a * H * t + b * M * t ≤ K * (H + M) * t := by
  have h1 : a * H * t ≤ K * H * t :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha hH) ht
  have h2 : b * M * t ≤ K * M * t :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hM) ht
  linarith [show K * (H + M) * t = K * H * t + K * M * t by ring]

/-- (d) Uniform Hölder bound: there is `K` (depending only on `α`) with
`‖∇K_ε ∗ ρ (x) - ∇K_ε ∗ ρ (y)‖ ≤ K (H + ‖ρ‖₁) |x - y|^α` for all `0 < ε ≤ 1`. -/
theorem exists_regGrad_holder {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ρ : Pos → ℝ) (R H : ℝ), Integrable ρ → (∀ x, |ρ x| ≤ R) →
      (∀ x y, |ρ x - ρ y| ≤ H * ‖x - y‖ ^ α) → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ x y,
        ‖regGrad ε ρ x - regGrad ε ρ y‖ ≤ K * (H + ∫ z, |ρ z|) * ‖x - y‖ ^ α := by
  obtain ⟨C₁, C₂, hC₁0, hC₂0, hC⟩ := exists_regKernel_bounds
  have hC₁ : ∀ ε, 0 < ε → ∀ z, ‖fderiv ℝ (regKernel ε) z‖ * (ε + ‖z‖) ^ 3 ≤ C₁ :=
    fun ε hε z => (hC ε hε z).1
  have hC₂ : ∀ ε, 0 < ε → ∀ z,
      ‖fderiv ℝ (fderiv ℝ (regKernel ε)) z‖ * (ε + ‖z‖) ^ 4 ≤ C₂ :=
    fun ε hε z => (hC ε hε z).2
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ w : Pos, (1 + ‖w‖) ^ (-(4 - α)) := ⟨_, rfl⟩
  have hI0 : 0 ≤ I := hI ▸ integral_nonneg fun w => by positivity
  obtain ⟨Ca, hCa⟩ : ∃ Ca, Ca = 2 * C₁ * (4 * Real.pi * 3 ^ α / α) := ⟨_, rfl⟩
  have hCa0 : 0 ≤ Ca := by rw [hCa]; positivity
  refine ⟨4 * Ca + 4 * C₁ + 32 * C₂ * I + C₂, by positivity,
    fun ρ R H hint hR hH ε hε hε1 x y => ?_⟩
  have hH0 := holder_const_nonneg hH
  obtain ⟨M, hM⟩ : ∃ M, M = ∫ z, |ρ z| := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := hM ▸ integral_nonneg fun z => abs_nonneg _
  rw [← hM]
  have hKa : 4 * Ca ≤ 4 * Ca + 4 * C₁ + 32 * C₂ * I + C₂ := by nlinarith
  rcases (norm_nonneg (x - y)).eq_or_lt with h0 | hrpos
  · rw [← h0, Real.zero_rpow hα0.ne', mul_zero]
    have : x = y := sub_eq_zero.mp (norm_eq_zero.mp h0.symm)
    rw [this, sub_self, norm_zero]
  obtain ⟨r, hr⟩ : ∃ r, r = ‖x - y‖ := ⟨_, rfl⟩
  rw [← hr] at hrpos ⊢
  have ht : 0 ≤ r ^ α := Real.rpow_nonneg hrpos.le _
  have hsup : ∀ z, ‖regGrad ε ρ z‖ ≤ Ca * H + C₁ * M := fun z => by
    have := norm_regGrad_le hα0 hC₁0 hC₁ hint hR hH0 hH hε hε1 z
    rw [← hM] at this
    linarith [show 2 * C₁ * H * (4 * Real.pi * 3 ^ α / α) = Ca * H by rw [hCa]; ring]
  have matched : ∀ δ, 0 < δ → δ ≤ 1 → 2 * r ≤ δ →
      ‖regGrad δ ρ x - regGrad δ ρ y‖ ≤ (32 * C₂ * I) * H * r ^ α + C₂ * M * r ^ α := by
    intro δ hδ hδ1 h2r
    have key := norm_regGrad_sub_le_of_two_le hα0 hα1 hC₂0 hC₁ hC₂ hint hR hH0 hH hδ hδ1
      (x := x) (y := y) (by rw [← hr]; exact h2r)
    rw [← hr, ← hI, ← hM] at key
    have h1 : r * δ ^ (α - 1) ≤ r ^ α := by
      have : δ ^ (α - 1) ≤ r ^ (α - 1) :=
        Real.rpow_le_rpow_of_nonpos hrpos (by linarith) (by linarith)
      calc r * δ ^ (α - 1) ≤ r * r ^ (α - 1) := mul_le_mul_of_nonneg_left this hrpos.le
        _ = r ^ (1 + (α - 1)) := by rw [Real.rpow_add hrpos, Real.rpow_one]
        _ = r ^ α := by congr 1; ring
    have h2 : r ≤ r ^ α := by
      have := Real.rpow_le_rpow_of_exponent_ge hrpos (by linarith) hα1.le
      rwa [Real.rpow_one] at this
    have h3 : 32 * C₂ * H * r * δ ^ (α - 1) * I ≤ 32 * C₂ * I * H * r ^ α := by
      have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 32 * C₂ * H * I by positivity)
      linarith [show 32 * C₂ * H * r * δ ^ (α - 1) * I = 32 * C₂ * H * I * (r * δ ^ (α - 1))
        by ring, show 32 * C₂ * I * H * r ^ α = 32 * C₂ * H * I * r ^ α by ring]
    have h4 : C₂ * r * M ≤ C₂ * M * r ^ α := by
      have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ C₂ * M by positivity)
      linarith [show C₂ * r * M = C₂ * M * r by ring]
    linarith
  by_cases hbig : 1 < 2 * r
  · have h1 : 1 ≤ 2 * r ^ α := by
      have a : 1 ≤ (2 * r) ^ α := Real.one_le_rpow hbig.le hα0.le
      have b : (2 : ℝ) ^ α ≤ 2 := by
        have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) hα1.le
        rwa [Real.rpow_one] at this
      rw [Real.mul_rpow (by norm_num) hrpos.le] at a
      nlinarith
    have hA : 0 ≤ Ca * H + C₁ * M := by positivity
    calc ‖regGrad ε ρ x - regGrad ε ρ y‖ ≤ ‖regGrad ε ρ x‖ + ‖regGrad ε ρ y‖ := norm_sub_le _ _
      _ ≤ 2 * (Ca * H + C₁ * M) := by linarith [hsup x, hsup y]
      _ ≤ 2 * (Ca * H + C₁ * M) * (2 * r ^ α) := le_mul_of_one_le_right (by positivity) h1
      _ = (4 * Ca) * H * r ^ α + (4 * C₁) * M * r ^ α := by ring
      _ ≤ _ := add_mul_le_of_le hKa (by nlinarith) hH0 hM0 ht
  · push Not at hbig
    by_cases hε2 : 2 * r ≤ ε
    · calc ‖regGrad ε ρ x - regGrad ε ρ y‖
          ≤ (32 * C₂ * I) * H * r ^ α + C₂ * M * r ^ α := matched ε hε hε1 hε2
        _ ≤ _ := add_mul_le_of_le (by nlinarith) (by nlinarith) hH0 hM0 ht
    · push Not at hε2
      have hδ : 0 < 2 * r := by positivity
      have hc := fun z => norm_regGrad_sub_le hα0 hC₁0 hC₁ hint hR hH0 hH hε hε2.le z
      have hcx := hc x
      have hcy := hc y
      have h2r : (3 * (2 * r)) ^ α ≤ 3 ^ α * (2 * r ^ α) := by
        rw [Real.mul_rpow (by norm_num) hδ.le, Real.mul_rpow (by norm_num) hrpos.le]
        have b : (2 : ℝ) ^ α ≤ 2 := by
          have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) hα1.le
          rwa [Real.rpow_one] at this
        have : 0 ≤ (3 : ℝ) ^ α := by positivity
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right b ht) this
      have hcb : 2 * C₁ * H * (4 * Real.pi * (3 * (2 * r)) ^ α / α) ≤ 2 * Ca * H * r ^ α := by
        rw [hCa]
        have hπ : 0 ≤ 2 * C₁ * H * (4 * Real.pi / α) := by positivity
        have := mul_le_mul_of_nonneg_left h2r hπ
        calc 2 * C₁ * H * (4 * Real.pi * (3 * (2 * r)) ^ α / α)
            = 2 * C₁ * H * (4 * Real.pi / α) * (3 * (2 * r)) ^ α := by ring
          _ ≤ 2 * C₁ * H * (4 * Real.pi / α) * (3 ^ α * (2 * r ^ α)) := this
          _ = _ := by ring
      have hm := matched (2 * r) hδ hbig le_rfl
      have hdec : regGrad ε ρ x - regGrad ε ρ y = (regGrad ε ρ x - regGrad (2 * r) ρ x) -
          (regGrad ε ρ y - regGrad (2 * r) ρ y) + (regGrad (2 * r) ρ x - regGrad (2 * r) ρ y) := by
        abel
      calc ‖regGrad ε ρ x - regGrad ε ρ y‖
          ≤ ‖regGrad ε ρ x - regGrad (2 * r) ρ x‖ + ‖regGrad ε ρ y - regGrad (2 * r) ρ y‖ +
            ‖regGrad (2 * r) ρ x - regGrad (2 * r) ρ y‖ := by
            rw [hdec]
            exact (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
        _ ≤ (4 * Ca + 32 * C₂ * I) * H * r ^ α + C₂ * M * r ^ α := by linarith
        _ ≤ _ := add_mul_le_of_le (by nlinarith) (by nlinarith) hH0 hM0 ht

end CoulombCutoff
