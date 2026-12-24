module

public import ChaosF.Setting.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # Part F, Section 3: the smooth substitute `G_ε` of `x ↦ x/|x| log(1+|x|/ε)` (FILE MxG, prefix `mx_`)

`mx_G ε x = (log(1+ρ/ε)/ρ) • x` with `ρ = √(ε²+|x|²)`; it is smooth, odd, monotone, and its
derivative is `DG(x) v = s v + b ⟪x,v⟫ x` with `s = log(1+ρ/ε)/ρ ≥ 0`, `b ≤ 0`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

/-- The smooth substitute of `G`. -/
noncomputable def mx_G (ε : ℝ) (x : Pos) : Pos :=
  (Real.log (1 + √(ε ^ 2 + ‖x‖ ^ 2) / ε) / √(ε ^ 2 + ‖x‖ ^ 2)) • x

/-- The scalar factor `s = log(1+ρ/ε)/ρ`. -/
noncomputable def mx_s (ε : ℝ) (x : Pos) : ℝ :=
  Real.log (1 + √(ε ^ 2 + ‖x‖ ^ 2) / ε) / √(ε ^ 2 + ‖x‖ ^ 2)

/-- The coefficient `b = (1/((ε+ρ)ρ) - h/ρ²)/ρ` of `⟪x,v⟫ x` in `DG`. -/
noncomputable def mx_bb (ε : ℝ) (x : Pos) : ℝ :=
  (1 / ((ε + √(ε ^ 2 + ‖x‖ ^ 2)) * √(ε ^ 2 + ‖x‖ ^ 2))
    - Real.log (1 + √(ε ^ 2 + ‖x‖ ^ 2) / ε) / √(ε ^ 2 + ‖x‖ ^ 2) ^ 2) / √(ε ^ 2 + ‖x‖ ^ 2)

lemma mx_G_eq (ε : ℝ) (x : Pos) : mx_G ε x = mx_s ε x • x := rfl

lemma mx_rho_pos {ε : ℝ} (hε : 0 < ε) (x : Pos) : 0 < √(ε ^ 2 + ‖x‖ ^ 2) :=
  Real.sqrt_pos.2 (by positivity)

lemma mx_norm_le_rho {ε : ℝ} (hε : 0 < ε) (x : Pos) : ‖x‖ ≤ √(ε ^ 2 + ‖x‖ ^ 2) :=
  (Real.le_sqrt (norm_nonneg x) (by positivity)).2 (by nlinarith)

lemma mx_half_le_rho {ε : ℝ} (hε : 0 < ε) (x : Pos) : (ε + ‖x‖) / 2 ≤ √(ε ^ 2 + ‖x‖ ^ 2) :=
  (Real.le_sqrt (by positivity) (by positivity)).2 (by nlinarith [sq_nonneg (ε - ‖x‖)])

lemma mx_rho_le {ε : ℝ} (hε : 0 < ε) (x : Pos) : √(ε ^ 2 + ‖x‖ ^ 2) ≤ ε + ‖x‖ :=
  Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [norm_nonneg x]⟩

lemma mx_log_lower {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 ≤ ρ) :
    ρ / (ε + ρ) ≤ Real.log (1 + ρ / ε) := by
  have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + ρ / ε by positivity)
  have e : 1 - (1 + ρ / ε)⁻¹ = ρ / (ε + ρ) := by
    have : ε + ρ ≠ 0 := by positivity
    field_simp
    ring
  linarith

lemma mx_log_le {ε a ρ : ℝ} (hε : 0 < ε) (ha : 0 ≤ a) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ ε + a) :
    Real.log (1 + ρ / ε) ≤ 1 + Real.log (1 + a / ε) := by
  have h1 : ρ / ε ≤ 1 + a / ε := by
    have : ρ / ε ≤ (ε + a) / ε := div_le_div_of_nonneg_right hρ hε.le
    rw [add_div, div_self hε.ne'] at this
    linarith
  have h2 : 0 ≤ a / ε := by positivity
  have h3 : Real.log (1 + ρ / ε) ≤ Real.log (2 * (1 + a / ε)) :=
    Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_mul (by norm_num) (by positivity)] at h3
  have h4 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    linarith
  linarith

lemma mx_log_nonneg {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 ≤ ρ) :
    0 ≤ Real.log (1 + ρ / ε) :=
  Real.log_nonneg (by have : 0 ≤ ρ / ε := by positivity
                      linarith)

lemma mx_s_hasFDeriv {ε : ℝ} (hε : 0 < ε) (x : Pos) :
    HasFDerivAt (fun y : Pos => mx_s ε y) ((mx_bb ε x) • innerSL ℝ x) x := by
  have hq : HasFDerivAt (fun y : Pos => ε ^ 2 + ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add (ε ^ 2)
  have hρne : ε ^ 2 + ‖x‖ ^ 2 ≠ 0 := by positivity
  have hr := hq.sqrt hρne
  have hρpos : 0 < √(ε ^ 2 + ‖x‖ ^ 2) := mx_rho_pos hε x
  have hr' : HasFDerivAt (fun y : Pos => 1 + √(ε ^ 2 + ‖y‖ ^ 2) / ε)
      (ε⁻¹ • ((1 / (2 * √(ε ^ 2 + ‖x‖ ^ 2))) • (2 • innerSL ℝ x))) x := by
    have := (hr.const_mul ε⁻¹).const_add 1
    convert this using 1
    funext y
    ring
  have hl := hr'.log (by positivity)
  have hinv := (hasDerivAt_inv hρpos.ne').comp_hasFDerivAt x hr
  have hdiv := hl.mul hinv
  have hfun : (fun y : Pos => mx_s ε y) = (fun y : Pos => Real.log (1 + √(ε ^ 2 + ‖y‖ ^ 2) / ε) * (√(ε ^ 2 + ‖y‖ ^ 2))⁻¹) := by
    funext y
    simp [mx_s, div_eq_mul_inv]
  rw [hfun]
  refine hdiv.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp [Function.comp_apply, innerSL_apply_apply, smul_eq_mul]
  unfold mx_bb
  have hρ0 : √(ε ^ 2 + ‖x‖ ^ 2) ≠ 0 := hρpos.ne'
  have hε0 : ε ≠ 0 := hε.ne'
  have hεr : ε + √(ε ^ 2 + ‖x‖ ^ 2) ≠ 0 := by positivity
  have hεr2 : 1 + √(ε ^ 2 + ‖x‖ ^ 2) / ε ≠ 0 := by positivity
  set ρ := √(ε ^ 2 + ‖x‖ ^ 2)
  set h := Real.log (1 + ρ / ε)
  field_simp
  ring

lemma mx_G_hasFDeriv {ε : ℝ} (hε : 0 < ε) (x : Pos) :
    HasFDerivAt (mx_G ε) (mx_s ε x • ContinuousLinearMap.id ℝ Pos
      + ((mx_bb ε x) • innerSL ℝ x).smulRight x) x :=
  (mx_s_hasFDeriv hε x).smul (hasFDerivAt_id x)

lemma mx_G_differentiableAt {ε : ℝ} (hε : 0 < ε) (x : Pos) : DifferentiableAt ℝ (mx_G ε) x :=
  (mx_G_hasFDeriv hε x).differentiableAt

lemma mx_fderiv_apply {ε : ℝ} (hε : 0 < ε) (x v : Pos) :
    fderiv ℝ (mx_G ε) x v = mx_s ε x • v + (mx_bb ε x * inner ℝ x v) • x := by
  rw [(mx_G_hasFDeriv hε x).fderiv]
  simp [innerSL_apply_apply, smul_eq_mul]

lemma mx_real_bb_nonpos {ε ρ h : ℝ} (hεr : 0 < ε + ρ) (hρ : 0 < ρ) (hh : ρ / (ε + ρ) ≤ h) :
    (1 / ((ε + ρ) * ρ) - h / ρ ^ 2) / ρ ≤ 0 := by
  apply div_nonpos_of_nonpos_of_nonneg _ hρ.le
  have h1 : ρ ≤ h * (ε + ρ) := (div_le_iff₀ hεr).1 hh
  have h2 : 1 / ((ε + ρ) * ρ) ≤ h / ρ ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h1 hρ.le]
  linarith

lemma mx_real_key {ε ρ r h : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hr2 : ρ ^ 2 = ε ^ 2 + r ^ 2)
    (hh : ρ / (ε + ρ) ≤ h) :
    1 / (ε + ρ) ≤ h / ρ + ((1 / ((ε + ρ) * ρ) - h / ρ ^ 2) / ρ) * r ^ 2 := by
  have key : h / ρ + ((1 / ((ε + ρ) * ρ) - h / ρ ^ 2) / ρ) * r ^ 2 - 1 / (ε + ρ)
      = ε ^ 2 / ρ ^ 3 * (h - ρ / (ε + ρ)) := by
    have hr : r ^ 2 = ρ ^ 2 - ε ^ 2 := by linarith
    have hεr : ε + ρ ≠ 0 := by positivity
    rw [hr]
    field_simp
    ring
  have : 0 ≤ ε ^ 2 / ρ ^ 3 * (h - ρ / (ε + ρ)) := mul_nonneg (by positivity) (by linarith)
  linarith

lemma mx_real_neg_b {ε ρ r h : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hh0 : 0 ≤ h) (hrρ : r ^ 2 ≤ ρ ^ 2) :
    -((1 / ((ε + ρ) * ρ) - h / ρ ^ 2) / ρ) * r ^ 2 ≤ h / ρ := by
  have e1 : -((1 / ((ε + ρ) * ρ) - h / ρ ^ 2) / ρ) * r ^ 2
      = h * r ^ 2 / ρ ^ 3 - r ^ 2 / ((ε + ρ) * ρ ^ 2) := by
    have hεr : ε + ρ ≠ 0 := by positivity
    field_simp
    ring
  have e2 : 0 ≤ r ^ 2 / ((ε + ρ) * ρ ^ 2) := by positivity
  have e3 : h * r ^ 2 / ρ ^ 3 ≤ h / ρ := by
    rw [div_le_div_iff₀ (by positivity) hρ]
    nlinarith [mul_nonneg hh0 (mul_nonneg hρ.le (sub_nonneg.2 hrρ))]
  linarith

lemma mx_quad {ε : ℝ} (hε : 0 < ε) (x v : Pos) :
    ‖v‖ ^ 2 / (ε + √(ε ^ 2 + ‖x‖ ^ 2)) ≤ inner ℝ (fderiv ℝ (mx_G ε) x v) v := by
  rw [mx_fderiv_apply hε]
  have hρ := mx_rho_pos hε x
  have hρsq : √(ε ^ 2 + ‖x‖ ^ 2) ^ 2 = ε ^ 2 + ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hh := mx_log_lower hε hρ.le
  have hεr : 0 < ε + √(ε ^ 2 + ‖x‖ ^ 2) := by positivity
  have hb : mx_bb ε x ≤ 0 := mx_real_bb_nonpos hεr hρ hh
  have hk := mx_real_key hε hρ hρsq hh
  have hcs : inner ℝ x v * inner ℝ x v ≤ ‖x‖ ^ 2 * ‖v‖ ^ 2 := by
    have := real_inner_mul_inner_self_le x v
    rwa [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
  simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  unfold mx_s
  unfold mx_bb at hb ⊢
  have hv : 0 ≤ ‖v‖ ^ 2 := sq_nonneg _
  have h1 : ‖v‖ ^ 2 / (ε + √(ε ^ 2 + ‖x‖ ^ 2)) = ‖v‖ ^ 2 * (1 / (ε + √(ε ^ 2 + ‖x‖ ^ 2))) := by ring
  rw [h1]
  nlinarith [mul_nonneg_of_nonpos_of_nonpos hb (sub_nonpos.2 hcs), mul_le_mul_of_nonneg_left hk hv]

theorem mx_DG_lower : ∃ c > 0, ∀ ε > 0, ∀ (x v : Pos),
    c * ‖v‖ ^ 2 / (ε + ‖x‖) ≤ inner ℝ (fderiv ℝ (mx_G ε) x v) v := by
  refine ⟨1 / 2, by norm_num, fun ε hε x v => ?_⟩
  refine le_trans ?_ (mx_quad hε x v)
  have hρle := mx_rho_le hε x
  have hρ := mx_rho_pos hε x
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg ‖v‖) (show (0:ℝ) ≤ (ε + ‖x‖) - (ε + √(ε ^ 2 + ‖x‖ ^ 2)) / 2 by
    linarith [norm_nonneg x])]

lemma mx_DG_symm {ε : ℝ} (hε : 0 < ε) (x v w : Pos) :
    inner ℝ (fderiv ℝ (mx_G ε) x v) w = inner ℝ v (fderiv ℝ (mx_G ε) x w) := by
  rw [mx_fderiv_apply hε, mx_fderiv_apply hε]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm x v]
  ring

lemma mx_G_neg (ε : ℝ) (x : Pos) : mx_G ε (-x) = -mx_G ε x := by
  simp [mx_G, norm_neg]

lemma mx_G_norm {ε : ℝ} (hε : 0 < ε) (x : Pos) :
    ‖mx_G ε x‖ ≤ Real.log (1 + √(ε ^ 2 + ‖x‖ ^ 2) / ε) := by
  have hρ := mx_rho_pos hε x
  have hh0 := mx_log_nonneg hε hρ.le
  have hs0 : 0 ≤ mx_s ε x := div_nonneg hh0 hρ.le
  rw [mx_G_eq, norm_smul, Real.norm_of_nonneg hs0]
  unfold mx_s
  rw [div_mul_eq_mul_div, div_le_iff₀ hρ]
  nlinarith [mx_norm_le_rho hε x, norm_nonneg x]

lemma mx_G_contDiff {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ (⊤ : ℕ∞) (mx_G ε) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun y : Pos => ε ^ 2 + ‖y‖ ^ 2) :=
    contDiff_const.add (contDiff_norm_sq ℝ)
  have hρ : ContDiff ℝ (⊤ : ℕ∞) (fun y : Pos => √(ε ^ 2 + ‖y‖ ^ 2)) :=
    h1.sqrt (fun y => by positivity)
  have hl : ContDiff ℝ (⊤ : ℕ∞) (fun y : Pos => Real.log (1 + √(ε ^ 2 + ‖y‖ ^ 2) / ε)) :=
    (contDiff_const.add (hρ.div_const ε)).log (fun y => by positivity)
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun y : Pos => mx_s ε y) :=
    hl.div hρ (fun y => by positivity)
  exact hs.smul contDiff_id

lemma mx_DG_upper_aux {ε : ℝ} (hε : 0 < ε) (x : Pos) :
    ‖fderiv ℝ (mx_G ε) x‖ ≤ 4 * (1 + Real.log (1 + ‖x‖ / ε)) / (ε + ‖x‖) := by
  have hρ := mx_rho_pos hε x
  have hh0 := mx_log_nonneg hε hρ.le
  have hup := mx_log_le hε (norm_nonneg x) hρ.le (mx_rho_le hε x)
  have hL0 : 0 ≤ Real.log (1 + ‖x‖ / ε) :=
    Real.log_nonneg (by have : 0 ≤ ‖x‖ / ε := by positivity
                        linarith)
  have hs0 : 0 ≤ mx_s ε x := div_nonneg hh0 hρ.le
  have hεr : 0 < ε + √(ε ^ 2 + ‖x‖ ^ 2) := by positivity
  have hb : mx_bb ε x ≤ 0 := mx_real_bb_nonpos hεr hρ (mx_log_lower hε hρ.le)
  have hsb : -(mx_bb ε x) * ‖x‖ ^ 2 ≤ mx_s ε x := by
    unfold mx_bb mx_s
    exact mx_real_neg_b hε hρ hh0 (by nlinarith [mx_norm_le_rho hε x, norm_nonneg x])
  have hsbd : 2 * mx_s ε x ≤ 4 * (1 + Real.log (1 + ‖x‖ / ε)) / (ε + ‖x‖) := by
    unfold mx_s
    have e : 2 * (Real.log (1 + √(ε ^ 2 + ‖x‖ ^ 2) / ε) / √(ε ^ 2 + ‖x‖ ^ 2))
        = 2 * Real.log (1 + √(ε ^ 2 + ‖x‖ ^ 2) / ε) / √(ε ^ 2 + ‖x‖ ^ 2) := by ring
    rw [e, div_le_div_iff₀ hρ (by positivity)]
    nlinarith [mul_nonneg hh0 (show (0:ℝ) ≤ 2 * √(ε ^ 2 + ‖x‖ ^ 2) - (ε + ‖x‖) by
                 linarith [mx_half_le_rho hε x]),
      mul_nonneg (show (0:ℝ) ≤ 1 + Real.log (1 + ‖x‖ / ε) - Real.log (1 + √(ε ^ 2 + ‖x‖ ^ 2) / ε) by
                 linarith) hρ.le]
  apply ContinuousLinearMap.opNorm_le_bound _
    (div_nonneg (by linarith) (by positivity))
  intro v
  rw [mx_fderiv_apply hε]
  have hT := norm_add_le (mx_s ε x • v) ((mx_bb ε x * inner ℝ x v) • x)
  have hA : ‖mx_s ε x • v‖ = mx_s ε x * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg hs0]
  have hB : ‖(mx_bb ε x * inner ℝ x v) • x‖ ≤ (-(mx_bb ε x) * ‖x‖ ^ 2) * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonpos hb]
    have hc := abs_real_inner_le_norm x v
    have hx := norm_nonneg x
    have hnb : 0 ≤ -(mx_bb ε x) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hx) hnb]
  have hsv := mul_le_mul_of_nonneg_right hsb (norm_nonneg v)
  have hfin := mul_le_mul_of_nonneg_right hsbd (norm_nonneg v)
  nlinarith

theorem mx_DG_upper : ∃ C : ℝ, ∀ ε > 0, ∀ x : Pos,
    ‖fderiv ℝ (mx_G ε) x‖ ≤ C * (1 + Real.log (1 + ‖x‖ / ε)) / (ε + ‖x‖) :=
  ⟨4, fun ε hε x => mx_DG_upper_aux hε x⟩

theorem mx_G_mono {ε : ℝ} (hε : 0 < ε) (x y : Pos) :
    0 ≤ inner ℝ (mx_G ε x - mx_G ε y) (x - y) := by
  have hφ : ∀ t : ℝ, HasDerivAt (fun t : ℝ => inner ℝ (mx_G ε (y + t • (x - y))) (x - y))
      (inner ℝ (fderiv ℝ (mx_G ε) (y + t • (x - y)) (x - y)) (x - y)) t := by
    intro t
    have hline : HasDerivAt (fun t : ℝ => y + t • (x - y)) (x - y) t := by
      simpa using ((hasDerivAt_id t).smul_const (x - y)).const_add y
    have hG : HasDerivAt (fun t : ℝ => mx_G ε (y + t • (x - y)))
        (fderiv ℝ (mx_G ε) (y + t • (x - y)) (x - y)) t :=
      (mx_G_differentiableAt hε _).hasFDerivAt.comp_hasDerivAt t hline
    have := hG.inner ℝ (hasDerivAt_const t (x - y))
    simpa using this
  have hmono : Monotone (fun t : ℝ => inner ℝ (mx_G ε (y + t • (x - y))) (x - y)) :=
    monotone_of_hasDerivAt_nonneg (f' := fun t : ℝ =>
        inner ℝ (fderiv ℝ (mx_G ε) (y + t • (x - y)) (x - y)) (x - y))
      (fun t => hφ t) (fun t => le_trans
        (div_nonneg (sq_nonneg _) (by have := Real.sqrt_nonneg (ε ^ 2 + ‖y + t • (x - y)‖ ^ 2)
                                      linarith))
        (mx_quad hε _ (x - y)))
  have h01 := hmono (show (0:ℝ) ≤ 1 by norm_num)
  have e0 : y + (0:ℝ) • (x - y) = y := by simp
  have e1 : y + (1:ℝ) • (x - y) = x := by simp
  simp only [e0, e1] at h01
  rw [inner_sub_left]
  linarith

theorem mx_G_diff : ∃ C : ℝ, ∀ ε > 0, ∀ x y : Pos,
    ‖mx_G ε x - mx_G ε y‖ ≤ C * (1 + Real.log (1 + (‖x‖ + ‖y‖) / ε)) * ‖x - y‖ / (ε + ‖x‖) := by
  refine ⟨8, fun ε hε x y => ?_⟩
  have hL0 : 0 ≤ Real.log (1 + (‖x‖ + ‖y‖) / ε) :=
    Real.log_nonneg (by have : 0 ≤ (‖x‖ + ‖y‖) / ε := by positivity
                        linarith)
  have hLx : Real.log (1 + ‖x‖ / ε) ≤ Real.log (1 + (‖x‖ + ‖y‖) / ε) :=
    Real.log_le_log (by positivity)
      (by have := div_le_div_of_nonneg_right (show ‖x‖ ≤ ‖x‖ + ‖y‖ by linarith [norm_nonneg y]) hε.le
          linarith)
  have hLy : Real.log (1 + ‖y‖ / ε) ≤ Real.log (1 + (‖x‖ + ‖y‖) / ε) :=
    Real.log_le_log (by positivity)
      (by have := div_le_div_of_nonneg_right (show ‖y‖ ≤ ‖x‖ + ‖y‖ by linarith [norm_nonneg x]) hε.le
          linarith)
  by_cases hcase : 2 * ‖x - y‖ ≤ ε + ‖x‖
  · have hconv : Convex ℝ (Metric.closedBall x ((ε + ‖x‖) / 2) ∩
        Metric.closedBall (0 : Pos) (‖x‖ + ‖y‖)) :=
      (convex_closedBall _ _).inter (convex_closedBall _ _)
    have hxs : x ∈ Metric.closedBall x ((ε + ‖x‖) / 2) ∩ Metric.closedBall (0 : Pos) (‖x‖ + ‖y‖) := by
      refine ⟨Metric.mem_closedBall_self (by positivity), ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith [norm_nonneg y]
    have hys : y ∈ Metric.closedBall x ((ε + ‖x‖) / 2) ∩ Metric.closedBall (0 : Pos) (‖x‖ + ‖y‖) := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm]
        linarith [norm_sub_rev x y]
      · rw [Metric.mem_closedBall, dist_zero_right]
        linarith [norm_nonneg x]
    have hbound : ∀ z ∈ Metric.closedBall x ((ε + ‖x‖) / 2) ∩ Metric.closedBall (0 : Pos) (‖x‖ + ‖y‖),
        ‖fderiv ℝ (mx_G ε) z‖ ≤ 8 * (1 + Real.log (1 + (‖x‖ + ‖y‖) / ε)) / (ε + ‖x‖) := by
      rintro z ⟨hz1, hz2⟩
      rw [Metric.mem_closedBall, dist_eq_norm] at hz1
      rw [Metric.mem_closedBall, dist_zero_right] at hz2
      have hn1 : ‖x‖ - ‖z‖ ≤ ‖z - x‖ := by linarith [norm_sub_norm_le x z, norm_sub_rev x z]
      have h2 : ε + ‖x‖ ≤ 2 * (ε + ‖z‖) := by linarith
      have hA := mx_DG_upper_aux hε z
      have hlog : Real.log (1 + ‖z‖ / ε) ≤ Real.log (1 + (‖x‖ + ‖y‖) / ε) :=
        Real.log_le_log (by positivity)
          (by have := div_le_div_of_nonneg_right hz2 hε.le
              linarith)
      have hB : 4 * (1 + Real.log (1 + ‖z‖ / ε)) / (ε + ‖z‖)
          ≤ 8 * (1 + Real.log (1 + (‖x‖ + ‖y‖) / ε)) / (ε + ‖x‖) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h3 := mul_le_mul (show 1 + Real.log (1 + ‖z‖ / ε) ≤ 1 + Real.log (1 + (‖x‖ + ‖y‖) / ε) by
            linarith) h2 (by positivity) (by linarith)
        nlinarith
      exact le_trans hA hB
    have key := Convex.norm_image_sub_le_of_norm_fderiv_le (f := mx_G ε)
      (fun z _ => mx_G_differentiableAt hε z) hbound hconv hxs hys
    rw [norm_sub_rev (mx_G ε x) (mx_G ε y)]
    rw [norm_sub_rev y x] at key
    have e : 8 * (1 + Real.log (1 + (‖x‖ + ‖y‖) / ε)) / (ε + ‖x‖) * ‖x - y‖
        = 8 * (1 + Real.log (1 + (‖x‖ + ‖y‖) / ε)) * ‖x - y‖ / (ε + ‖x‖) := by ring
    linarith
  · have hcase' : ε + ‖x‖ < 2 * ‖x - y‖ := not_le.mp hcase
    have hmx := mx_log_le hε (norm_nonneg x) (mx_rho_pos hε x).le (mx_rho_le hε x)
    have hmy := mx_log_le hε (norm_nonneg y) (mx_rho_pos hε y).le (mx_rho_le hε y)
    have hGx : ‖mx_G ε x‖ ≤ 1 + Real.log (1 + (‖x‖ + ‖y‖) / ε) :=
      le_trans (mx_G_norm hε x) (by linarith)
    have hGy : ‖mx_G ε y‖ ≤ 1 + Real.log (1 + (‖x‖ + ‖y‖) / ε) :=
      le_trans (mx_G_norm hε y) (by linarith)
    have hsum : ‖mx_G ε x - mx_G ε y‖ ≤ 2 * (1 + Real.log (1 + (‖x‖ + ‖y‖) / ε)) := by
      linarith [norm_sub_le (mx_G ε x) (mx_G ε y)]
    have hq : 1 ≤ 4 * ‖x - y‖ / (ε + ‖x‖) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [norm_nonneg x]
    have e : 8 * (1 + Real.log (1 + (‖x‖ + ‖y‖) / ε)) * ‖x - y‖ / (ε + ‖x‖)
        = 2 * (1 + Real.log (1 + (‖x‖ + ‖y‖) / ε)) * (4 * ‖x - y‖ / (ε + ‖x‖)) := by ring
    have hm := mul_le_mul_of_nonneg_left hq (show (0:ℝ) ≤ 2 * (1 + Real.log (1 + (‖x‖ + ‖y‖) / ε)) by
      linarith)
    rw [e]
    linarith

end ChaosF.Proofs
