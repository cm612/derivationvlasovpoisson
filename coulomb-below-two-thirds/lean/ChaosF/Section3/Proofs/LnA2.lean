module

public import ChaosF.Section3.Proofs.LnA

/-! # Part F, Section 3: the derivative of the line-action vector field (fact A2), pure facts

For `x ≠ 0`, `T x = (g(|x|)/|x|) • x` is differentiable with derivative
`la_DT ε x w = (g/r) • w + (k * ⟪x,w⟫) • x`, `r = |x|`, `k = (g'r - g)/r³`, `g' = 1/(ε+r)`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF

/-- The scalar `k(r) = (g'(r) r - g(r)) / r³` appearing in the derivative of `T`. -/
noncomputable def la_k (ε r : ℝ) : ℝ := ((1 / (ε + r)) * r - la_g ε r) / r ^ 3

/-- The derivative `DT(x) : w ↦ (g/r) w + (k ⟪x,w⟫) x` of the vector field `la_T`. -/
noncomputable def la_DT (ε : ℝ) (x : Pos) : Pos →L[ℝ] Pos :=
  (la_g ε ‖x‖ / ‖x‖) • ContinuousLinearMap.id ℝ Pos + (la_k ε ‖x‖ • innerSL ℝ x).smulRight x

lemma la_DT_apply (ε : ℝ) (x w : Pos) :
    la_DT ε x w = (la_g ε ‖x‖ / ‖x‖) • w + (la_k ε ‖x‖ * inner ℝ x w) • x := by
  simp [la_DT, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul]

/-- Derivative of the norm away from `0`. -/
lemma la_hasFDerivAt_norm {x : Pos} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Pos => ‖y‖) ((‖x‖⁻¹) • innerSL ℝ x) x := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (by positivity : ‖x‖ ^ 2 ≠ 0)
  have e1 : (fun y : Pos => Real.sqrt (‖y‖ ^ 2)) = fun y => ‖y‖ := by
    funext y; exact Real.sqrt_sq (norm_nonneg y)
  rw [e1] at h
  convert h using 1
  have hs : Real.sqrt (‖x‖ ^ 2) = ‖x‖ := Real.sqrt_sq hr.le
  rw [hs]
  apply ContinuousLinearMap.ext
  intro w
  have hr' : ‖x‖ ≠ 0 := hr.ne'
  simp [smul_eq_mul]
  field_simp

/-- Derivative of `r ↦ g(r)/r`. -/
lemma la_hasDerivAt_phi {ε : ℝ} (hε : 0 < ε) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s : ℝ => la_g ε s / s)
      (((1 / (ε + r)) * r - la_g ε r) / r ^ 2) r := by
  have h1 : HasDerivAt (fun s : ℝ => s / ε) (1 / ε) r := (hasDerivAt_id' r).div_const ε
  have h1' : HasDerivAt (fun s : ℝ => 1 + s / ε) (1 / ε) r := by
    simpa using h1.const_add 1
  have hpos : (1 + r / ε) ≠ 0 := by
    have : 0 < 1 + r / ε := by have := div_pos hr hε; linarith
    exact this.ne'
  have h2 := (h1'.log hpos).const_add 1
  have h3 := h2.div (hasDerivAt_id' r) hr.ne'
  refine h3.congr_deriv ?_
  have hεr : (ε + r) ≠ 0 := by linarith [show 0 < ε + r by linarith]
  unfold la_g
  have hεne : ε ≠ 0 := hε.ne'
  have hrne : r ≠ 0 := hr.ne'
  field_simp

/-- A2: `T` is differentiable at `x ≠ 0` with derivative `la_DT ε x`. -/
theorem la_hasFDerivAt_T {ε : ℝ} (hε : 0 < ε) {x : Pos} (hx : x ≠ 0) :
    HasFDerivAt (la_T ε) (la_DT ε x) x := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hphi := (la_hasDerivAt_phi hε hr).comp_hasFDerivAt x (la_hasFDerivAt_norm hx)
  have hs := hphi.smul (hasFDerivAt_id x)
  have hf : la_T ε = fun y : Pos => ((fun s : ℝ => la_g ε s / s) ∘ (fun y : Pos => ‖y‖)) y • id y :=
    rfl
  rw [hf]
  refine hs.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro w
  rw [la_DT_apply]
  simp [smul_eq_mul]
  congr 1
  unfold la_k
  ring

/-- Real core of the lower bound: `W/(ε+r) ≤ (g/r) W + k a` where `a ≤ r² W`. -/
lemma la_quad {ε g r W a : ℝ} (hε : 0 < ε) (hr : 0 < r) (hg : 1 ≤ g) (haW : a ≤ r ^ 2 * W) :
    W / (ε + r) ≤ (g / r) * W + ((1 / (ε + r)) * r - g) / r ^ 3 * a := by
  have hεr : 0 < ε + r := by linarith
  have h1 : 1 / (ε + r) ≤ g / r := by
    rw [div_le_div_iff₀ hεr hr]; nlinarith
  have e : (g / r) * W + ((1 / (ε + r)) * r - g) / r ^ 3 * a - W / (ε + r)
      = (g / r - 1 / (ε + r)) * (W - a / r ^ 2) := by
    field_simp
    ring
  have h2 : a / r ^ 2 ≤ W := (div_le_iff₀ (by positivity)).2 (by linarith)
  have h3 : 0 ≤ g / r - 1 / (ε + r) := by linarith
  nlinarith [mul_nonneg h3 (by linarith : (0:ℝ) ≤ W - a / r ^ 2)]

/-- A2 lower bound: `‖w‖²/(ε+‖x‖) ≤ ⟪DT(x) w, w⟫`. -/
theorem la_DT_lower {ε : ℝ} (hε : 0 < ε) {x : Pos} (hx : x ≠ 0) (w : Pos) :
    ‖w‖ ^ 2 / (ε + ‖x‖) ≤ inner ℝ (la_DT ε x w) w := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hg := la_g_ge_one hε (norm_nonneg x)
  have hcs := real_inner_mul_inner_self_le x w
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hcs
  rw [la_DT_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  have key := la_quad (g := la_g ε ‖x‖) (W := ‖w‖ ^ 2) (a := inner ℝ x w * inner ℝ x w) hε hr hg
    hcs
  rw [show la_k ε ‖x‖ * inner ℝ x w * inner ℝ x w
      = ((1 / (ε + ‖x‖)) * ‖x‖ - la_g ε ‖x‖) / ‖x‖ ^ 3 * (inner ℝ x w * inner ℝ x w) by
    unfold la_k; ring]
  exact key

/-- The norm bound `‖DT(x) w‖ ≤ 3 g(|x|) |w| / |x|`. -/
theorem la_DT_norm {ε : ℝ} (hε : 0 < ε) {x : Pos} (hx : x ≠ 0) (w : Pos) :
    ‖la_DT ε x w‖ ≤ 3 * (la_g ε ‖x‖ / ‖x‖) * ‖w‖ := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hg := la_g_ge_one hε (norm_nonneg x)
  have hu0 : 0 ≤ (1 / (ε + ‖x‖)) * ‖x‖ := mul_nonneg (div_nonneg zero_le_one (by linarith)) hr.le
  have hu1 : (1 / (ε + ‖x‖)) * ‖x‖ ≤ 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_one (by linarith)]; linarith
  have hk2 : la_k ε ‖x‖ * ‖x‖ ^ 2 = (((1 / (ε + ‖x‖)) * ‖x‖) - la_g ε ‖x‖) / ‖x‖ := by
    unfold la_k
    have : ‖x‖ ≠ 0 := hr.ne'
    field_simp
  have hkb : |la_k ε ‖x‖ * ‖x‖ ^ 2| ≤ la_g ε ‖x‖ / ‖x‖ := by
    rw [hk2, abs_le]
    constructor
    · have e : -(la_g ε ‖x‖ / ‖x‖) = (-la_g ε ‖x‖) / ‖x‖ := by ring
      rw [e]; exact div_le_div_of_nonneg_right (by linarith) hr.le
    · exact div_le_div_of_nonneg_right (by linarith) hr.le
  have hc : |la_k ε ‖x‖ * inner ℝ x w| * ‖x‖ ≤ (la_g ε ‖x‖ / ‖x‖) * ‖w‖ := by
    have h1 : |la_k ε ‖x‖ * inner ℝ x w| ≤ |la_k ε ‖x‖| * (‖x‖ * ‖w‖) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x w) (abs_nonneg _)
    have h2 : |la_k ε ‖x‖| * ‖x‖ ^ 2 = |la_k ε ‖x‖ * ‖x‖ ^ 2| := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ‖x‖)]
    calc |la_k ε ‖x‖ * inner ℝ x w| * ‖x‖ ≤ |la_k ε ‖x‖| * (‖x‖ * ‖w‖) * ‖x‖ :=
          mul_le_mul_of_nonneg_right h1 hr.le
      _ = (|la_k ε ‖x‖| * ‖x‖ ^ 2) * ‖w‖ := by ring
      _ = |la_k ε ‖x‖ * ‖x‖ ^ 2| * ‖w‖ := by rw [h2]
      _ ≤ (la_g ε ‖x‖ / ‖x‖) * ‖w‖ := mul_le_mul_of_nonneg_right hkb (norm_nonneg _)
  have hgr : 0 ≤ la_g ε ‖x‖ / ‖x‖ := div_nonneg (by linarith) hr.le
  rw [la_DT_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hgr]
  have hw := norm_nonneg w
  nlinarith [mul_nonneg hgr hw]

/-- Continuity (away from `0`) of `x ↦ DT(x) w`. -/
theorem la_DT_continuousAt {ε : ℝ} (hε : 0 < ε) {x : Pos} (hx : x ≠ 0) (w : Pos) :
    ContinuousAt (fun y => la_DT ε y w) x := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hn : ContinuousAt (fun y : Pos => ‖y‖) x := continuous_norm.continuousAt
  have hrne : ‖x‖ ≠ 0 := hr.ne'
  have hpos : 0 < 1 + ‖x‖ / ε := by have := div_pos hr hε; linarith
  have hg : ContinuousAt (fun y : Pos => la_g ε ‖y‖) x := by
    unfold la_g
    refine continuousAt_const.add (ContinuousAt.log ?_ ?_)
    · exact continuousAt_const.add (hn.div_const ε)
    · exact hpos.ne'
  have ha : ContinuousAt (fun y : Pos => la_g ε ‖y‖ / ‖y‖) x := hg.div hn hrne
  have hkk : ContinuousAt (fun y : Pos => la_k ε ‖y‖) x := by
    unfold la_k
    have h1 : ContinuousAt (fun y : Pos => (1 / (ε + ‖y‖)) * ‖y‖ - la_g ε ‖y‖) x := by
      refine ContinuousAt.sub ?_ hg
      refine ContinuousAt.mul ?_ hn
      have hεr : ε + ‖x‖ ≠ 0 := (by linarith : (0:ℝ) < ε + ‖x‖).ne'
      exact continuousAt_const.div (continuousAt_const.add hn) hεr
    exact h1.div (hn.pow 3) (pow_ne_zero _ hrne)
  have hip : ContinuousAt (fun y : Pos => inner ℝ y w) x :=
    (continuous_id.inner continuous_const).continuousAt
  have e : (fun y => la_DT ε y w) = fun y => (la_g ε ‖y‖ / ‖y‖) • w
      + (la_k ε ‖y‖ * inner ℝ y w) • y := by
    funext y; exact la_DT_apply ε y w
  rw [e]
  refine ContinuousAt.add (ContinuousAt.smul ha continuousAt_const) ?_
  exact ContinuousAt.smul (hkk.mul hip) continuousAt_id

end ChaosF.Proofs

end
