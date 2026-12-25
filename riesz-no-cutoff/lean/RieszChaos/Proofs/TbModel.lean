module

public import RieszChaos.Setting.Prelude
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Model calculus for the tube encounter (`tb_model`, brief File 2 "TbModel")

Pure calculus for the Coulomb kernel `K = rieszKernel 2`, `K y = (|y|^3)⁻¹ • y`:

* `tb_K_lip`: local Lipschitz bound `‖K y - K y₀‖ ≤ 22 ‖y - y₀‖ / m³` when `‖y₀‖ ≥ m`,
  `‖y - y₀‖ ≤ m/2`; and `‖K y‖ = (‖y‖^2)⁻¹`.
* `tb_int_abs_le`: `∫_{-a}^{b} (r + |τ|)^{-2} dτ ≤ 2/r`.
* `tb_model`: for the model curve `Y₀ τ = r • e + τ • w` (with `e ⟂ w`, `‖w‖ = W ≥ 1`) and
  perturbations `A τ ≈ A₀`, `Y τ ≈ Y₀ τ`, a lower bound `2 c₀ / r` for
  `∫_{-a}^{b} ⟪A τ, K (Y τ)⟫ dτ`, together with the pointwise bounds
  `(r + |τ|)/4 ≤ ‖Y τ‖` and `‖Y 0‖ ≤ 2 r`.

Constants: `θ`, `c₀`, `c₁` depend only on `κ`, `C_A` and `W`.
-/

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace

namespace RieszChaos

/-- The Coulomb kernel in the cube form `K y = (‖y‖^3)⁻¹ • y`, for all `y`
(at `y = 0` both sides vanish). -/
lemma tb_K_eq (y : Pos) : rieszKernel 2 y = (‖y‖ ^ 3)⁻¹ • y :=
  coulombKernel_eq_inv_cube y

/-- The norm of the Coulomb kernel off the origin: `‖K y‖ = (‖y‖^2)⁻¹`. -/
lemma tb_K_norm {y : Pos} (hy : y ≠ 0) : ‖rieszKernel 2 y‖ = (‖y‖ ^ 2)⁻¹ := by
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hn' : ‖y‖ ≠ 0 := hn.ne'
  rw [tb_K_eq, norm_smul, norm_inv, norm_pow, norm_norm]
  field_simp

/-- Continuity of the Coulomb kernel away from the origin. -/
lemma tb_K_continuousAt {y : Pos} (hy : y ≠ 0) : ContinuousAt (rieszKernel 2) y := by
  have hev : (rieszKernel 2) =ᶠ[nhds y] (fun z : Pos => (‖z‖ ^ 3)⁻¹ • z) := by
    have hopen : ∀ᶠ z in nhds y, z ≠ 0 :=
      (isOpen_ne.mem_nhds hy)
    filter_upwards [hopen] with z hz
    exact tb_K_eq z
  refine ContinuousAt.congr ?_ hev.symm
  have hn : ContinuousAt (fun z : Pos => ‖z‖ ^ 3) y :=
    (continuous_norm.pow 3).continuousAt
  have hne : ‖y‖ ^ 3 ≠ 0 := pow_ne_zero 3 (norm_ne_zero_iff.mpr hy)
  exact (hn.inv₀ hne).smul continuousAt_id

/-- Algebraic splitting of a difference of scaled vectors. -/
lemma tb_split (y y₀ : Pos) (a b : ℝ) :
    (a ^ 3)⁻¹ • y - (b ^ 3)⁻¹ • y₀ = (a ^ 3)⁻¹ • (y - y₀) + ((a ^ 3)⁻¹ - (b ^ 3)⁻¹) • y₀ := by
  simp only [smul_sub, sub_smul]
  abel

/-- A polynomial inequality used in the Lipschitz bound. -/
lemma tb_poly (a b m : ℝ) (hm : 0 < m) (ha : m ≤ 2 * a) (hb : m ≤ b) :
    (a ^ 2 + a * b + b ^ 2) * m ^ 3 ≤ 14 * a ^ 3 * b ^ 2 := by
  have hm0 : 0 ≤ m := hm.le
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hmm : m ^ 2 ≤ 2 * a * b := by nlinarith
  have h1 : m ^ 3 ≤ 2 * a * b ^ 2 := by nlinarith
  have h2 : m ^ 3 ≤ 4 * a ^ 2 * b := by nlinarith
  have h3 : m ^ 3 ≤ (2 * a) ^ 3 := pow_le_pow_left₀ hm0 ha 3
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg a),
    mul_le_mul_of_nonneg_left h2 (mul_nonneg ha0 hb0),
    mul_le_mul_of_nonneg_left h3 (sq_nonneg b)]

/-- Local Lipschitz bound for the Coulomb kernel. -/
lemma tb_K_lip (y y₀ : Pos) (m : ℝ) (hm : 0 < m) (h0 : m ≤ ‖y₀‖)
    (hd : ‖y - y₀‖ ≤ m / 2) :
    ‖rieszKernel 2 y - rieszKernel 2 y₀‖ ≤ 22 * ‖y - y₀‖ / m ^ 3 := by
  set a : ℝ := ‖y‖ with ha_def
  set b : ℝ := ‖y₀‖ with hb_def
  set d : ℝ := ‖y - y₀‖ with hd_def
  have hdab : |a - b| ≤ d := by
    rw [ha_def, hb_def, hd_def]
    exact abs_norm_sub_norm_le y y₀
  have hd0 : 0 ≤ d := norm_nonneg _
  have hal : m / 2 ≤ a := by
    have := (abs_le.mp hdab).1
    linarith
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hy : y ≠ 0 := norm_pos_iff.mp (by linarith)
  have hy0 : y₀ ≠ 0 := norm_pos_iff.mp (by linarith)
  -- decomposition
  have hsplit : rieszKernel 2 y - rieszKernel 2 y₀ =
      (a ^ 3)⁻¹ • (y - y₀) + ((a ^ 3)⁻¹ - (b ^ 3)⁻¹) • y₀ := by
    rw [tb_K_eq, tb_K_eq]
    exact tb_split y y₀ _ _
  have hA : (a ^ 3)⁻¹ ≤ 8 / m ^ 3 := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (m / 2) ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ (by linarith) hal 3
    nlinarith
  have hB : |(a ^ 3)⁻¹ - (b ^ 3)⁻¹| * b ≤ 14 * d / m ^ 3 := by
    have hfac : (a ^ 3)⁻¹ - (b ^ 3)⁻¹ = (b - a) * ((a ^ 2 + a * b + b ^ 2) / (a ^ 3 * b ^ 3)) := by
      field_simp
      ring
    rw [hfac, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (a ^ 2 + a * b + b ^ 2) / (a ^ 3 * b ^ 3))]
    have hpoly : (a ^ 2 + a * b + b ^ 2) / (a ^ 3 * b ^ 3) * b ≤ 14 / m ^ 3 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_right (tb_poly a b m hm (by linarith) (by linarith [h0])) hb0.le
      nlinarith [this]
    have hdb : |b - a| = |a - b| := abs_sub_comm b a
    rw [hdb]
    have h3 : |a - b| * ((a ^ 2 + a * b + b ^ 2) / (a ^ 3 * b ^ 3) * b) ≤ d * (14 / m ^ 3) :=
      mul_le_mul hdab hpoly (by positivity) hd0
    calc |a - b| * ((a ^ 2 + a * b + b ^ 2) / (a ^ 3 * b ^ 3)) * b
        = |a - b| * ((a ^ 2 + a * b + b ^ 2) / (a ^ 3 * b ^ 3) * b) := by ring
      _ ≤ d * (14 / m ^ 3) := h3
      _ = 14 * d / m ^ 3 := by ring
  -- combine
  rw [hsplit]
  have hn1 : ‖(a ^ 3)⁻¹ • (y - y₀)‖ ≤ 8 / m ^ 3 * d := by
    have hpos : 0 < (a ^ 3)⁻¹ := by positivity
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_right hA hd0
  have hn2 : ‖((a ^ 3)⁻¹ - (b ^ 3)⁻¹) • y₀‖ ≤ 14 * d / m ^ 3 := by
    rw [norm_smul, Real.norm_eq_abs, ← hb_def]
    exact hB
  calc ‖(a ^ 3)⁻¹ • (y - y₀) + ((a ^ 3)⁻¹ - (b ^ 3)⁻¹) • y₀‖
      ≤ ‖(a ^ 3)⁻¹ • (y - y₀)‖ + ‖((a ^ 3)⁻¹ - (b ^ 3)⁻¹) • y₀‖ := norm_add_le _ _
    _ ≤ 8 / m ^ 3 * d + 14 * d / m ^ 3 := add_le_add hn1 hn2
    _ = 22 * d / m ^ 3 := by ring

/-- The one-sided integral of `(r + |τ|)^{-2}` is at most `1 / r`, on each side. -/
lemma tb_int_pos_side (r a : ℝ) (hr : 0 < r) (ha : 0 ≤ a) :
    ∫ τ in (0:ℝ)..a, ((r + |τ|) ^ 2)⁻¹ ≤ 1 / r := by
  have hcongr : ∫ τ in (0:ℝ)..a, ((r + |τ|) ^ 2)⁻¹ = ∫ τ in (0:ℝ)..a, ((r + τ) ^ 2)⁻¹ := by
    apply intervalIntegral.integral_congr
    intro τ hτ
    rw [uIcc_of_le ha] at hτ
    simp only [abs_of_nonneg hτ.1]
  rw [hcongr]
  have hderiv : ∀ x ∈ uIcc (0:ℝ) a, HasDerivAt (fun x : ℝ => -(r + x)⁻¹) ((r + x) ^ 2)⁻¹ x := by
    intro x hx
    rw [uIcc_of_le ha] at hx
    have hne : r + x ≠ 0 := by linarith [hx.1]
    have h1 : HasDerivAt (fun x : ℝ => r + x) 1 x := by
      simpa using (hasDerivAt_id x).const_add r
    have h2 := HasDerivAt.neg (HasDerivAt.inv h1 hne)
    convert h2 using 1
    field_simp
  have hcont : ContinuousOn (fun x : ℝ => ((r + x) ^ 2)⁻¹) (uIcc (0:ℝ) a) := by
    apply ContinuousOn.inv₀
    · exact ((continuous_const.add continuous_id).pow 2).continuousOn
    · intro x hx
      rw [uIcc_of_le ha] at hx
      exact pow_ne_zero 2 (by linarith [hx.1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable)]
  have h0 : 0 ≤ (r + a)⁻¹ := by
    have : 0 < r + a := by linarith
    positivity
  simp only [add_zero]
  rw [one_div]
  linarith

/-- The other side: `∫_{-a}^{0} (r + |τ|)^{-2} dτ ≤ 1 / r`. -/
lemma tb_int_neg_side (r a : ℝ) (hr : 0 < r) (ha : 0 ≤ a) :
    ∫ τ in (-a)..(0:ℝ), ((r + |τ|) ^ 2)⁻¹ ≤ 1 / r := by
  have hcongr : ∫ τ in (-a)..(0:ℝ), ((r + |τ|) ^ 2)⁻¹ = ∫ τ in (-a)..(0:ℝ), ((r - τ) ^ 2)⁻¹ := by
    apply intervalIntegral.integral_congr
    intro τ hτ
    rw [uIcc_of_le (by linarith)] at hτ
    simp only [abs_of_nonpos hτ.2]
    ring_nf
  rw [hcongr]
  have hderiv : ∀ x ∈ uIcc (-a) (0:ℝ), HasDerivAt (fun x : ℝ => (r - x)⁻¹) ((r - x) ^ 2)⁻¹ x := by
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    have hne : r - x ≠ 0 := by linarith [hx.2]
    have h1 : HasDerivAt (fun x : ℝ => r - x) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub r
    have h2 := HasDerivAt.inv h1 hne
    convert h2 using 1
    field_simp
  have hcont : ContinuousOn (fun x : ℝ => ((r - x) ^ 2)⁻¹) (uIcc (-a) (0:ℝ)) := by
    apply ContinuousOn.inv₀
    · exact ((continuous_const.sub continuous_id).pow 2).continuousOn
    · intro x hx
      rw [uIcc_of_le (by linarith)] at hx
      exact pow_ne_zero 2 (by linarith [hx.2])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable)]
  have h0 : 0 ≤ (r + a)⁻¹ := by
    have : 0 < r + a := by linarith
    positivity
  rw [show r - -a = r + a by ring, show r - 0 = r by ring, one_div]
  linarith


/-! ## The model curve `Y₀ τ = r • e + τ • w` -/

/-- Squared norm of the model curve. -/
lemma tb_Y0_sq (r τ W : ℝ) (e w : Pos) (he : ‖e‖ = 1) (hew : ⟪e, w⟫_ℝ = 0) (hw : ‖w‖ = W) :
    ‖r • e + τ • w‖ ^ 2 = r ^ 2 + τ ^ 2 * W ^ 2 := by
  rw [norm_add_sq_real]
  simp only [norm_smul, real_inner_smul_left, real_inner_smul_right, hew, he, hw,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Lower bound `(r + |τ|)/2 ≤ ‖Y₀ τ‖` for `r ≥ 0`, `W ≥ 1`. -/
lemma tb_Y0_lower (r τ W : ℝ) (hr : 0 ≤ r) (hW : 1 ≤ W) (e w : Pos) (he : ‖e‖ = 1)
    (hew : ⟪e, w⟫_ℝ = 0) (hw : ‖w‖ = W) :
    (r + |τ|) / 2 ≤ ‖r • e + τ • w‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [tb_Y0_sq r τ W e w he hew hw]
  have hW2 : 1 ≤ W ^ 2 := by nlinarith
  have hτ2 : 0 ≤ τ ^ 2 := sq_nonneg τ
  have h3 : τ ^ 2 * 1 ≤ τ ^ 2 * W ^ 2 := mul_le_mul_of_nonneg_left hW2 hτ2
  nlinarith [sq_nonneg (r - |τ|), sq_abs τ, abs_nonneg τ, sq_nonneg r]

/-- Upper bound `‖Y₀ τ‖ ≤ r + |τ| W`. -/
lemma tb_Y0_upper (r τ W : ℝ) (hr : 0 ≤ r) (e w : Pos) (he : ‖e‖ = 1) (hw : ‖w‖ = W) :
    ‖r • e + τ • w‖ ≤ r + |τ| * W := by
  calc ‖r • e + τ • w‖ ≤ ‖r • e‖ + ‖τ • w‖ := norm_add_le _ _
    _ = r + |τ| * W := by
      simp only [norm_smul, he, hw, Real.norm_eq_abs, abs_of_nonneg hr, mul_one]

lemma tb_Y0_pos (r τ W : ℝ) (hr : 0 < r) (hW : 1 ≤ W) (e w : Pos) (he : ‖e‖ = 1)
    (hew : ⟪e, w⟫_ℝ = 0) (hw : ‖w‖ = W) : 0 < ‖r • e + τ • w‖ := by
  have := tb_Y0_lower r τ W hr.le hW e w he hew hw
  linarith [abs_nonneg τ]

lemma tb_Y0_ne (r τ W : ℝ) (hr : 0 < r) (hW : 1 ≤ W) (e w : Pos) (he : ‖e‖ = 1)
    (hew : ⟪e, w⟫_ℝ = 0) (hw : ‖w‖ = W) : r • e + τ • w ≠ 0 :=
  norm_pos_iff.mp (tb_Y0_pos r τ W hr hW e w he hew hw)

/-- Symmetry `‖Y₀ (-τ)‖ = ‖Y₀ τ‖`. -/
lemma tb_Y0_neg_norm (r τ W : ℝ) (e w : Pos) (he : ‖e‖ = 1) (hew : ⟪e, w⟫_ℝ = 0)
    (hw : ‖w‖ = W) : ‖r • e + (-τ) • w‖ = ‖r • e + τ • w‖ := by
  have h : ‖r • e + (-τ) • w‖ ^ 2 = ‖r • e + τ • w‖ ^ 2 := by
    rw [tb_Y0_sq r (-τ) W e w he hew hw, tb_Y0_sq r τ W e w he hew hw]
    ring
  exact le_antisymm (le_of_sq_le_sq h.le (norm_nonneg _)) (le_of_sq_le_sq h.ge (norm_nonneg _))

/-- Continuity of `τ ↦ ‖Y₀ τ‖`. -/
lemma tb_Y0_norm_continuous (r : ℝ) (e w : Pos) :
    Continuous (fun τ : ℝ => ‖r • e + τ • w‖) := by
  fun_prop

/-- The two scalar pieces of `⟪A₀, K(Y₀ τ)⟫`. -/
noncomputable def tbP (r α : ℝ) (e w : Pos) (τ : ℝ) : ℝ :=
  r * α * (‖r • e + τ • w‖ ^ 3)⁻¹

noncomputable def tbQ (β r : ℝ) (e w : Pos) (τ : ℝ) : ℝ :=
  τ * β * (‖r • e + τ • w‖ ^ 3)⁻¹

/-- `⟪A₀, K(Y₀ τ)⟫ = tbP + tbQ`. -/
lemma tb_inner_model (A₀ e w : Pos) (r τ : ℝ) :
    ⟪A₀, rieszKernel 2 (r • e + τ • w)⟫_ℝ =
      tbP r ⟪A₀, e⟫_ℝ e w τ + tbQ ⟪A₀, w⟫_ℝ r e w τ := by
  rw [tb_K_eq, real_inner_smul_right, inner_add_right, real_inner_smul_right,
    real_inner_smul_right]
  unfold tbP tbQ
  ring

lemma tb_P_nonneg (r α : ℝ) (hr : 0 ≤ r) (hα : 0 ≤ α) (e w : Pos) (τ : ℝ) :
    0 ≤ tbP r α e w τ := by
  unfold tbP
  exact mul_nonneg (mul_nonneg hr hα) (inv_nonneg.2 (pow_nonneg (norm_nonneg _) 3))

lemma tb_P_cont (r α W : ℝ) (hr : 0 < r) (hW : 1 ≤ W) (e w : Pos) (he : ‖e‖ = 1)
    (hew : ⟪e, w⟫_ℝ = 0) (hw : ‖w‖ = W) : Continuous (tbP r α e w) := by
  unfold tbP
  refine Continuous.mul continuous_const ?_
  refine Continuous.inv₀ ((tb_Y0_norm_continuous r e w).pow 3) (fun τ => ?_)
  exact pow_ne_zero 3 (norm_ne_zero_iff.mpr (tb_Y0_ne r τ W hr hW e w he hew hw))

lemma tb_Q_cont (β r W : ℝ) (hr : 0 < r) (hW : 1 ≤ W) (e w : Pos) (he : ‖e‖ = 1)
    (hew : ⟪e, w⟫_ℝ = 0) (hw : ‖w‖ = W) : Continuous (tbQ β r e w) := by
  unfold tbQ
  refine Continuous.mul (continuous_id.mul continuous_const) ?_
  refine Continuous.inv₀ ((tb_Y0_norm_continuous r e w).pow 3) (fun τ => ?_)
  exact pow_ne_zero 3 (norm_ne_zero_iff.mpr (tb_Y0_ne r τ W hr hW e w he hew hw))

/-- Near `τ = 0`, `tbP` is at least `α / ((1+W)^3 r^2)`. -/
lemma tb_P_lower_small (r α W : ℝ) (hr : 0 < r) (hα : 0 ≤ α) (hW : 1 ≤ W) (e w : Pos)
    (he : ‖e‖ = 1) (hew : ⟪e, w⟫_ℝ = 0) (hw : ‖w‖ = W) (τ : ℝ) (hτ : |τ| ≤ r) :
    α / ((1 + W) ^ 3 * r ^ 2) ≤ tbP r α e w τ := by
  have hW0 : 0 ≤ W := by linarith
  have hup : ‖r • e + τ • w‖ ≤ r * (1 + W) := by
    have h := tb_Y0_upper r τ W hr.le e w he hw
    have h2 : |τ| * W ≤ r * W := mul_le_mul_of_nonneg_right hτ hW0
    nlinarith
  have hpos3 : 0 < ‖r • e + τ • w‖ ^ 3 :=
    pow_pos (tb_Y0_pos r τ W hr hW e w he hew hw) 3
  have hle : ‖r • e + τ • w‖ ^ 3 ≤ (r * (1 + W)) ^ 3 :=
    pow_le_pow_left₀ (norm_nonneg _) hup 3
  have hinv : ((r * (1 + W)) ^ 3)⁻¹ ≤ (‖r • e + τ • w‖ ^ 3)⁻¹ := inv_anti₀ hpos3 hle
  have hmul : r * α * ((r * (1 + W)) ^ 3)⁻¹ ≤ r * α * (‖r • e + τ • w‖ ^ 3)⁻¹ :=
    mul_le_mul_of_nonneg_left hinv (mul_nonneg hr.le hα)
  have hr' : r ≠ 0 := hr.ne'
  have hW1 : (1 + W) ≠ 0 := by linarith
  have heq : r * α * ((r * (1 + W)) ^ 3)⁻¹ = α / ((1 + W) ^ 3 * r ^ 2) := by
    field_simp
  unfold tbP
  linarith

/-- `|τ| W ≤ ‖Y₀ τ‖` pointwise, hence `|tbQ| ≤ |β| W^{-3} (τ^2)⁻¹` for `τ ≠ 0`. -/
lemma tb_Q_abs_le (β r W : ℝ) (hr : 0 < r) (hW : 1 ≤ W) (e w : Pos) (he : ‖e‖ = 1)
    (hew : ⟪e, w⟫_ℝ = 0) (hw : ‖w‖ = W) (τ : ℝ) (hτ : τ ≠ 0) :
    |tbQ β r e w τ| ≤ |β| / W ^ 3 * (τ ^ 2)⁻¹ := by
  have hW0 : 0 < W := by linarith
  have hDge : |τ| * W ≤ ‖r • e + τ • w‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [tb_Y0_sq r τ W e w he hew hw, mul_pow, sq_abs]
    nlinarith [sq_nonneg r]
  have hτpos : 0 < |τ| := abs_pos.mpr hτ
  have hτne : |τ| ≠ 0 := hτpos.ne'
  have hWne : W ≠ 0 := hW0.ne'
  have hDpos : 0 < (|τ| * W) ^ 3 := pow_pos (mul_pos hτpos hW0) 3
  have hle : (|τ| * W) ^ 3 ≤ ‖r • e + τ • w‖ ^ 3 :=
    pow_le_pow_left₀ (mul_nonneg (abs_nonneg τ) hW0.le) hDge 3
  have hinv : (‖r • e + τ • w‖ ^ 3)⁻¹ ≤ ((|τ| * W) ^ 3)⁻¹ := inv_anti₀ hDpos hle
  have hnn : 0 ≤ (‖r • e + τ • w‖ ^ 3)⁻¹ := inv_nonneg.2 (pow_nonneg (norm_nonneg _) 3)
  have hid : |τ| * |β| * ((|τ| * W) ^ 3)⁻¹ = |β| / W ^ 3 * (|τ| ^ 2)⁻¹ := by
    field_simp
  unfold tbQ
  rw [abs_mul, abs_mul, abs_of_nonneg hnn]
  calc |τ| * |β| * (‖r • e + τ • w‖ ^ 3)⁻¹
      ≤ |τ| * |β| * ((|τ| * W) ^ 3)⁻¹ :=
        mul_le_mul_of_nonneg_left hinv (mul_nonneg (abs_nonneg τ) (abs_nonneg β))
    _ = |β| / W ^ 3 * (|τ| ^ 2)⁻¹ := hid
    _ = |β| / W ^ 3 * (τ ^ 2)⁻¹ := by rw [sq_abs]

/-- The odd part integrates to zero over a symmetric interval. -/
lemma tb_Q_int_symm (β r W : ℝ) (hr : 0 < r) (hW : 1 ≤ W) (e w : Pos) (he : ‖e‖ = 1)
    (hew : ⟪e, w⟫_ℝ = 0) (hw : ‖w‖ = W) (ℓ : ℝ) :
    ∫ x in (-ℓ)..ℓ, tbQ β r e w x = 0 := by
  have hodd : ∀ x, tbQ β r e w (-x) = -tbQ β r e w x := by
    intro x
    unfold tbQ
    rw [tb_Y0_neg_norm r x W e w he hew hw]
    ring
  have h2 : ∫ x in (-ℓ)..ℓ, tbQ β r e w (-x) = -∫ x in (-ℓ)..ℓ, tbQ β r e w x := by
    simp only [hodd, intervalIntegral.integral_neg]
  have h3 := intervalIntegral.integral_comp_neg (a := -ℓ) (b := ℓ) (f := tbQ β r e w)
  simp only [neg_neg] at h3
  linarith

/-! ## Integrals of `(x^2)⁻¹` on one-sided intervals -/

lemma tb_sqinv_ii (p q : ℝ) (h : ∀ x ∈ uIcc p q, x ≠ 0) :
    IntervalIntegrable (fun x : ℝ => (x ^ 2)⁻¹) volume p q := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.inv₀ ((continuous_pow 2).continuousOn)
  intro x hx
  exact pow_ne_zero 2 (h x hx)

lemma tb_int_sq_inv_neg (ℓ a : ℝ) (hℓ : 0 < ℓ) (hℓa : ℓ ≤ a) :
    ∫ x in (-a)..(-ℓ), (x ^ 2)⁻¹ ≤ ℓ⁻¹ := by
  have hu : ∀ x ∈ uIcc (-a) (-ℓ), x ≠ 0 := by
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    intro h0
    linarith [hx.2]
  have hderiv : ∀ x ∈ uIcc (-a) (-ℓ), HasDerivAt (fun x : ℝ => -x⁻¹) ((x ^ 2)⁻¹) x := by
    intro x hx
    have h := (hasDerivAt_inv (hu x hx)).neg
    rwa [neg_neg] at h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (tb_sqinv_ii _ _ hu)]
  have ha : 0 ≤ a⁻¹ := inv_nonneg.2 (by linarith)
  simp only [inv_neg, neg_neg]
  linarith

lemma tb_int_sq_inv_pos (ℓ b : ℝ) (hℓ : 0 < ℓ) (hℓb : ℓ ≤ b) :
    ∫ x in ℓ..b, (x ^ 2)⁻¹ ≤ ℓ⁻¹ := by
  have hu : ∀ x ∈ uIcc ℓ b, x ≠ 0 := by
    intro x hx
    rw [uIcc_of_le hℓb] at hx
    intro h0
    linarith [hx.1]
  have hderiv : ∀ x ∈ uIcc ℓ b, HasDerivAt (fun x : ℝ => -x⁻¹) ((x ^ 2)⁻¹) x := by
    intro x hx
    have h := (hasDerivAt_inv (hu x hx)).neg
    rwa [neg_neg] at h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (tb_sqinv_ii _ _ hu)]
  have hb : 0 ≤ b⁻¹ := inv_nonneg.2 (by linarith)
  linarith

/-- `∫_{-a}^{b} (r + |τ|)^{-2} dτ ≤ 2 / r`. -/
lemma tb_int_abs_le (r a b : ℝ) (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫ τ in (-a)..b, ((r + |τ|) ^ 2)⁻¹ ≤ 2 / r := by
  have hcont : Continuous (fun τ : ℝ => ((r + |τ|) ^ 2)⁻¹) := by
    refine Continuous.inv₀ (continuous_const.add continuous_abs |>.pow 2) (fun τ => ?_)
    exact pow_ne_zero 2 (ne_of_gt (by linarith [abs_nonneg τ]))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-a) 0 : IntervalIntegrable (fun τ : ℝ => ((r + |τ|) ^ 2)⁻¹)
      volume (-a) 0)
    (hcont.intervalIntegrable 0 b : IntervalIntegrable (fun τ : ℝ => ((r + |τ|) ^ 2)⁻¹)
      volume 0 b)
  rw [← hsplit]
  have h1 := tb_int_neg_side r a hr ha
  have h2 := tb_int_pos_side r b hr hb
  have : 1 / r + 1 / r = 2 / r := by ring
  linarith


/-! ## Integral lower bounds for the two model pieces -/

/-- The even part: `∫_{-a}^{b} tbP ≥ 2 α / ((1+W)^3 r)`. -/
lemma tb_P_int_lower (r α W : ℝ) (hr : 0 < r) (hα : 0 ≤ α) (hW : 1 ≤ W) (e w : Pos)
    (he : ‖e‖ = 1) (hew : ⟪e, w⟫_ℝ = 0) (hw : ‖w‖ = W) (a b : ℝ) (hra : r ≤ a)
    (hrb : r ≤ b) :
    2 * α / (1 + W) ^ 3 / r ≤ ∫ x in (-a)..b, tbP r α e w x := by
  have hcont := tb_P_cont r α W hr hW e w he hew hw
  have hii : IntervalIntegrable (tbP r α e w) volume (-a) b := hcont.intervalIntegrable _ _
  have hf : 0 ≤ᵐ[volume.restrict (Set.Ioc (-a) b)] tbP r α e w :=
    Filter.Eventually.of_forall (fun x => tb_P_nonneg r α hr.le hα e w x)
  have h1 := intervalIntegral.integral_mono_interval (by linarith : -a ≤ -r)
    (by linarith : -r ≤ r) (by linarith : r ≤ b) hf hii
  have hii2 : IntervalIntegrable (tbP r α e w) volume (-r) r := hcont.intervalIntegrable _ _
  have hconst : IntervalIntegrable (fun _ : ℝ => α / ((1 + W) ^ 3 * r ^ 2)) volume (-r) r :=
    continuous_const.intervalIntegrable _ _
  have h2 : ∫ x in (-r)..r, α / ((1 + W) ^ 3 * r ^ 2) ≤ ∫ x in (-r)..r, tbP r α e w x :=
    intervalIntegral.integral_mono_on (by linarith) hconst hii2
      (fun x hx => tb_P_lower_small r α W hr hα hW e w he hew hw x
        (abs_le.mpr ⟨hx.1, hx.2⟩))
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  have heq : 2 * α / (1 + W) ^ 3 / r = (r - -r) * (α / ((1 + W) ^ 3 * r ^ 2)) := by
    have hr' : r ≠ 0 := hr.ne'
    have hW1 : (1 + W) ≠ 0 := by linarith
    field_simp
    ring
  linarith

/-- The odd part: `∫_{-a}^{b} tbQ ≥ -2 (CA / W^2) / ℓ`. -/
lemma tb_Q_int_lower (β r W CA ℓ a b : ℝ) (hr : 0 < r) (hW : 1 ≤ W) (e w : Pos)
    (he : ‖e‖ = 1) (hew : ⟪e, w⟫_ℝ = 0) (hw : ‖w‖ = W) (hℓ : 0 < ℓ) (hℓa : ℓ ≤ a)
    (hℓb : ℓ ≤ b) (hCA : 0 ≤ CA) (hβ : |β| ≤ CA * W) :
    -(2 * (CA / W ^ 2) / ℓ) ≤ ∫ x in (-a)..b, tbQ β r e w x := by
  have hW0 : 0 < W := by linarith
  have hc0 : 0 ≤ |β| / W ^ 3 := div_nonneg (abs_nonneg β) (pow_nonneg hW0.le 3)
  have hc_le : |β| / W ^ 3 ≤ CA / W ^ 2 := by
    rw [div_le_div_iff₀ (pow_pos hW0 3) (pow_pos hW0 2)]
    nlinarith [sq_nonneg W, mul_le_mul_of_nonneg_right hβ (sq_nonneg W)]
  have hQc : Continuous (tbQ β r e w) := tb_Q_cont β r W hr hW e w he hew hw
  have hs1 := intervalIntegral.integral_add_adjacent_intervals
    (hQc.intervalIntegrable (μ := volume) (-a) (-ℓ))
    (hQc.intervalIntegrable (μ := volume) (-ℓ) b)
  have hs2 := intervalIntegral.integral_add_adjacent_intervals
    (hQc.intervalIntegrable (μ := volume) (-ℓ) ℓ)
    (hQc.intervalIntegrable (μ := volume) ℓ b)
  have hmid := tb_Q_int_symm β r W hr hW e w he hew hw ℓ
  -- left piece
  have huL : ∀ x ∈ uIcc (-a) (-ℓ), x ≠ 0 := by
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    intro h0
    linarith [hx.2]
  have hL : -(|β| / W ^ 3 * ℓ⁻¹) ≤ ∫ x in (-a)..(-ℓ), tbQ β r e w x := by
    have hmono : ∫ x in (-a)..(-ℓ), (-(|β| / W ^ 3 * (x ^ 2)⁻¹)) ≤
        ∫ x in (-a)..(-ℓ), tbQ β r e w x := by
      apply intervalIntegral.integral_mono_on (by linarith)
        (((tb_sqinv_ii (-a) (-ℓ) huL).const_mul (|β| / W ^ 3)).neg)
        (hQc.intervalIntegrable _ _)
      intro x hx
      have hx0 : x ≠ 0 := huL x (by rw [uIcc_of_le (by linarith)]; exact hx)
      have h1 := tb_Q_abs_le β r W hr hW e w he hew hw x hx0
      have h2 := neg_abs_le (tbQ β r e w x)
      show -(|β| / W ^ 3 * (x ^ 2)⁻¹) ≤ tbQ β r e w x
      linarith
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hmono
    have hI := tb_int_sq_inv_neg ℓ a hℓ hℓa
    have := mul_le_mul_of_nonneg_left hI hc0
    linarith
  -- right piece
  have huR : ∀ x ∈ uIcc ℓ b, x ≠ 0 := by
    intro x hx
    rw [uIcc_of_le hℓb] at hx
    intro h0
    linarith [hx.1]
  have hR : -(|β| / W ^ 3 * ℓ⁻¹) ≤ ∫ x in ℓ..b, tbQ β r e w x := by
    have hmono : ∫ x in ℓ..b, (-(|β| / W ^ 3 * (x ^ 2)⁻¹)) ≤
        ∫ x in ℓ..b, tbQ β r e w x := by
      apply intervalIntegral.integral_mono_on hℓb
        (((tb_sqinv_ii ℓ b huR).const_mul (|β| / W ^ 3)).neg)
        (hQc.intervalIntegrable _ _)
      intro x hx
      have hx0 : x ≠ 0 := huR x (by rw [uIcc_of_le hℓb]; exact hx)
      have h1 := tb_Q_abs_le β r W hr hW e w he hew hw x hx0
      have h2 := neg_abs_le (tbQ β r e w x)
      show -(|β| / W ^ 3 * (x ^ 2)⁻¹) ≤ tbQ β r e w x
      linarith
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hmono
    have hI := tb_int_sq_inv_pos ℓ b hℓ hℓb
    have := mul_le_mul_of_nonneg_left hI hc0
    linarith
  have hcl : |β| / W ^ 3 * ℓ⁻¹ ≤ CA / W ^ 2 * ℓ⁻¹ :=
    mul_le_mul_of_nonneg_right hc_le (inv_nonneg.2 hℓ.le)
  have hid : 2 * (CA / W ^ 2) / ℓ = 2 * (CA / W ^ 2 * ℓ⁻¹) := by
    rw [div_eq_mul_inv]; ring
  rw [hid]
  linarith


/-- Continuity of `τ ↦ ((r + |τ|)^2)⁻¹` for `r > 0`. -/
lemma tb_abs_inv_cont (r : ℝ) (hr : 0 < r) : Continuous (fun τ : ℝ => ((r + |τ|) ^ 2)⁻¹) := by
  refine Continuous.inv₀ (continuous_const.add continuous_abs |>.pow 2) (fun τ => ?_)
  exact pow_ne_zero 2 (ne_of_gt (by linarith [abs_nonneg τ]))

/-- **Model lower bound** (`tb_model`). Given `κ, C_A, W`, there are `θ ∈ (0,1/100)`,
`c₀ > 0` and `c₁ ∈ (0,1)` such that for every model `Y₀ τ = r • e + τ • w` with `e ⟂ w`,
`‖e‖ = 1`, `‖w‖ = W`, and every pair of continuous perturbations `A ≈ A₀` (within `θ`) and
`Y ≈ Y₀` (within `θ (r + |τ|)`) on `[-a, b]`, with `⟪A₀, e⟫ ≥ κ`, `‖A₀‖ ≤ C_A`,
`0 < r ≤ c₁ ℓ`, `ℓ ≤ a, b`:
the integral `∫_{-a}^{b} ⟪A τ, K (Y τ)⟫ dτ` is at least `2 c₀ / r`, and `Y` obeys
`(r + |τ|)/4 ≤ ‖Y τ‖` on `[-a, b]`, `‖Y 0‖ ≤ 2 r`. -/
theorem tb_model (κ CA W : ℝ) (hκ : 0 < κ) (hCA : 0 ≤ CA) (hW : 1 ≤ W) :
    ∃ θ c₀ c₁ : ℝ, 0 < θ ∧ θ < 1 / 100 ∧ 0 < c₀ ∧ 0 < c₁ ∧ c₁ < 1 ∧
      ∀ (A₀ e w : Pos) (r a b ℓ : ℝ) (A Y : ℝ → Pos),
        ‖e‖ = 1 → ⟪e, w⟫_ℝ = 0 → ‖w‖ = W → κ ≤ ⟪A₀, e⟫_ℝ → ‖A₀‖ ≤ CA →
        0 < r → 0 < ℓ → r ≤ c₁ * ℓ → ℓ ≤ a → ℓ ≤ b →
        ContinuousOn A (Set.Icc (-a) b) → ContinuousOn Y (Set.Icc (-a) b) →
        (∀ τ ∈ Set.Icc (-a) b, ‖A τ - A₀‖ ≤ θ) →
        (∀ τ ∈ Set.Icc (-a) b, ‖Y τ - (r • e + τ • w)‖ ≤ θ * (r + |τ|)) →
        2 * (κ / (2 * (1 + W) ^ 3)) / r ≤ ∫ τ in (-a)..b, ⟪A τ, rieszKernel 2 (Y τ)⟫_ℝ ∧
        (∀ τ ∈ Set.Icc (-a) b, (r + |τ|) / 4 ≤ ‖Y τ‖) ∧ ‖Y 0‖ ≤ 2 * r := by
  have hK : 0 < (1 + W) ^ 3 := pow_pos (by linarith) 3
  have hD1 : 0 < 2 * (1 + W) ^ 3 * (33 + 352 * CA) :=
    mul_pos (mul_pos two_pos hK) (by linarith)
  have hD2 : 0 < 2 * (1 + W) ^ 3 * (1 + 2 * CA) :=
    mul_pos (mul_pos two_pos hK) (by linarith)
  obtain ⟨θ, hθ0, hθ1, hθle⟩ : ∃ θ : ℝ, 0 < θ ∧ θ < 1 / 100 ∧
      θ ≤ κ / (2 * (1 + W) ^ 3 * (33 + 352 * CA)) :=
    ⟨min (1 / 200) (κ / (2 * (1 + W) ^ 3 * (33 + 352 * CA))),
      lt_min (by norm_num) (div_pos hκ hD1),
      lt_of_le_of_lt (min_le_left _ _) (by norm_num), min_le_right _ _⟩
  obtain ⟨c₁, hc₁0, hc₁1, hc₁le⟩ : ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ < 1 ∧
      c₁ ≤ κ / (2 * (1 + W) ^ 3 * (1 + 2 * CA)) :=
    ⟨min (1 / 2) (κ / (2 * (1 + W) ^ 3 * (1 + 2 * CA))),
      lt_min (by norm_num) (div_pos hκ hD2),
      lt_of_le_of_lt (min_le_left _ _) (by norm_num), min_le_right _ _⟩
  -- the key numerical inequality
  have hsum : 2 * CA * c₁ + (32 + 352 * CA) * θ ≤ κ / (1 + W) ^ 3 := by
    have h1 := (le_div_iff₀ hD2).mp hc₁le
    have h2 := (le_div_iff₀ hD1).mp hθle
    rw [le_div_iff₀ hK]
    nlinarith [mul_nonneg hc₁0.le hK.le, mul_nonneg hθ0.le hK.le, mul_nonneg hCA hc₁0.le,
      mul_nonneg hCA hθ0.le]
  refine ⟨θ, κ / (2 * (1 + W) ^ 3), c₁, hθ0, hθ1, div_pos hκ (mul_pos two_pos hK), hc₁0, hc₁1, ?_⟩
  intro A₀ e w r a b ℓ A Y he hew hw hκα hA hr hℓ hrℓ hℓa hℓb hAc hYc hAθ hYθ
  have hr1 : r ≤ ℓ := by nlinarith
  have hra : r ≤ a := hr1.trans hℓa
  have hrb : r ≤ b := hr1.trans hℓb
  have hab : -a ≤ b := by linarith
  have hW0 : 0 ≤ W := by linarith
  have hα0 : 0 ≤ ⟪A₀, e⟫_ℝ := le_trans hκ.le hκα
  have hβ : |⟪A₀, w⟫_ℝ| ≤ CA * W := by
    calc |⟪A₀, w⟫_ℝ| ≤ ‖A₀‖ * ‖w‖ := abs_real_inner_le_norm A₀ w
      _ ≤ CA * W := mul_le_mul hA hw.le (norm_nonneg _) hCA
  -- lower bound on `‖Y τ‖`
  have hYlow : ∀ τ ∈ Set.Icc (-a) b, (r + |τ|) / 4 ≤ ‖Y τ‖ := by
    intro τ hτ
    have h1 := tb_Y0_lower r τ W hr.le hW e w he hew hw
    have h2 := hYθ τ hτ
    have h3 := norm_sub_norm_le (r • e + τ • w) (Y τ)
    rw [norm_sub_rev] at h3
    have h4 : θ * (r + |τ|) ≤ (1 / 4) * (r + |τ|) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith [abs_nonneg τ])
    linarith
  have hYne : ∀ τ ∈ Set.Icc (-a) b, Y τ ≠ 0 := by
    intro τ hτ
    apply norm_pos_iff.mp
    linarith [hYlow τ hτ, abs_nonneg τ]
  have hKc : ContinuousOn (fun τ => rieszKernel 2 (Y τ)) (Set.Icc (-a) b) :=
    fun τ hτ => (tb_K_continuousAt (hYne τ hτ)).comp_continuousWithinAt (hYc τ hτ)
  have hK0c : Continuous (fun τ : ℝ => rieszKernel 2 (r • e + τ • w)) := by
    refine continuous_iff_continuousAt.2 (fun τ => ?_)
    have hY0 : ContinuousAt (fun τ : ℝ => r • e + τ • w) τ := by fun_prop
    exact ContinuousAt.comp (f := fun τ : ℝ => r • e + τ • w) (x := τ)
      (tb_K_continuousAt (tb_Y0_ne r τ W hr hW e w he hew hw)) hY0
  have hIcont : ContinuousOn (fun τ => ⟪A τ, rieszKernel 2 (Y τ)⟫_ℝ) (Set.Icc (-a) b) :=
    hAc.inner hKc
  have hE1c : ContinuousOn (fun τ => ⟪A τ - A₀, rieszKernel 2 (Y τ)⟫_ℝ) (Set.Icc (-a) b) :=
    ((hAc.sub continuousOn_const)).inner hKc
  have hE2c : ContinuousOn (fun τ => ⟪A₀, rieszKernel 2 (Y τ) -
      rieszKernel 2 (r • e + τ • w)⟫_ℝ) (Set.Icc (-a) b) :=
    continuousOn_const.inner (hKc.sub hK0c.continuousOn)
  -- pointwise decomposition
  have hdec : ∀ τ : ℝ, ⟪A τ, rieszKernel 2 (Y τ)⟫_ℝ =
      (tbP r ⟪A₀, e⟫_ℝ e w τ + tbQ ⟪A₀, w⟫_ℝ r e w τ) +
        (⟪A τ - A₀, rieszKernel 2 (Y τ)⟫_ℝ +
          ⟪A₀, rieszKernel 2 (Y τ) - rieszKernel 2 (r • e + τ • w)⟫_ℝ) := by
    intro τ
    have := tb_inner_model A₀ e w r τ
    rw [inner_sub_left, inner_sub_right, this]
    ring
  have hPc : Continuous (tbP r ⟪A₀, e⟫_ℝ e w) := tb_P_cont r _ W hr hW e w he hew hw
  have hQc : Continuous (tbQ ⟪A₀, w⟫_ℝ r e w) := tb_Q_cont _ r W hr hW e w he hew hw
  have hPQ_ii : IntervalIntegrable (fun τ => tbP r ⟪A₀, e⟫_ℝ e w τ +
      tbQ ⟪A₀, w⟫_ℝ r e w τ) volume (-a) b :=
    (hPc.add hQc).intervalIntegrable _ _
  have hE_ii : IntervalIntegrable (fun τ => ⟪A τ - A₀, rieszKernel 2 (Y τ)⟫_ℝ +
      ⟪A₀, rieszKernel 2 (Y τ) - rieszKernel 2 (r • e + τ • w)⟫_ℝ) volume (-a) b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact hE1c.add hE2c
  have hE1_ii : IntervalIntegrable (fun τ => ⟪A τ - A₀, rieszKernel 2 (Y τ)⟫_ℝ) volume (-a) b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact hE1c
  have hE2_ii : IntervalIntegrable (fun τ => ⟪A₀, rieszKernel 2 (Y τ) -
      rieszKernel 2 (r • e + τ • w)⟫_ℝ) volume (-a) b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact hE2c
  have hsplit : ∫ τ in (-a)..b, ⟪A τ, rieszKernel 2 (Y τ)⟫_ℝ =
      (∫ τ in (-a)..b, tbP r ⟪A₀, e⟫_ℝ e w τ + tbQ ⟪A₀, w⟫_ℝ r e w τ) +
        ((∫ τ in (-a)..b, ⟪A τ - A₀, rieszKernel 2 (Y τ)⟫_ℝ) +
          ∫ τ in (-a)..b, ⟪A₀, rieszKernel 2 (Y τ) - rieszKernel 2 (r • e + τ • w)⟫_ℝ) := by
    rw [← intervalIntegral.integral_add hE1_ii hE2_ii,
      ← intervalIntegral.integral_add hPQ_ii hE_ii]
    · congr 1
      funext τ
      exact hdec τ
  -- pointwise bounds on the error pieces
  have hE1pt : ∀ τ ∈ Set.Icc (-a) b,
      ‖⟪A τ - A₀, rieszKernel 2 (Y τ)⟫_ℝ‖ ≤ 16 * θ * ((r + |τ|) ^ 2)⁻¹ := by
    intro τ hτ
    have hs : 0 < r + |τ| := by linarith [abs_nonneg τ]
    have hYn := hYlow τ hτ
    have hsq : ((r + |τ|) / 4) ^ 2 ≤ ‖Y τ‖ ^ 2 := pow_le_pow_left₀ (by linarith) hYn 2
    have hinv : (‖Y τ‖ ^ 2)⁻¹ ≤ (((r + |τ|) / 4) ^ 2)⁻¹ :=
      inv_anti₀ (pow_pos (by linarith) 2) hsq
    have hid : (((r + |τ|) / 4) ^ 2)⁻¹ = 16 * ((r + |τ|) ^ 2)⁻¹ := by
      have hs' : r + |τ| ≠ 0 := hs.ne'
      field_simp
      ring
    have hK := tb_K_norm (hYne τ hτ)
    calc ‖⟪A τ - A₀, rieszKernel 2 (Y τ)⟫_ℝ‖
        ≤ ‖A τ - A₀‖ * ‖rieszKernel 2 (Y τ)‖ := norm_inner_le_norm _ _
      _ ≤ θ * (‖Y τ‖ ^ 2)⁻¹ := by
          rw [hK]
          exact mul_le_mul_of_nonneg_right (hAθ τ hτ) (inv_nonneg.2 (sq_nonneg _))
      _ ≤ θ * (16 * ((r + |τ|) ^ 2)⁻¹) := by
          rw [← hid]
          exact mul_le_mul_of_nonneg_left hinv hθ0.le
      _ = 16 * θ * ((r + |τ|) ^ 2)⁻¹ := by ring
  have hE2pt : ∀ τ ∈ Set.Icc (-a) b,
      ‖⟪A₀, rieszKernel 2 (Y τ) - rieszKernel 2 (r • e + τ • w)⟫_ℝ‖ ≤
        176 * CA * θ * ((r + |τ|) ^ 2)⁻¹ := by
    intro τ hτ
    have hs : 0 < r + |τ| := by linarith [abs_nonneg τ]
    have hm : 0 < (r + |τ|) / 2 := by linarith
    have hm0 : (r + |τ|) / 2 ≤ ‖r • e + τ • w‖ := tb_Y0_lower r τ W hr.le hW e w he hew hw
    have h4 : θ * (r + |τ|) ≤ (1 / 4) * (r + |τ|) :=
      mul_le_mul_of_nonneg_right (by linarith) hs.le
    have hd : ‖Y τ - (r • e + τ • w)‖ ≤ (r + |τ|) / 2 / 2 := by
      linarith [hYθ τ hτ]
    have hlip := tb_K_lip (Y τ) (r • e + τ • w) ((r + |τ|) / 2) hm hm0 hd
    have hbound : 22 * ‖Y τ - (r • e + τ • w)‖ / ((r + |τ|) / 2) ^ 3 ≤
        176 * θ * ((r + |τ|) ^ 2)⁻¹ := by
      have hpos3 : 0 < ((r + |τ|) / 2) ^ 3 := pow_pos hm 3
      rw [div_le_iff₀ hpos3]
      have hs' : r + |τ| ≠ 0 := hs.ne'
      have hid2 : 176 * θ * ((r + |τ|) ^ 2)⁻¹ * ((r + |τ|) / 2) ^ 3 =
          22 * (θ * (r + |τ|)) := by
        field_simp
        ring
      rw [hid2]
      linarith [hYθ τ hτ]
    have hA0 := norm_inner_le_norm (𝕜 := ℝ) A₀ (rieszKernel 2 (Y τ) - rieszKernel 2 (r • e + τ • w))
    calc ‖⟪A₀, rieszKernel 2 (Y τ) - rieszKernel 2 (r • e + τ • w)⟫_ℝ‖
        ≤ ‖A₀‖ * ‖rieszKernel 2 (Y τ) - rieszKernel 2 (r • e + τ • w)‖ := hA0
      _ ≤ CA * (22 * ‖Y τ - (r • e + τ • w)‖ / ((r + |τ|) / 2) ^ 3) :=
          mul_le_mul hA hlip (norm_nonneg _) hCA
      _ ≤ CA * (176 * θ * ((r + |τ|) ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hbound hCA
      _ = 176 * CA * θ * ((r + |τ|) ^ 2)⁻¹ := by ring
  -- integrated error bounds
  have hI1 : ‖∫ τ in (-a)..b, ⟪A τ - A₀, rieszKernel 2 (Y τ)⟫_ℝ‖ ≤ 32 * θ / r := by
    have hg : IntervalIntegrable (fun τ : ℝ => 16 * θ * ((r + |τ|) ^ 2)⁻¹) volume (-a) b :=
      (tb_abs_inv_cont r hr).const_mul _ |>.intervalIntegrable _ _
    have h := intervalIntegral.norm_integral_le_of_norm_le hab
      (Filter.Eventually.of_forall (fun τ => fun hτ => hE1pt τ ⟨hτ.1.le, hτ.2⟩)) hg
    rw [intervalIntegral.integral_const_mul] at h
    have h2 := tb_int_abs_le r a b hr (by linarith) (by linarith)
    have h3 : 16 * θ * (2 / r) = 32 * θ / r := by ring
    have h4 : (16 * θ) * ∫ τ in (-a)..b, ((r + |τ|) ^ 2)⁻¹ ≤ (16 * θ) * (2 / r) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    linarith
  have hI2 : ‖∫ τ in (-a)..b, ⟪A₀, rieszKernel 2 (Y τ) -
      rieszKernel 2 (r • e + τ • w)⟫_ℝ‖ ≤ 352 * CA * θ / r := by
    have hg : IntervalIntegrable (fun τ : ℝ => 176 * CA * θ * ((r + |τ|) ^ 2)⁻¹) volume (-a) b :=
      (tb_abs_inv_cont r hr).const_mul _ |>.intervalIntegrable _ _
    have h := intervalIntegral.norm_integral_le_of_norm_le hab
      (Filter.Eventually.of_forall (fun τ => fun hτ => hE2pt τ ⟨hτ.1.le, hτ.2⟩)) hg
    rw [intervalIntegral.integral_const_mul] at h
    have h2 := tb_int_abs_le r a b hr (by linarith) (by linarith)
    have h3 : 176 * CA * θ * (2 / r) = 352 * CA * θ / r := by ring
    have h4 : (176 * CA * θ) * ∫ τ in (-a)..b, ((r + |τ|) ^ 2)⁻¹ ≤
        (176 * CA * θ) * (2 / r) :=
      mul_le_mul_of_nonneg_left h2 (by have := mul_nonneg hCA hθ0.le; linarith)
    linarith
  have hI1' : -(32 * θ / r) ≤ ∫ τ in (-a)..b, ⟪A τ - A₀, rieszKernel 2 (Y τ)⟫_ℝ := by
    have h := hI1
    rw [Real.norm_eq_abs] at h
    exact (abs_le.mp h).1
  have hI2' : -(352 * CA * θ / r) ≤ ∫ τ in (-a)..b, ⟪A₀, rieszKernel 2 (Y τ) -
      rieszKernel 2 (r • e + τ • w)⟫_ℝ := by
    have h := hI2
    rw [Real.norm_eq_abs] at h
    exact (abs_le.mp h).1
  -- main term and the odd part
  have hP' := tb_P_int_lower r ⟪A₀, e⟫_ℝ W hr hα0 hW e w he hew hw a b hra hrb
  have hQ' := tb_Q_int_lower ⟪A₀, w⟫_ℝ r W CA ℓ a b hr hW e w he hew hw hℓ hℓa hℓb hCA hβ
  have hκP : 2 * κ / (1 + W) ^ 3 / r ≤ 2 * ⟪A₀, e⟫_ℝ / (1 + W) ^ 3 / r := by
    apply div_le_div_of_nonneg_right _ hr.le
    apply div_le_div_of_nonneg_right _ hK.le
    linarith
  have hQℓ : 2 * (CA / W ^ 2) / ℓ ≤ 2 * CA * c₁ / r := by
    have h1 : CA / W ^ 2 ≤ CA := div_le_self hCA (one_le_pow₀ hW)
    have h2 : CA / ℓ ≤ CA * c₁ / r := by
      rw [div_le_div_iff₀ hℓ hr]
      nlinarith [mul_le_mul_of_nonneg_left hrℓ hCA]
    have h3 : (CA / W ^ 2) / ℓ ≤ CA / ℓ := div_le_div_of_nonneg_right h1 hℓ.le
    have h5 : 2 * (CA / W ^ 2) / ℓ = 2 * ((CA / W ^ 2) / ℓ) := by ring
    have h6 : 2 * CA * c₁ / r = 2 * (CA * c₁ / r) := by ring
    rw [h5, h6]
    linarith [h3.trans h2]
  -- the numerical budget
  have hsum' : 2 * CA * c₁ + 32 * θ + 352 * CA * θ ≤ κ / (1 + W) ^ 3 := by
    linarith [hsum, show (32 + 352 * CA) * θ = 32 * θ + 352 * CA * θ by ring]
  have key : 2 * (κ / (2 * (1 + W) ^ 3)) / r + (2 * CA * c₁ / r + 32 * θ / r + 352 * CA * θ / r)
      ≤ 2 * κ / (1 + W) ^ 3 / r := by
    have h := div_le_div_of_nonneg_right hsum' hr.le
    have e1 : 2 * (κ / (2 * (1 + W) ^ 3)) / r + (κ / (1 + W) ^ 3) / r =
        2 * κ / (1 + W) ^ 3 / r := by
      field_simp
      try ring
    have e2 : (2 * CA * c₁ + 32 * θ + 352 * CA * θ) / r =
        2 * CA * c₁ / r + 32 * θ / r + 352 * CA * θ / r := by ring
    linarith
  -- assemble
  have hPQsplit : ∫ τ in (-a)..b, (tbP r ⟪A₀, e⟫_ℝ e w τ + tbQ ⟪A₀, w⟫_ℝ r e w τ) =
      (∫ τ in (-a)..b, tbP r ⟪A₀, e⟫_ℝ e w τ) + ∫ τ in (-a)..b, tbQ ⟪A₀, w⟫_ℝ r e w τ :=
    intervalIntegral.integral_add (hPc.intervalIntegrable (μ := volume) _ _)
      (hQc.intervalIntegrable (μ := volume) _ _)
  refine ⟨?_, hYlow, ?_⟩
  · rw [hsplit, hPQsplit]
    linarith [hP', hκP, hQ', hI1', hI2', key]
  · have h1 : ‖Y 0 - (r • e + (0 : ℝ) • w)‖ ≤ θ * (r + |(0 : ℝ)|) :=
      hYθ 0 ⟨by linarith, by linarith⟩
    simp only [zero_smul, add_zero, abs_zero] at h1
    have h2 : ‖r • e‖ = r := by
      rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos hr]
    have h3 : ‖Y 0‖ ≤ ‖Y 0 - r • e‖ + ‖r • e‖ := by
      have := norm_add_le (Y 0 - r • e) (r • e)
      rwa [sub_add_cancel] at this
    have h4 : θ * r ≤ r := by nlinarith
    linarith

end RieszChaos
