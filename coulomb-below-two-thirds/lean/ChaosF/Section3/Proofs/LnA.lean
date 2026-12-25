module

public import ChaosF.Section2.Proofs.VirialSoftened

/-! # Part F, Section 3: the vector field `T = grad(g(|x|))` of the line action, pure facts (no particles)

`la_g ε r = 1 + log(1 + r/ε)`, `la_T ε x = (la_g ε |x| / |x|) • x`.  Facts A1, A3, A4, A5 of the line brief.
The force bounds (A6) are in `LnA6`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF

/-- `g(r) = 1 + log(1 + r/ε)`. -/
noncomputable def la_g (ε r : ℝ) : ℝ := 1 + Real.log (1 + r / ε)

/-- `T x = (g(|x|)/|x|) • x`; `T 0 = 0`. -/
noncomputable def la_T (ε : ℝ) (x : Pos) : Pos := (la_g ε ‖x‖ / ‖x‖) • x

lemma la_g_ge_one {ε r : ℝ} (hε : 0 < ε) (hr : 0 ≤ r) : 1 ≤ la_g ε r := by
  unfold la_g
  have h : 0 ≤ Real.log (1 + r / ε) :=
    Real.log_nonneg (by have := div_nonneg hr hε.le; linarith)
  linarith

lemma la_g_mono {ε a b : ℝ} (hε : 0 < ε) (ha : 0 ≤ a) (hab : a ≤ b) :
    la_g ε a ≤ la_g ε b := by
  unfold la_g
  have h1 : 0 < 1 + a / ε := by have := div_nonneg ha hε.le; linarith
  have h2 : 1 + a / ε ≤ 1 + b / ε := by
    have := div_le_div_of_nonneg_right hab hε.le; linarith
  have := Real.log_le_log h1 h2
  linarith

/-- `g(a) - g(b) ≥ (a-b)/(ε+a)` for `0 ≤ b ≤ a`. -/
lemma la_gdiff_lower {ε a b : ℝ} (hε : 0 < ε) (hb : 0 ≤ b) (hab : b ≤ a) :
    (a - b) / (ε + a) ≤ la_g ε a - la_g ε b := by
  unfold la_g
  have hu : 0 < 1 + a / ε := by have := div_nonneg (by linarith : (0:ℝ) ≤ a) hε.le; linarith
  have hv : 0 < 1 + b / ε := by have := div_nonneg hb hε.le; linarith
  have key := Real.one_sub_inv_le_log_of_pos (div_pos hu hv)
  rw [inv_div, Real.log_div hu.ne' hv.ne'] at key
  have e : 1 - (1 + b / ε) / (1 + a / ε) = (a - b) / (ε + a) := by
    have h1 : ε + a ≠ 0 := (by linarith : (0:ℝ) < ε + a).ne'
    have h2 : ε ≠ 0 := hε.ne'
    field_simp
    ring
  linarith

/-- `g(a) - g(b) <= (a-b)/b` for `0 < b <= a`. -/
lemma la_gdiff_upper {ε a b : ℝ} (hε : 0 < ε) (hb : 0 < b) (hab : b ≤ a) :
    la_g ε a - la_g ε b ≤ (a - b) / b := by
  unfold la_g
  have hu : 0 < 1 + a / ε := by have := div_nonneg (by linarith : (0:ℝ) ≤ a) hε.le; linarith
  have hv : 0 < 1 + b / ε := by have := div_nonneg hb.le hε.le; linarith
  have key := Real.log_le_sub_one_of_pos (div_pos hu hv)
  rw [Real.log_div hu.ne' hv.ne'] at key
  have e : (1 + a / ε) / (1 + b / ε) - 1 = (a - b) / (ε + b) := by
    field_simp
    ring
  have h3 : (a - b) / (ε + b) ≤ (a - b) / b :=
    div_le_div_of_nonneg_left (by linarith) hb (by linarith)
  linarith

/-- `(a-b)(g(a)-g(b)) ≥ (a-b)^2/(ε+a+b)` for `a, b ≥ 0`. -/
lemma la_gdiff_mul {ε a b : ℝ} (hε : 0 < ε) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a - b) ^ 2 / (ε + a + b) ≤ (a - b) * (la_g ε a - la_g ε b) := by
  rcases le_total b a with h | h
  · have h1 := la_gdiff_lower hε hb h
    have hab : 0 ≤ a - b := by linarith
    calc (a - b) ^ 2 / (ε + a + b) ≤ (a - b) ^ 2 / (ε + a) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      _ = (a - b) * ((a - b) / (ε + a)) := by ring
      _ ≤ (a - b) * (la_g ε a - la_g ε b) := mul_le_mul_of_nonneg_left h1 hab
  · have h1 := la_gdiff_lower hε ha h
    have hab : 0 ≤ b - a := by linarith
    have e1 : (a - b) * (la_g ε a - la_g ε b) = (b - a) * (la_g ε b - la_g ε a) := by ring
    have e2 : (a - b) ^ 2 = (b - a) ^ 2 := by ring
    have e3 : ε + a + b = ε + b + a := by ring
    rw [e1, e2, e3]
    calc (b - a) ^ 2 / (ε + b + a) ≤ (b - a) ^ 2 / (ε + b) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      _ = (b - a) * ((b - a) / (ε + b)) := by ring
      _ ≤ (b - a) * (la_g ε b - la_g ε a) := mul_le_mul_of_nonneg_left h1 hab

/-- A1: `‖T x‖ ≤ g(|x|)`. -/
lemma la_T_norm_le {ε : ℝ} (hε : 0 < ε) (x : Pos) : ‖la_T ε x‖ ≤ la_g ε ‖x‖ := by
  unfold la_T
  rw [norm_smul, Real.norm_eq_abs]
  by_cases hx : x = 0
  · subst hx
    simp only [norm_zero, mul_zero]
    unfold la_g
    simp
  · have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hg := la_g_ge_one hε (norm_nonneg x)
    rw [abs_div, abs_of_pos hr, abs_of_nonneg (by linarith : (0:ℝ) ≤ la_g ε ‖x‖),
      div_mul_cancel₀ _ hr.ne']

/-- A1: `⟪T x, x⟫ = g(|x|) |x|`. -/
lemma la_T_inner_self {ε : ℝ} (x : Pos) : inner ℝ (la_T ε x) x = la_g ε ‖x‖ * ‖x‖ := by
  unfold la_T
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
  by_cases hx : x = 0
  · subst hx
    simp
  · have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    field_simp

/-- Real form of A4 (the expansion `⟪Tx-Ty,x-y⟫ = (g_a-g_b)(a-b) + (ab-p)(g_a/a+g_b/b)`). -/
lemma la_real_expand (ga gb a b p : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ga * a - (ga / a) * p - (gb / b) * p + gb * b
      = (ga - gb) * (a - b) + (a * b - p) * (ga / a + gb / b) := by
  field_simp
  ring

/-- The expansion of `⟪Tx - Ty, x - y⟫` in terms of norms and `⟪x,y⟫`. -/
lemma la_inner_expand {ε : ℝ} {x y : Pos} (hx : x ≠ 0) (hy : y ≠ 0) :
    inner ℝ (la_T ε x - la_T ε y) (x - y)
      = la_g ε ‖x‖ * ‖x‖ - (la_g ε ‖x‖ / ‖x‖) * inner ℝ x y
        - (la_g ε ‖y‖ / ‖y‖) * inner ℝ x y + la_g ε ‖y‖ * ‖y‖ := by
  have hyx : inner ℝ y x = inner ℝ x y := real_inner_comm _ _
  unfold la_T
  have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hyn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  rw [hyx]
  field_simp
  ring

/-- Real core of A4 and A5: with `s = ab - p`, `‖x-y‖² = (a-b)² + 2s`. -/
lemma la_norm_sq_sub {x y : Pos} :
    ‖x - y‖ ^ 2 = (‖x‖ - ‖y‖) ^ 2 + 2 * (‖x‖ * ‖y‖ - inner ℝ x y) := by
  rw [norm_sub_sq_real]
  ring

/-- A4: `‖x-y‖² / (ε+|x|+|y|) ≤ ⟪Tx-Ty, x-y⟫` for `x, y ≠ 0`. -/
theorem la_inner_lower {ε : ℝ} (hε : 0 < ε) {x y : Pos} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖x - y‖ ^ 2 / (ε + ‖x‖ + ‖y‖) ≤ inner ℝ (la_T ε x - la_T ε y) (x - y) := by
  have ha : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hb : 0 < ‖y‖ := norm_pos_iff.mpr hy
  set a := ‖x‖ with ha_def
  set b := ‖y‖ with hb_def
  set p := inner ℝ x y with hp_def
  set ga := la_g ε a with hga_def
  set gb := la_g ε b with hgb_def
  have hga : 1 ≤ ga := la_g_ge_one hε ha.le
  have hgb : 1 ≤ gb := la_g_ge_one hε hb.le
  have hp : p ≤ a * b := by
    have := real_inner_le_norm x y
    have h2 : ‖x‖ * ‖y‖ = a * b := rfl
    nlinarith
  have hD : 0 < ε + a + b := by linarith
  have hexp := la_inner_expand (ε := ε) hx hy
  rw [hexp, la_real_expand ga gb a b p ha hb]
  have hn := la_norm_sq_sub (x := x) (y := y)
  rw [hn]
  have hd := la_gdiff_mul hε ha.le hb.le
  have h2 : 2 / (ε + a + b) ≤ ga / a + gb / b := by
    have h1 : 1 / a ≤ ga / a := div_le_div_of_nonneg_right hga ha.le
    have h1' : 1 / b ≤ gb / b := div_le_div_of_nonneg_right hgb hb.le
    have h3 : 2 / (ε + a + b) ≤ 1 / a + 1 / b := by
      rw [div_add_div _ _ ha.ne' hb.ne', div_le_div_iff₀ hD (by positivity)]
      nlinarith [sq_nonneg (a - b), mul_pos ha hb, hε]
    linarith
  have hab0 : 0 < a * b := mul_pos ha hb
  have hs : 0 ≤ a * b - p := by linarith
  have hk : 2 * (a * b - p) / (ε + a + b) ≤ (a * b - p) * (ga / a + gb / b) := by
    have : 2 * (a * b - p) / (ε + a + b) = (a * b - p) * (2 / (ε + a + b)) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left h2 hs
  have esplit : ((a - b) ^ 2 + 2 * (a * b - p)) / (ε + a + b)
      = (a - b) ^ 2 / (ε + a + b) + 2 * (a * b - p) / (ε + a + b) := by
    rw [add_div]
  rw [esplit]
  linarith

/-- A5 (real core): if `a, b ≤ d` where `d² = (a-b)²+2s`, then `s ≥ ab/2`. -/
lemma la_s_lower {a b p d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hpd : d ^ 2 = (a - b) ^ 2 + 2 * (a * b - p))
    (hda : a ≤ d) (hdb : b ≤ d) : a * b / 2 ≤ a * b - p := by
  have h1 : a ^ 2 ≤ d ^ 2 := by nlinarith
  have h2 : b ^ 2 ≤ d ^ 2 := by nlinarith
  rcases le_total a b with h | h
  · nlinarith
  · nlinarith

/-- A5: `‖x-y‖/2 ≤ ⟪Tx-Ty, x-y⟫` when `‖x-y‖ ≥ ‖x‖` and `‖x-y‖ ≥ ‖y‖`, `x, y ≠ 0`. -/
theorem la_inner_long {ε : ℝ} (hε : 0 < ε) {x y : Pos} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxd : ‖x‖ ≤ ‖x - y‖) (hyd : ‖y‖ ≤ ‖x - y‖) :
    ‖x - y‖ / 2 ≤ inner ℝ (la_T ε x - la_T ε y) (x - y) := by
  have ha : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hb : 0 < ‖y‖ := norm_pos_iff.mpr hy
  set a := ‖x‖ with ha_def
  set b := ‖y‖ with hb_def
  set p := inner ℝ x y with hp_def
  set ga := la_g ε a with hga_def
  set gb := la_g ε b with hgb_def
  have hga : 1 ≤ ga := la_g_ge_one hε ha.le
  have hgb : 1 ≤ gb := la_g_ge_one hε hb.le
  have hexp := la_inner_expand (ε := ε) hx hy
  rw [hexp, la_real_expand ga gb a b p ha hb]
  have hn := la_norm_sq_sub (x := x) (y := y)
  have hs := la_s_lower ha.le hb.le (d := ‖x - y‖) (by rw [hn]) hxd hyd
  have hd := la_gdiff_mul hε ha.le hb.le
  have hdiff : 0 ≤ (a - b) * (ga - gb) := le_trans (by positivity) hd
  have hw : 0 ≤ ga / a + gb / b - (1 / a + 1 / b) := by
    have h1 : 1 / a ≤ ga / a := div_le_div_of_nonneg_right hga ha.le
    have h1' : 1 / b ≤ gb / b := div_le_div_of_nonneg_right hgb hb.le
    linarith
  have hsum : a * b / 2 * (1 / a + 1 / b) = (a + b) / 2 := by
    field_simp
    ring
  have hsn : (a * b - p) * (1 / a + 1 / b) ≥ a * b / 2 * (1 / a + 1 / b) :=
    mul_le_mul_of_nonneg_right hs (by positivity)
  have hdn : ‖x - y‖ ≤ a + b := norm_sub_le x y
  have hsq : 0 ≤ (a - b) * (ga - gb) := hdiff
  have hmul : (a * b - p) * (ga / a + gb / b) ≥ (a * b - p) * (1 / a + 1 / b) := by
    have : (a * b - p) * (ga / a + gb / b - (1 / a + 1 / b)) ≥ 0 :=
      mul_nonneg (by linarith [mul_pos ha hb]) hw
    nlinarith
  linarith

/-- A3: `|x| ‖T x - T y‖ ≤ 6 Λ |x - y|` when `g(|x|), g(|y|) ≤ Λ`, `x, y ≠ 0`. -/
theorem la_T_sub_le {ε Λ : ℝ} (hε : 0 < ε) {x y : Pos} (hx : x ≠ 0) (hy : y ≠ 0)
    (hΛx : la_g ε ‖x‖ ≤ Λ) (hΛy : la_g ε ‖y‖ ≤ Λ) :
    ‖x‖ * ‖la_T ε x - la_T ε y‖ ≤ 6 * Λ * ‖x - y‖ := by
  have ha : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hb : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hga : 1 ≤ la_g ε ‖x‖ := la_g_ge_one hε ha.le
  have hgb : 1 ≤ la_g ε ‖y‖ := la_g_ge_one hε hb.le
  have hd0 : 0 ≤ ‖x - y‖ := norm_nonneg _
  have hΛ1 : 1 ≤ Λ := le_trans hga hΛx
  have hbd : |‖x‖ - ‖y‖| ≤ ‖x - y‖ := abs_norm_sub_norm_le x y
  have hbd' : |‖y‖ - ‖x‖| ≤ ‖x - y‖ := by rw [abs_sub_comm]; exact hbd
  rcases le_or_gt ‖x‖ (2 * ‖y‖) with h | h
  · set a := ‖x‖ with ha_def
    set b := ‖y‖ with hb_def
    set d := ‖x - y‖ with hd_def
    set ga := la_g ε a with hga_def
    set gb := la_g ε b with hgb_def
    set u := |a⁻¹ - b⁻¹| with hu_def
    have key : la_T ε x - la_T ε y
        = ga • (a⁻¹ • (x - y) + (a⁻¹ - b⁻¹) • y) + (ga - gb) • (b⁻¹ • y) := by
      unfold la_T
      rw [← ha_def, ← hb_def, ← hga_def, ← hgb_def]
      module
    have hby : ‖b⁻¹ • y‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hb, inv_mul_cancel₀ hb.ne']
    have hA : ‖la_T ε x - la_T ε y‖ ≤ ga * (a⁻¹ * d + u * b) + |ga - gb| := by
      rw [key]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, hby, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by linarith : (0:ℝ) ≤ ga)]
      refine add_le_add ?_ le_rfl
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos ha]
    have hu : u * (a * b) = |a - b| := by
      have e2 : a⁻¹ - b⁻¹ = (b - a) * (a⁻¹ * b⁻¹) := by
        field_simp
      rw [hu_def, e2, abs_mul, abs_of_pos (by positivity : (0:ℝ) < a⁻¹ * b⁻¹), abs_sub_comm]
      field_simp
    have hB : a * (a⁻¹ * d + u * b) = d + |a - b| := by
      have : a * (a⁻¹ * d + u * b) = a * a⁻¹ * d + u * (a * b) := by ring
      rw [this, mul_inv_cancel₀ ha.ne', hu, one_mul]
    have hC : a * |ga - gb| ≤ 2 * d := by
      rcases le_total b a with hba | hab
      · have h1 := la_gdiff_upper hε hb hba
        have h2 := la_g_mono hε hb.le hba
        rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ ga - gb)]
        have hab2 : a / b ≤ 2 := by rw [div_le_iff₀ hb]; linarith
        calc a * (ga - gb) ≤ a * ((a - b) / b) := mul_le_mul_of_nonneg_left h1 ha.le
          _ = (a - b) * (a / b) := by ring
          _ ≤ (a - b) * 2 := mul_le_mul_of_nonneg_left hab2 (by linarith)
          _ ≤ 2 * d := by linarith [le_abs_self (a - b)]
      · have h1 := la_gdiff_upper hε ha hab
        have h2 := la_g_mono hε ha.le hab
        rw [abs_sub_comm, abs_of_nonneg (by linarith : (0:ℝ) ≤ gb - ga)]
        calc a * (gb - ga) ≤ a * ((b - a) / a) := mul_le_mul_of_nonneg_left h1 ha.le
          _ = b - a := by field_simp
          _ ≤ 2 * d := by linarith [le_abs_self (b - a)]
    have hgd : ga * d ≤ Λ * d := mul_le_mul_of_nonneg_right hΛx hd0
    have hfin : a * ‖la_T ε x - la_T ε y‖ ≤ a * (ga * (a⁻¹ * d + u * b) + |ga - gb|) :=
      mul_le_mul_of_nonneg_left hA ha.le
    have hexp : a * (ga * (a⁻¹ * d + u * b) + |ga - gb|)
        = ga * (d + |a - b|) + a * |ga - gb| := by
      rw [← hB]; ring
    have hab_le : |a - b| ≤ d := hbd
    nlinarith [mul_le_mul_of_nonneg_left hab_le (by linarith : (0:ℝ) ≤ ga)]
  · have hxy : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := (le_abs_self _).trans hbd
    have hT : ‖la_T ε x - la_T ε y‖ ≤ 2 * Λ := by
      refine (norm_sub_le _ _).trans ?_
      linarith [(la_T_norm_le hε x).trans hΛx, (la_T_norm_le hε y).trans hΛy]
    have hd2 : ‖x‖ ≤ 2 * ‖x - y‖ := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hT ha.le, mul_le_mul_of_nonneg_right hd2 (by linarith : (0:ℝ) ≤ Λ)]
