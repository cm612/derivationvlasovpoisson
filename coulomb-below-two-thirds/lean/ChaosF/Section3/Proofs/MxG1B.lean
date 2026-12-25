module

public import ChaosF.Section3.Proofs.MxG1A
public import ChaosF.Section3.Proofs.MxJ
public import ChaosF.Section3.Proofs.MxG
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section
namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

/-- The smooth cutoff profile: `1` for `s ≤ 1`, `0` for `s ≥ 4`. -/
noncomputable def mx_h (s : ℝ) : ℝ := Real.smoothTransition ((4 - s) / 3)

/-- The symbol `q(v) = (pw v)^(-2)`. -/
noncomputable def mx_q (hh A0 bb W : ℝ) (v : Pos) : ℝ := mx_pw hh A0 bb W v ^ (-2 : ℝ)

/-- The cutoff `om_x(v) = h(|x|² (pw v)^(-2))`. -/
noncomputable def mx_om (hh A0 bb W : ℝ) (x v : Pos) : ℝ :=
  mx_h (‖x‖ ^ 2 * (mx_pw hh A0 bb W v) ^ (-2 : ℝ))


lemma mx_g_mul {W r : ℝ} (hW : 0 < W) :
    W ^ ((1 : ℝ) / 2) ≤ ((1 + r ^ 2) / (W ^ 2 + r ^ 2)) ^ ((3 : ℝ) / 4) * (W ^ 2 + r ^ 2) := by
  have hT : 0 < W ^ 2 + r ^ 2 := by positivity
  set T := W ^ 2 + r ^ 2 with hTdef
  have hq : (1 / T) ^ ((3 : ℝ) / 4) ≤ ((1 + r ^ 2) / T) ^ ((3 : ℝ) / 4) :=
    Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right (by linarith [sq_nonneg r]) hT.le)
      (by norm_num)
  have key : (1 / T) ^ ((3 : ℝ) / 4) * T = T ^ ((1 : ℝ) / 4) := by
    rw [Real.div_rpow zero_le_one hT.le, Real.one_rpow, one_div,
      inv_mul_eq_iff_eq_mul₀ (by positivity), ← Real.rpow_add hT]
    norm_num
  have hT1 : (W ^ 2) ^ ((1 : ℝ) / 4) ≤ T ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow (by positivity) (by nlinarith [sq_nonneg r]) (by norm_num)
  have hWW : (W ^ 2) ^ ((1 : ℝ) / 4) = W ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hW.le]
    norm_num
  calc W ^ ((1 : ℝ) / 2) = (W ^ 2) ^ ((1 : ℝ) / 4) := hWW.symm
    _ ≤ T ^ ((1 : ℝ) / 4) := hT1
    _ = (1 / T) ^ ((3 : ℝ) / 4) * T := key.symm
    _ ≤ ((1 + r ^ 2) / T) ^ ((3 : ℝ) / 4) * T := mul_le_mul_of_nonneg_right hq hT.le

lemma mx_X_T {hh A0 bb W : ℝ} (hA : 0 ≤ A0) (hb : 0 < bb) (hW : 0 < W)
    (hbb : 100 * hh * W ^ ((3 : ℝ) / 2) ≤ bb) (r : ℝ) :
    100 * hh * W ^ 2 ≤ (A0 + bb * ((1 + r ^ 2) / (W ^ 2 + r ^ 2)) ^ ((3 : ℝ) / 4)) * (W ^ 2 + r ^ 2) := by
  have h := mx_g_mul (r := r) hW
  have hWp : W ^ ((3 : ℝ) / 2) * W ^ ((1 : ℝ) / 2) = W ^ 2 := by
    rw [← Real.rpow_add hW, show (3 : ℝ) / 2 + 1 / 2 = 2 by norm_num, Real.rpow_two]
  have hT : 0 < W ^ 2 + r ^ 2 := by positivity
  have h1 : 100 * hh * W ^ 2 ≤ bb * W ^ ((1 : ℝ) / 2) := by
    rw [← hWp]
    have := mul_le_mul_of_nonneg_right hbb (Real.rpow_nonneg hW.le ((1 : ℝ) / 2))
    linarith
  have h2 := mul_le_mul_of_nonneg_left h (le_of_lt hb)
  nlinarith [mul_nonneg hA hT.le]

lemma mx_pw_lower_min {hh X : ℝ} (hh0 : 0 < hh) (hX : 0 < X) :
    2 * min hh X ≤ 4 * (√(hh⁻¹ ^ 2 + X⁻¹ ^ 2))⁻¹ := by
  have hm0 : 0 < min hh X := lt_min hh0 hX
  have h1 : hh⁻¹ ≤ (min hh X)⁻¹ := inv_anti₀ hm0 (min_le_left _ _)
  have h2 : X⁻¹ ≤ (min hh X)⁻¹ := inv_anti₀ hm0 (min_le_right _ _)
  have hi1 : 0 < hh⁻¹ := inv_pos.2 hh0
  have hi2 : 0 < X⁻¹ := inv_pos.2 hX
  have hS : hh⁻¹ ^ 2 + X⁻¹ ^ 2 ≤ (2 * (min hh X)⁻¹) ^ 2 := by
    nlinarith [mul_le_mul h1 h1 hi1.le (inv_nonneg.2 hm0.le),
      mul_le_mul h2 h2 hi2.le (inv_nonneg.2 hm0.le)]
  have hsq : √(hh⁻¹ ^ 2 + X⁻¹ ^ 2) ≤ 2 * (min hh X)⁻¹ :=
    Real.sqrt_le_iff.2 ⟨by positivity, hS⟩
  have hpos : 0 < √(hh⁻¹ ^ 2 + X⁻¹ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hinv : (2 * (min hh X)⁻¹)⁻¹ ≤ (√(hh⁻¹ ^ 2 + X⁻¹ ^ 2))⁻¹ := inv_anti₀ hpos hsq
  have e : (2 * (min hh X)⁻¹)⁻¹ = min hh X / 2 := by field_simp
  have : 2 * min hh X = 4 * (min hh X / 2) := by ring
  rw [this]
  linarith

lemma mx_pw_le_X (hh A0 bb W : ℝ) (hh0 : 0 < hh) (hA : 0 ≤ A0) (hb : 0 < bb) (hW : 0 < W)
    (v : Pos) :
    mx_pw hh A0 bb W v ≤ 4 * (A0 + bb * ((1 + ‖v‖ ^ 2) / (W ^ 2 + ‖v‖ ^ 2)) ^ ((3 : ℝ) / 4)) := by
  rw [mx_pw_form hh A0 bb W hA hb hW hh0 v]
  have hX : 0 < A0 + bb * ((1 + ‖v‖ ^ 2) / (W ^ 2 + ‖v‖ ^ 2)) ^ ((3 : ℝ) / 4) := by positivity
  have hS : (A0 + bb * ((1 + ‖v‖ ^ 2) / (W ^ 2 + ‖v‖ ^ 2)) ^ ((3 : ℝ) / 4))⁻¹ ^ 2
      ≤ hh⁻¹ ^ 2 + (A0 + bb * ((1 + ‖v‖ ^ 2) / (W ^ 2 + ‖v‖ ^ 2)) ^ ((3 : ℝ) / 4))⁻¹ ^ 2 := by
    nlinarith [sq_nonneg hh⁻¹]
  have h1 := Real.sqrt_le_sqrt hS
  rw [Real.sqrt_sq (by positivity)] at h1
  have h2 : (√(hh⁻¹ ^ 2 + (A0 + bb * ((1 + ‖v‖ ^ 2) / (W ^ 2 + ‖v‖ ^ 2)) ^ ((3 : ℝ) / 4))⁻¹ ^ 2))⁻¹
      ≤ A0 + bb * ((1 + ‖v‖ ^ 2) / (W ^ 2 + ‖v‖ ^ 2)) ^ ((3 : ℝ) / 4) := by
    calc _ ≤ ((A0 + bb * ((1 + ‖v‖ ^ 2) / (W ^ 2 + ‖v‖ ^ 2)) ^ ((3 : ℝ) / 4))⁻¹)⁻¹ :=
          inv_anti₀ (by positivity) h1
      _ = _ := inv_inv _
  linarith

theorem mx_pw_upper : ∃ C : ℝ, ∀ (hh A0 bb W U : ℝ) (v : Pos), 0 < hh → 0 ≤ A0 → 0 < bb →
    0 < W → 0 < U → U / 2 ≤ ‖v‖ → ‖v‖ ≤ 2 * U →
    mx_pw hh A0 bb W v ≤ C * min hh (A0 + bb / min 1 (U ^ ((3 : ℝ) / 2))) := by
  refine ⟨40, fun hh A0 bb W U v hh0 hA hb hW hU hUr hUr2 => ?_⟩
  have hu : 0 < min 1 U := lt_min one_pos hU
  have hp0 : 0 < min 1 (U ^ ((3 : ℝ) / 2)) := lt_min one_pos (Real.rpow_pos_of_pos hU _)
  have hu1 : min 1 U ≤ 1 := min_le_left _ _
  have hur : min 1 U ≤ 2 * ‖v‖ := le_trans (min_le_right _ _) (by linarith)
  have hq : (1 + ‖v‖ ^ 2) / (W ^ 2 + ‖v‖ ^ 2) ≤ 5 / (min 1 U) ^ 2 := by
    have hT : 0 < W ^ 2 + ‖v‖ ^ 2 := by positivity
    rw [div_le_div_iff₀ hT (by positivity)]
    have h1 : (min 1 U) ^ 2 ≤ (2 * ‖v‖) ^ 2 := pow_le_pow_left₀ hu.le hur 2
    have h2 : (min 1 U) ^ 2 * ‖v‖ ^ 2 ≤ 1 * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ hu.le hu1) (sq_nonneg _)
    nlinarith [sq_nonneg W]
  have hpu : min 1 (U ^ ((3 : ℝ) / 2)) ≤ (min 1 U) ^ ((3 : ℝ) / 2) := by
    rcases le_total U 1 with h | h
    · rw [min_eq_right h]
      exact min_le_right _ _
    · rw [min_eq_left h, Real.one_rpow]
      exact min_le_left _ _
  have hg : ((1 + ‖v‖ ^ 2) / (W ^ 2 + ‖v‖ ^ 2)) ^ ((3 : ℝ) / 4) ≤ 5 / min 1 (U ^ ((3 : ℝ) / 2)) := by
    calc ((1 + ‖v‖ ^ 2) / (W ^ 2 + ‖v‖ ^ 2)) ^ ((3 : ℝ) / 4)
        ≤ (5 / (min 1 U) ^ 2) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow (by positivity) hq (by norm_num)
      _ = 5 ^ ((3 : ℝ) / 4) / ((min 1 U) ^ 2) ^ ((3 : ℝ) / 4) :=
          Real.div_rpow (by norm_num) (by positivity) _
      _ = 5 ^ ((3 : ℝ) / 4) / (min 1 U) ^ ((3 : ℝ) / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]
          norm_num
      _ ≤ 5 / (min 1 U) ^ ((3 : ℝ) / 2) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          calc (5 : ℝ) ^ ((3 : ℝ) / 4) ≤ 5 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 5 := Real.rpow_one 5
      _ ≤ 5 / min 1 (U ^ ((3 : ℝ) / 2)) :=
          div_le_div_of_nonneg_left (by norm_num) hp0 hpu
  have hX := mul_le_mul_of_nonneg_left hg hb.le
  have hpw := mx_pw_le_X hh A0 bb W hh0 hA hb hW v
  have hY : mx_pw hh A0 bb W v ≤ 20 * (A0 + bb / min 1 (U ^ ((3 : ℝ) / 2))) := by
    have e : bb * (5 / min 1 (U ^ ((3 : ℝ) / 2))) = 5 * (bb / min 1 (U ^ ((3 : ℝ) / 2))) := by ring
    nlinarith
  have hhh : mx_pw hh A0 bb W v ≤ 4 * hh := mx_pw_le_hh hh0 hA hb hW v
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 40)]
  have hY0 : 0 ≤ A0 + bb / min 1 (U ^ ((3 : ℝ) / 2)) := by positivity
  exact le_min (by linarith) (by linarith)

theorem mx_pw_ge_two : ∀ (hh A0 bb W : ℝ) (v : Pos), 0 < hh → 0 ≤ A0 → 0 < bb → 0 < W →
    W ≤ 1 → 100 * hh * W ^ ((3 : ℝ) / 2) ≤ bb → ‖v‖ ≤ 4 * W → 2 * hh ≤ mx_pw hh A0 bb W v := by
  intro hh A0 bb W v hh0 hA hb hW hW1 hbb hv
  have hX := mx_X_T (hh := hh) hA hb hW hbb ‖v‖
  have hT17 : W ^ 2 + ‖v‖ ^ 2 ≤ 17 * W ^ 2 := by nlinarith [norm_nonneg v]
  have hXnn : 0 ≤ A0 + bb * ((1 + ‖v‖ ^ 2) / (W ^ 2 + ‖v‖ ^ 2)) ^ ((3 : ℝ) / 4) := by positivity
  have h3 := mul_le_mul_of_nonneg_left hT17 hXnn
  have hW2 : 0 < W ^ 2 := by positivity
  have key : 100 * hh * W ^ 2 ≤ 17 * (A0 + bb * ((1 + ‖v‖ ^ 2) / (W ^ 2 + ‖v‖ ^ 2)) ^ ((3 : ℝ) / 4)) * W ^ 2 := by
    nlinarith
  have hXge : hh ≤ A0 + bb * ((1 + ‖v‖ ^ 2) / (W ^ 2 + ‖v‖ ^ 2)) ^ ((3 : ℝ) / 4) := by
    have := le_of_mul_le_mul_right (by linarith [key] : 100 * hh * W ^ 2 ≤ (17 * (A0 + bb * ((1 + ‖v‖ ^ 2) / (W ^ 2 + ‖v‖ ^ 2)) ^ ((3 : ℝ) / 4))) * W ^ 2) hW2
    linarith
  rw [mx_pw_form hh A0 bb W hA hb hW hh0 v]
  have hlow := mx_pw_lower_min (X := A0 + bb * ((1 + ‖v‖ ^ 2) / (W ^ 2 + ‖v‖ ^ 2)) ^ ((3 : ℝ) / 4)) hh0 (by linarith)
  rw [min_eq_left hXge] at hlow
  linarith

theorem mx_pw_mul_ge : ∃ c : ℝ, 0 < c ∧ ∀ (hh A0 bb W : ℝ) (v : Pos), 0 < hh → 0 ≤ A0 → 0 < bb →
    0 < W → W ≤ 1 → 100 * hh * W ^ ((3 : ℝ) / 2) ≤ bb →
    c * hh * W ^ 2 ≤ mx_pw hh A0 bb W v * (W ^ 2 + ‖v‖ ^ 2) := by
  refine ⟨2, two_pos, fun hh A0 bb W v hh0 hA hb hW hW1 hbb => ?_⟩
  have hT : 0 < W ^ 2 + ‖v‖ ^ 2 := by positivity
  have hX := mx_X_T (hh := hh) hA hb hW hbb ‖v‖
  rw [mx_pw_form hh A0 bb W hA hb hW hh0 v]
  have hXpos : 0 < A0 + bb * ((1 + ‖v‖ ^ 2) / (W ^ 2 + ‖v‖ ^ 2)) ^ ((3 : ℝ) / 4) := by positivity
  have hlow := mx_pw_lower_min (X := A0 + bb * ((1 + ‖v‖ ^ 2) / (W ^ 2 + ‖v‖ ^ 2)) ^ ((3 : ℝ) / 4)) hh0 hXpos
  have hpwT := mul_le_mul_of_nonneg_right hlow hT.le
  have hW2 : 0 ≤ W ^ 2 := by positivity
  rcases le_total hh (A0 + bb * ((1 + ‖v‖ ^ 2) / (W ^ 2 + ‖v‖ ^ 2)) ^ ((3 : ℝ) / 4)) with h | h
  · rw [min_eq_left h] at hpwT
    nlinarith [mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖v‖] : W ^ 2 ≤ W ^ 2 + ‖v‖ ^ 2) hh0.le]
  · rw [min_eq_right h] at hpwT
    nlinarith


lemma mx_h_one {s : ℝ} (h : s ≤ 1) : mx_h s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma mx_h_zero {s : ℝ} (h : 4 ≤ s) : mx_h s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma mx_h_nonneg (s : ℝ) : 0 ≤ mx_h s := Real.smoothTransition.nonneg _

lemma mx_h_le_one (s : ℝ) : mx_h s ≤ 1 := Real.smoothTransition.le_one _

lemma mx_h_contDiff : ContDiff ℝ (⊤ : ℕ∞) mx_h := by
  unfold mx_h
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const 3)

lemma mx_deriv_zero_of {s : ℝ} (hs : s < 1 ∨ 4 < s) : deriv mx_h s = 0 := by
  rcases hs with h | h
  · have hev : mx_h =ᶠ[𝓝 s] fun _ => (1 : ℝ) :=
      (eventually_lt_nhds h).mono (fun t ht => mx_h_one ht.le)
    rw [hev.deriv_eq]
    simp
  · have hev : mx_h =ᶠ[𝓝 s] fun _ => (0 : ℝ) :=
      (eventually_gt_nhds h).mono (fun t ht => mx_h_zero ht.le)
    rw [hev.deriv_eq]
    simp

lemma mx_deriv_compact : HasCompactSupport (deriv mx_h) := by
  apply HasCompactSupport.intro (isCompact_Icc (a := (1 : ℝ)) (b := 4))
  intro x hx
  refine mx_deriv_zero_of ?_
  by_contra hc
  push_neg at hc
  exact hx ⟨hc.1, hc.2⟩

lemma mx_iter_bdd {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hc : HasCompactSupport g) (i : ℕ) :
    ∃ K : ℝ, ∀ y, ‖iteratedFDeriv ℝ i g y‖ ≤ K :=
  (hg.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
    (hc.iteratedFDeriv i)

lemma mx_iter_succ_bdd {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hc : HasCompactSupport (deriv g))
    (j : ℕ) : ∃ K : ℝ, ∀ y, ‖iteratedFDeriv ℝ (j + 1) g y‖ ≤ K := by
  obtain ⟨K, hK⟩ := mx_iter_bdd (contDiff_infty_iff_deriv.1 hg).2 hc j
  refine ⟨K, fun y => ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ',
    ← norm_iteratedFDeriv_eq_norm_iteratedDeriv (𝕜 := ℝ)]
  exact hK y

lemma mx_bdd_all {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hc : HasCompactSupport (deriv g))
    (B : ℝ) (h0 : ∀ y, ‖g y‖ ≤ B) :
    ∃ K : ℝ, ∀ i : ℕ, i ≤ 3 → ∀ y, ‖iteratedFDeriv ℝ i g y‖ ≤ K := by
  obtain ⟨K1, h1⟩ := mx_iter_succ_bdd hg hc 0
  obtain ⟨K2, h2⟩ := mx_iter_succ_bdd hg hc 1
  obtain ⟨K3, h3⟩ := mx_iter_succ_bdd hg hc 2
  refine ⟨|B| + |K1| + |K2| + |K3|, fun i hi y => ?_⟩
  interval_cases i
  · rw [norm_iteratedFDeriv_zero]
    linarith [h0 y, le_abs_self B, abs_nonneg K1, abs_nonneg K2, abs_nonneg K3]
  · exact le_trans (h1 y) (by linarith [le_abs_self K1, abs_nonneg B, abs_nonneg K2, abs_nonneg K3])
  · exact le_trans (h2 y) (by linarith [le_abs_self K2, abs_nonneg B, abs_nonneg K1, abs_nonneg K3])
  · exact le_trans (h3 y) (by linarith [le_abs_self K3, abs_nonneg B, abs_nonneg K1, abs_nonneg K2])

theorem mx_h_bound : ∃ K : ℝ, ∀ i : ℕ, i ≤ 3 → ∀ y : ℝ, ‖iteratedFDeriv ℝ i mx_h y‖ ≤ K :=
  mx_bdd_all mx_h_contDiff mx_deriv_compact 1 (fun y => by
    rw [Real.norm_of_nonneg (mx_h_nonneg y)]
    exact mx_h_le_one y)

theorem mx_dh_bound : ∃ K : ℝ, ∀ i : ℕ, i ≤ 3 → ∀ y : ℝ, ‖iteratedFDeriv ℝ i (deriv mx_h) y‖ ≤ K := by
  have hdh : ContDiff ℝ (⊤ : ℕ∞) (deriv mx_h) := (contDiff_infty_iff_deriv.1 mx_h_contDiff).2
  obtain ⟨B, hB⟩ := mx_iter_bdd hdh mx_deriv_compact 0
  have h0 : ∀ y, ‖deriv mx_h y‖ ≤ B := fun y => by
    have := hB y
    rwa [norm_iteratedFDeriv_zero] at this
  exact mx_bdd_all hdh mx_deriv_compact.deriv B h0

theorem mx_comp_bound {g : ℝ → ℝ} {F : Pos → ℝ} {Kg A a : ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (ha : 0 < a)
    (hK : ∀ i : ℕ, i ≤ 3 → ∀ y : ℝ, ‖iteratedFDeriv ℝ i g y‖ ≤ Kg)
    (v : Pos) (hD : ∀ i : ℕ, 1 ≤ i → i ≤ 3 → ‖iteratedFDeriv ℝ i F v‖ * √(a ^ 2 + ‖v‖ ^ 2) ^ i ≤ A) :
    ∀ m : ℕ, m ≤ 3 → ‖iteratedFDeriv ℝ m (fun y => g (F y)) v‖ * √(a ^ 2 + ‖v‖ ^ 2) ^ m
      ≤ (m.factorial : ℝ) * Kg * (max 1 A) ^ m := by
  intro m hm
  have hs : 0 < √(a ^ 2 + ‖v‖ ^ 2) := mx_scale_pos ha v
  set s := √(a ^ 2 + ‖v‖ ^ 2) with hsdef
  have hD1 : 1 ≤ max 1 A := le_max_left _ _
  have hH : ContDiff ℝ (⊤ : ℕ∞) (fun y => g (F y)) := hg.comp hF
  have hf2s : ContDiff ℝ (⊤ : ℕ∞) (fun z : Pos => F (v + s • z)) :=
    hF.comp (contDiff_const.add (contDiff_id.const_smul s))
  have hf20 : (fun z : Pos => F (v + s • z)) 0 = F v := by simp
  have hDf : ∀ i, 1 ≤ i → i ≤ m → ‖iteratedFDeriv ℝ i (fun z : Pos => F (v + s • z)) 0‖ ≤ (max 1 A) ^ i := by
    intro i hi1 him
    rw [mx_scale_deriv hF v s i, norm_smul, Real.norm_of_nonneg (pow_nonneg hs.le i)]
    have hi := hD i hi1 (le_trans him hm)
    have hDi : A ≤ (max 1 A) ^ i := le_trans (le_max_right _ _) (le_self_pow₀ hD1 (by omega))
    calc s ^ i * ‖iteratedFDeriv ℝ i F v‖ = ‖iteratedFDeriv ℝ i F v‖ * s ^ i := mul_comm _ _
      _ ≤ A := hi
      _ ≤ _ := hDi
  have hC : ∀ i, i ≤ m → ‖iteratedFDeriv ℝ i g ((fun z : Pos => F (v + s • z)) 0)‖ ≤ Kg := by
    intro i hi
    rw [hf20]
    exact hK i (le_trans hi hm) (F v)
  have hbd := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) hg hf2s (by exact_mod_cast le_top) 0 hC hDf
  have hsc := mx_scale_deriv hH v s m
  have e : (g ∘ fun z : Pos => F (v + s • z)) = fun z : Pos => g (F (v + s • z)) := rfl
  rw [e] at hbd
  rw [hsc, norm_smul, Real.norm_of_nonneg (pow_nonneg hs.le m)] at hbd
  calc ‖iteratedFDeriv ℝ m (fun y => g (F y)) v‖ * s ^ m
      = s ^ m * ‖iteratedFDeriv ℝ m (fun y => g (F y)) v‖ := mul_comm _ _
    _ ≤ _ := hbd

theorem mx_q_sym : ∃ K : ℝ, ∀ (hh A0 bb W : ℝ), 0 < W → W ≤ 1 → 0 ≤ A0 → 0 < bb →
    0 < hh → mx_Sym K W (mx_q hh A0 bb W) := by
  obtain ⟨Cp, hCp⟩ := mx_pw_sym
  obtain ⟨K, hK⟩ := mx_Sym_rpow (-2) Cp
  exact ⟨K, fun hh A0 bb W hW hW1 hA hb hh0 => hK W _ hW (hCp hW hW1 hA hb hh0)⟩

lemma mx_pw_pos (hh A0 bb W : ℝ) (hh0 : 0 < hh) (hA : 0 ≤ A0) (hb : 0 < bb) (hW : 0 < W) (v : Pos) :
    0 < mx_pw hh A0 bb W v := by
  rw [mx_pw_form hh A0 bb W hA hb hW hh0 v]
  have : 0 < A0 + bb * ((1 + ‖v‖ ^ 2) / (W ^ 2 + ‖v‖ ^ 2)) ^ ((3 : ℝ) / 4) := by positivity
  positivity

lemma mx_q_eq {p : ℝ} (hp : 0 < p) : p ^ (-2 : ℝ) = (p ^ 2)⁻¹ := by
  rw [Real.rpow_neg hp.le, Real.rpow_two]

lemma mx_q_sq_le {hh A0 bb W : ℝ} (hh0 : 0 < hh) (hA : 0 ≤ A0) (hb : 0 < bb) (hW : 0 < W) (x v : Pos)
    (hc : ‖x‖ ≤ 2 * mx_pw hh A0 bb W v) : ‖x‖ ^ 2 * mx_q hh A0 bb W v ≤ 4 := by
  have hp := mx_pw_pos hh A0 bb W hh0 hA hb hW v
  unfold mx_q
  rw [mx_q_eq hp, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  nlinarith [pow_le_pow_left₀ (norm_nonneg x) hc 2]

lemma mx_q_sq_gt {hh A0 bb W : ℝ} (hh0 : 0 < hh) (hA : 0 ≤ A0) (hb : 0 < bb) (hW : 0 < W) (x v : Pos)
    (hc : 2 * mx_pw hh A0 bb W v < ‖x‖) : 4 < ‖x‖ ^ 2 * mx_q hh A0 bb W v := by
  have hp := mx_pw_pos hh A0 bb W hh0 hA hb hW v
  unfold mx_q
  rw [mx_q_eq hp, ← div_eq_mul_inv, lt_div_iff₀ (by positivity)]
  nlinarith [pow_lt_pow_left₀ hc (by positivity) (by norm_num : (2:ℕ) ≠ 0)]

lemma mx_q_sq_lt {hh A0 bb W : ℝ} (hh0 : 0 < hh) (hA : 0 ≤ A0) (hb : 0 < bb) (hW : 0 < W) (x v : Pos)
    (hc : ‖x‖ < mx_pw hh A0 bb W v) : ‖x‖ ^ 2 * mx_q hh A0 bb W v < 1 := by
  have hp := mx_pw_pos hh A0 bb W hh0 hA hb hW v
  unfold mx_q
  rw [mx_q_eq hp, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
  nlinarith [pow_lt_pow_left₀ hc (norm_nonneg x) (by norm_num : (2:ℕ) ≠ 0)]

theorem mx_om_eq_zero_near {K hh A0 bb W : ℝ} {x v : Pos} (hqS : mx_Sym K W (mx_q hh A0 bb W))
    (hgt : 4 < ‖x‖ ^ 2 * mx_q hh A0 bb W v) :
    (fun v' => mx_om hh A0 bb W x v') =ᶠ[𝓝 v] fun _ => (0 : ℝ) := by
  have hcont : ContinuousAt (fun v' => ‖x‖ ^ 2 * mx_q hh A0 bb W v') v :=
    continuousAt_const.mul (hqS.2.1.continuous.continuousAt)
  have hev : ∀ᶠ v' in 𝓝 v, (4 : ℝ) < ‖x‖ ^ 2 * mx_q hh A0 bb W v' :=
    continuousAt_const.eventually_lt hcont hgt
  exact hev.mono fun v' hv' => mx_h_zero hv'.le

theorem mx_om_zero_of_lt : ∀ (hh A0 bb W : ℝ) (x v : Pos), 0 < W → W ≤ 1 → 0 ≤ A0 → 0 < bb →
    0 < hh → ‖x‖ < mx_pw hh A0 bb W v → ∀ m : ℕ, 1 ≤ m → m ≤ 3 →
    iteratedFDeriv ℝ m (fun v' => mx_om hh A0 bb W x v') v = 0 := by
  intro hh A0 bb W x v hW hW1 hA hb hh0 hlt m hm1 hm3
  obtain ⟨K, hKq⟩ := mx_q_sym
  have hqS := hKq hh A0 bb W hW hW1 hA hb hh0
  have hcont : ContinuousAt (fun v' => ‖x‖ ^ 2 * mx_q hh A0 bb W v') v :=
    continuousAt_const.mul (hqS.2.1.continuous.continuousAt)
  have hev : ∀ᶠ v' in 𝓝 v, ‖x‖ ^ 2 * mx_q hh A0 bb W v' < 1 :=
    hcont.eventually_lt continuousAt_const (mx_q_sq_lt hh0 hA hb hW x v hlt)
  have hEq : (fun v' => mx_om hh A0 bb W x v') =ᶠ[𝓝 v] fun _ => (1 : ℝ) :=
    hev.mono fun v' hv' => mx_h_one hv'.le
  rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hEq m).eq_of_nhds,
    iteratedFDeriv_const_of_ne (by omega)]
  simp

theorem mx_om_bound : ∃ C : ℝ, ∀ (hh A0 bb W : ℝ) (x v : Pos), 0 < W → W ≤ 1 → 0 ≤ A0 → 0 < bb →
    0 < hh → ∀ m : ℕ, m ≤ 3 →
    ‖iteratedFDeriv ℝ m (fun v' => mx_om hh A0 bb W x v') v‖ ≤
      C * √(mx_c W v) ^ m * (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then 1 else 0) := by
  obtain ⟨Kh, hKh⟩ := mx_h_bound
  obtain ⟨K, hKq⟩ := mx_q_sym
  have hKh0 : 0 ≤ Kh := le_trans (norm_nonneg _) (hKh 0 (by norm_num) 0)
  refine ⟨6 * Kh * (max 1 (4 * |K|)) ^ 3, fun hh A0 bb W x v hW hW1 hA hb hh0 m hm => ?_⟩
  have hqS := hKq hh A0 bb W hW hW1 hA hb hh0
  have hK0 : 0 ≤ K := hqS.1
  have hD1 : 1 ≤ max 1 (4 * |K|) := le_max_left _ _
  have hsq : √(mx_c W v) = (√(W ^ 2 + ‖v‖ ^ 2))⁻¹ := by
    unfold mx_c
    rw [Real.sqrt_inv]
  have hs : 0 < √(W ^ 2 + ‖v‖ ^ 2) := mx_scale_pos hW v
  by_cases hc : ‖x‖ ≤ 2 * mx_pw hh A0 bb W v
  · rw [if_pos hc, mul_one, hsq, inv_pow]
    have hD : ∀ i : ℕ, 1 ≤ i → i ≤ 3 →
        ‖iteratedFDeriv ℝ i (fun v' => ‖x‖ ^ 2 * mx_q hh A0 bb W v') v‖ * √(W ^ 2 + ‖v‖ ^ 2) ^ i ≤ 4 * |K| := by
      intro i hi1 hi3
      have hqi := hqS.2.2.2 v i hi3
      rw [show (fun v' => ‖x‖ ^ 2 * mx_q hh A0 bb W v') = (‖x‖ ^ 2) • mx_q hh A0 bb W from rfl,
        iteratedFDeriv_const_smul_apply (mx_contDiffAt_nat hqS.2.1 i v), norm_smul,
        Real.norm_of_nonneg (sq_nonneg _)]
      have hsi : 0 < √(W ^ 2 + ‖v‖ ^ 2) ^ i := pow_pos hs i
      have h4 := mx_q_sq_le hh0 hA hb hW x v hc
      calc ‖x‖ ^ 2 * ‖iteratedFDeriv ℝ i (mx_q hh A0 bb W) v‖ * √(W ^ 2 + ‖v‖ ^ 2) ^ i
          ≤ ‖x‖ ^ 2 * (K * mx_q hh A0 bb W v * (√(W ^ 2 + ‖v‖ ^ 2) ^ i)⁻¹) * √(W ^ 2 + ‖v‖ ^ 2) ^ i :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqi (sq_nonneg _)) hsi.le
        _ = K * (‖x‖ ^ 2 * mx_q hh A0 bb W v) := by field_simp
        _ ≤ K * 4 := mul_le_mul_of_nonneg_left h4 hK0
        _ ≤ 4 * |K| := by linarith [le_abs_self K]
    have hch := mx_comp_bound (g := mx_h) (F := fun v' => ‖x‖ ^ 2 * mx_q hh A0 bb W v') (Kg := Kh)
      (A := 4 * |K|) (a := W) mx_h_contDiff (contDiff_const.mul hqS.2.1) hW hKh v hD m hm
    have hfac : (m.factorial : ℝ) ≤ 6 := by
      interval_cases m <;> norm_num [Nat.factorial]
    have hDm : (max 1 (4 * |K|)) ^ m ≤ (max 1 (4 * |K|)) ^ 3 := pow_le_pow_right₀ hD1 hm
    have hmain : ‖iteratedFDeriv ℝ m (fun v' => mx_om hh A0 bb W x v') v‖ * √(W ^ 2 + ‖v‖ ^ 2) ^ m
        ≤ 6 * Kh * (max 1 (4 * |K|)) ^ 3 := by
      calc _ ≤ (m.factorial : ℝ) * Kh * (max 1 (4 * |K|)) ^ m := hch
        _ ≤ 6 * Kh * (max 1 (4 * |K|)) ^ 3 := by
          have hK' : 0 ≤ Kh * (max 1 (4 * |K|)) ^ m := mul_nonneg hKh0 (by positivity)
          nlinarith [mul_le_mul_of_nonneg_right hfac hK', mul_le_mul_of_nonneg_left hDm hKh0]
    have hpow : 0 < √(W ^ 2 + ‖v‖ ^ 2) ^ m := pow_pos hs m
    have := (le_div_iff₀ hpow).2 hmain
    calc _ ≤ 6 * Kh * (max 1 (4 * |K|)) ^ 3 / √(W ^ 2 + ‖v‖ ^ 2) ^ m := this
      _ = _ := div_eq_mul_inv _ _
  · rw [if_neg hc, mul_zero]
    have hgt : 4 < ‖x‖ ^ 2 * mx_q hh A0 bb W v := mx_q_sq_gt hh0 hA hb hW x v (not_le.1 hc)
    rcases Nat.eq_zero_or_pos m with rfl | hm1
    · rw [norm_iteratedFDeriv_zero]
      have h0 : mx_om hh A0 bb W x v = 0 := mx_h_zero hgt.le
      rw [h0, norm_zero]
    · have hEq := mx_om_eq_zero_near (K := K) hqS hgt
      rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hEq m).eq_of_nhds,
        iteratedFDeriv_const_of_ne (by omega)]
      simp

end ChaosF.Proofs
