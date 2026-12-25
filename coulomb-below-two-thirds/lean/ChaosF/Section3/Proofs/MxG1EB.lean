module

public import ChaosF.Section3.Proofs.MxG1EA
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

lemma mx_sub_apply (A B : Pos →L[ℝ] Pos) (k : Pos) : (A - B) k = A k - B k := rfl

lemma mx_smul_id_apply (c : ℝ) (k : Pos) : (c • ContinuousLinearMap.id ℝ Pos) k = c • k := rfl

lemma mx_R_bound (M : ℕ) : ∃ CR : ℝ, 0 ≤ CR ∧ ∀ (vs W : ℝ) (v : Pos), 0 < W → 0 ≤ vs →
    ‖fderiv ℝ (mx_E vs W M) v - (mx_Gam vs W M v * mx_c W v) • ContinuousLinearMap.id ℝ Pos‖ ≤
      CR * mx_Gam vs W M v * ‖v‖ ^ 2 * mx_c W v ^ 2 := by
  obtain ⟨CR, hCR⟩ := mx_E_fderiv_bound M
  refine ⟨|CR|, abs_nonneg CR, fun vs W v hW hvs => le_trans (hCR vs W v hW hvs) ?_⟩
  have h0 : 0 ≤ mx_Gam vs W M v * ‖v‖ ^ 2 * mx_c W v ^ 2 :=
    mul_nonneg (mul_nonneg (mx_Gam_pos hW hvs M v).le (by positivity)) (by positivity)
  have := mul_le_mul_of_nonneg_right (le_abs_self CR) h0
  linarith

lemma mx_DEK_bound (M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (vs W : ℝ) (v K : Pos), 0 < W → 0 ≤ vs →
    ‖fderiv ℝ (mx_E vs W M) v K‖ ≤ C * mx_Gam vs W M v * mx_c W v * ‖K‖ := by
  obtain ⟨CR, hCR0, hCR⟩ := mx_R_bound M
  refine ⟨1 + CR, by linarith, fun vs W v K hW hvs => ?_⟩
  have hΓ : 0 < mx_Gam vs W M v := mx_Gam_pos hW hvs M v
  have hc : 0 < mx_c W v := by unfold mx_c; positivity
  have hc1 := mx_c_mul_sq_le hW v
  have hsplit : fderiv ℝ (mx_E vs W M) v K =
      (mx_Gam vs W M v * mx_c W v) • K +
        ((fderiv ℝ (mx_E vs W M) v - (mx_Gam vs W M v * mx_c W v) • ContinuousLinearMap.id ℝ Pos) K) := by
    rw [mx_sub_apply, mx_smul_id_apply]
    abel
  have hR := hCR vs W v hW hvs
  have hR' : ‖fderiv ℝ (mx_E vs W M) v - (mx_Gam vs W M v * mx_c W v) • ContinuousLinearMap.id ℝ Pos‖
      ≤ CR * mx_Gam vs W M v * mx_c W v := by
    refine hR.trans ?_
    have h2 : mx_Gam vs W M v * mx_c W v * (mx_c W v * ‖v‖ ^ 2) ≤ mx_Gam vs W M v * mx_c W v := by
      nlinarith [mul_pos hΓ hc]
    have h1 : CR * mx_Gam vs W M v * ‖v‖ ^ 2 * mx_c W v ^ 2 =
        CR * (mx_Gam vs W M v * mx_c W v * (mx_c W v * ‖v‖ ^ 2)) := by ring
    rw [h1]
    have := mul_le_mul_of_nonneg_left h2 hCR0
    linarith
  have hn1 : ‖(mx_Gam vs W M v * mx_c W v) • K‖ = mx_Gam vs W M v * mx_c W v * ‖K‖ := by
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hΓ.le hc.le)]
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have hn2 := (ContinuousLinearMap.le_opNorm (fderiv ℝ (mx_E vs W M) v -
    (mx_Gam vs W M v * mx_c W v) • ContinuousLinearMap.id ℝ Pos) K).trans
    (mul_le_mul_of_nonneg_right hR' (norm_nonneg K))
  rw [hn1]
  nlinarith [hn2]

lemma mx_partA (M : ℕ) : ∃ AC : ℝ, ∀ (vs W hh A0 bb ε κ₀ φ : ℝ) (x x' v : Pos),
    0 < W → W ≤ 1 → 0 ≤ vs → 0 ≤ A0 → 0 < bb → 0 < hh → 0 < ε → 0 ≤ κ₀ → 0 ≤ φ →
    φ * ‖x - x'‖ ^ 2 ≤ κ₀ →
    -(AC * (1 + Real.log (1 + 8 * hh / ε)) * κ₀ * mx_Gam vs W M v) * mx_Tq hh A0 bb W ε x x' v ≤
      mx_om hh A0 bb W x v * inner ℝ (mx_G ε x) (fderiv ℝ (mx_E vs W M) v (φ • (x - x'))) -
        mx_om hh A0 bb W x' v * inner ℝ (mx_G ε x') (fderiv ℝ (mx_E vs W M) v (φ • (x - x'))) := by
  obtain ⟨CR, hCR0, hCR⟩ := mx_R_bound M
  obtain ⟨CG, hCG0, hCG⟩ := mx_G_diff_le
  obtain ⟨Com, hCom0, hCom⟩ := mx_om_diff_le
  obtain ⟨CD, hCD0, hCD⟩ := mx_DEK_bound M
  refine ⟨CG * CR + Com * CD, fun vs W hh A0 bb ε κ₀ φ x x' v hW hW1 hvs hA hb hh0 hε hκ hφ hκ2 => ?_⟩
  unfold mx_Tq
  have hΓ : 0 < mx_Gam vs W M v := mx_Gam_pos hW hvs M v
  have hc : 0 < mx_c W v := by unfold mx_c; positivity
  have hp : 0 < mx_pw hh A0 bb W v := mx_pw_pos hh A0 bb W hh0 hA hb hW v
  have hp4 : mx_pw hh A0 bb W v ≤ 4 * hh := mx_pw_le_hh hh0 hA hb hW v
  have hc1 := mx_c_mul_sq_le hW v
  have hLg0 : 0 ≤ 1 + Real.log (1 + 8 * hh / ε) := by
    linarith [mx_log_nonneg hε (ρ := 8 * hh) (by positivity)]
  have hKn : ‖φ • (x - x')‖ = φ * ‖x - x'‖ := by rw [norm_smul, Real.norm_of_nonneg hφ]
  have hKd : φ * ‖x - x'‖ * ‖x - x'‖ ≤ κ₀ := by nlinarith [hκ2]
  have hI0 : 0 ≤ ∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0) :=
    intervalIntegral.integral_nonneg zero_le_one (fun s _ => by split_ifs <;> norm_num)
  have hG0 : 0 ≤ mx_Gam vs W M v * mx_c W v := mul_nonneg hΓ.le hc.le
  -- the v-derivative of E splits into the leading part and a remainder
  have hsplit : fderiv ℝ (mx_E vs W M) v (φ • (x - x')) =
      (mx_Gam vs W M v * mx_c W v) • (φ • (x - x')) +
        ((fderiv ℝ (mx_E vs W M) v - (mx_Gam vs W M v * mx_c W v) • ContinuousLinearMap.id ℝ Pos)
          (φ • (x - x'))) := by
    rw [mx_sub_apply, mx_smul_id_apply]
    abel
  have hdec : inner ℝ (mx_G ε x - mx_G ε x') (fderiv ℝ (mx_E vs W M) v (φ • (x - x'))) =
      (mx_Gam vs W M v * mx_c W v) * (φ * inner ℝ (mx_G ε x - mx_G ε x') (x - x')) +
        inner ℝ (mx_G ε x - mx_G ε x')
          ((fderiv ℝ (mx_E vs W M) v - (mx_Gam vs W M v * mx_c W v) • ContinuousLinearMap.id ℝ Pos)
            (φ • (x - x'))) := by
    rw [hsplit, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hAid1 : mx_om hh A0 bb W x v * inner ℝ (mx_G ε x) (fderiv ℝ (mx_E vs W M) v (φ • (x - x'))) -
      mx_om hh A0 bb W x' v * inner ℝ (mx_G ε x') (fderiv ℝ (mx_E vs W M) v (φ • (x - x'))) =
      mx_om hh A0 bb W x' v * inner ℝ (mx_G ε x - mx_G ε x') (fderiv ℝ (mx_E vs W M) v (φ • (x - x'))) +
        (mx_om hh A0 bb W x v - mx_om hh A0 bb W x' v) *
          inner ℝ (mx_G ε x) (fderiv ℝ (mx_E vs W M) v (φ • (x - x'))) := by
    rw [inner_sub_left]
    ring
  have hAid : mx_om hh A0 bb W x v * inner ℝ (mx_G ε x) (fderiv ℝ (mx_E vs W M) v (φ • (x - x'))) -
      mx_om hh A0 bb W x' v * inner ℝ (mx_G ε x') (fderiv ℝ (mx_E vs W M) v (φ • (x - x'))) =
      mx_om hh A0 bb W x' v * ((mx_Gam vs W M v * mx_c W v) * (φ * inner ℝ (mx_G ε x - mx_G ε x') (x - x'))) +
        mx_om hh A0 bb W x' v * inner ℝ (mx_G ε x - mx_G ε x')
          ((fderiv ℝ (mx_E vs W M) v - (mx_Gam vs W M v * mx_c W v) • ContinuousLinearMap.id ℝ Pos)
            (φ • (x - x'))) +
        (mx_om hh A0 bb W x v - mx_om hh A0 bb W x' v) *
          inner ℝ (mx_G ε x) (fderiv ℝ (mx_E vs W M) v (φ • (x - x'))) := by
    rw [hAid1, hdec]
    ring
  have hMono : 0 ≤ mx_om hh A0 bb W x' v * ((mx_Gam vs W M v * mx_c W v) *
      (φ * inner ℝ (mx_G ε x - mx_G ε x') (x - x'))) :=
    mul_nonneg (mx_h_nonneg _) (mul_nonneg hG0 (mul_nonneg hφ (mx_G_mono hε x x')))
  -- bounds on the remainder and on the difference of the cutoffs
  have hRK : ‖(fderiv ℝ (mx_E vs W M) v - (mx_Gam vs W M v * mx_c W v) • ContinuousLinearMap.id ℝ Pos)
      (φ • (x - x'))‖ ≤ CR * mx_Gam vs W M v * ‖v‖ ^ 2 * mx_c W v ^ 2 * (φ * ‖x - x'‖) := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [hKn]
    exact mul_le_mul (hCR vs W v hW hvs) le_rfl (mul_nonneg hφ (norm_nonneg _))
      (mul_nonneg (mul_nonneg (mul_nonneg hCR0 hΓ.le) (by positivity)) (by positivity))
  have hDEK : ‖fderiv ℝ (mx_E vs W M) v (φ • (x - x'))‖ ≤
      (CD * mx_Gam vs W M v * mx_c W v * (φ * ‖x - x'‖)) := by
    have := hCD vs W v (φ • (x - x')) hW hvs
    rw [hKn] at this
    exact this
  have hom_nn : ∀ y : Pos, 0 ≤ mx_om hh A0 bb W y v := fun y => mx_h_nonneg _
  have hom_le : ∀ y : Pos, mx_om hh A0 bb W y v ≤ 1 := fun y => mx_h_le_one _
  have hP1 : 0 ≤ ‖v‖ ^ 2 * mx_c W v ^ 2 / (ε + ‖x‖) :=
    div_nonneg (mul_nonneg (by positivity) (by positivity)) (by positivity)
  have hind2 : (0:ℝ) ≤ (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0) := by split_ifs <;> norm_num
  have hind1 : (0:ℝ) ≤ (if ‖x‖ ≤ mx_pw hh A0 bb W v then (1:ℝ) else 0) := by split_ifs <;> norm_num
  have hcp : 0 ≤ mx_c W v / mx_pw hh A0 bb W v := div_nonneg hc.le hp.le
  have hQnn : 0 ≤ ‖v‖ ^ 2 * mx_c W v ^ 2 / (ε + ‖x‖) * (if ‖x‖ ≤ mx_pw hh A0 bb W v then (1:ℝ) else 0) +
      mx_c W v / mx_pw hh A0 bb W v * (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0) +
      mx_c W v / mx_pw hh A0 bb W v *
        ∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0) :=
    add_nonneg (add_nonneg (mul_nonneg hP1 hind1) (mul_nonneg hcp hind2)) (mul_nonneg hcp hI0)
  have hIQ : mx_c W v / mx_pw hh A0 bb W v *
      ∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0) ≤
      ‖v‖ ^ 2 * mx_c W v ^ 2 / (ε + ‖x‖) * (if ‖x‖ ≤ mx_pw hh A0 bb W v then (1:ℝ) else 0) +
      mx_c W v / mx_pw hh A0 bb W v * (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0) +
      mx_c W v / mx_pw hh A0 bb W v *
        ∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0) := by
    have := mul_nonneg hP1 hind1
    have := mul_nonneg hcp hind2
    linarith
  -- the Lipschitz bound for the cutoff-weighted part, both points in the ball
  have hS2 : ∀ y : Pos, ‖y‖ ≤ 8 * hh →
      |(mx_om hh A0 bb W x v - mx_om hh A0 bb W x' v) *
        inner ℝ (mx_G ε y) (fderiv ℝ (mx_E vs W M) v (φ • (x - x')))| ≤
      Com * CD * (1 + Real.log (1 + 8 * hh / ε)) * mx_Gam vs W M v * κ₀ *
        (mx_c W v / mx_pw hh A0 bb W v *
          ∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)) := by
    intro y hy
    have h1 := hCom hh A0 bb W x x' v hW hW1 hA hb hh0
    have h2 : |inner ℝ (mx_G ε y) (fderiv ℝ (mx_E vs W M) v (φ • (x - x')))| ≤
        (1 + Real.log (1 + 8 * hh / ε)) * (CD * mx_Gam vs W M v * mx_c W v * (φ * ‖x - x'‖)) :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (mx_G_le_Lg hh0 hε y hy) hDEK (norm_nonneg _) hLg0)
    have hnn1 : 0 ≤ Com * ‖x - x'‖ / mx_pw hh A0 bb W v *
        ∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0) :=
      mul_nonneg (div_nonneg (mul_nonneg hCom0 (norm_nonneg _)) hp.le) hI0
    rw [abs_mul]
    calc |mx_om hh A0 bb W x v - mx_om hh A0 bb W x' v| *
          |inner ℝ (mx_G ε y) (fderiv ℝ (mx_E vs W M) v (φ • (x - x')))|
        ≤ (Com * ‖x - x'‖ / mx_pw hh A0 bb W v *
          ∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)) *
          ((1 + Real.log (1 + 8 * hh / ε)) * (CD * mx_Gam vs W M v * mx_c W v * (φ * ‖x - x'‖))) :=
          mul_le_mul h1 h2 (abs_nonneg _) hnn1
      _ = Com * CD * (1 + Real.log (1 + 8 * hh / ε)) * mx_Gam vs W M v *
          (mx_c W v / mx_pw hh A0 bb W v *
            ∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)) *
          (φ * ‖x - x'‖ * ‖x - x'‖) := by ring
      _ ≤ Com * CD * (1 + Real.log (1 + 8 * hh / ε)) * mx_Gam vs W M v *
          (mx_c W v / mx_pw hh A0 bb W v *
            ∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)) * κ₀ :=
          mul_le_mul_of_nonneg_left hKd (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCom0 hCD0)
            hLg0) hΓ.le) (mul_nonneg hcp hI0))
      _ = _ := by ring
  -- the leading term of the Part A difference is bounded by its own remainder
  have hT1 : ‖x‖ ≤ 2 * mx_pw hh A0 bb W v →
      |mx_om hh A0 bb W x' v * inner ℝ (mx_G ε x - mx_G ε x')
        ((fderiv ℝ (mx_E vs W M) v - (mx_Gam vs W M v * mx_c W v) • ContinuousLinearMap.id ℝ Pos)
          (φ • (x - x')))| ≤
      CG * CR * (1 + Real.log (1 + 8 * hh / ε)) * mx_Gam vs W M v * κ₀ *
        (‖v‖ ^ 2 * mx_c W v ^ 2 / (ε + ‖x‖)) := by
    intro hx2
    have hR := mx_R_bound M
    by_cases hom0 : mx_om hh A0 bb W x' v = 0
    · rw [hom0, zero_mul, abs_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCG0 hCR0) hLg0) hΓ.le) hκ) hP1
    · have hx'2 : ‖x'‖ < 2 * mx_pw hh A0 bb W v := by
        by_contra h
        push_neg at h
        exact hom0 (mx_h_zero (mx_q_sq_ge hp x' h))
      have hsum : ‖x‖ + ‖x'‖ ≤ 16 * hh := by linarith
      have hG := hCG hh0 hε x x' hsum
      have hnorm1 : ‖mx_G ε x - mx_G ε x'‖ ≤ CG * (1 + Real.log (1 + 8 * hh / ε)) * ‖x - x'‖ / (ε + ‖x‖) := hG
      calc |mx_om hh A0 bb W x' v * inner ℝ (mx_G ε x - mx_G ε x')
            ((fderiv ℝ (mx_E vs W M) v - (mx_Gam vs W M v * mx_c W v) • ContinuousLinearMap.id ℝ Pos)
              (φ • (x - x')))|
          = |mx_om hh A0 bb W x' v| * |inner ℝ (mx_G ε x - mx_G ε x')
              ((fderiv ℝ (mx_E vs W M) v - (mx_Gam vs W M v * mx_c W v) • ContinuousLinearMap.id ℝ Pos)
                (φ • (x - x')))| := abs_mul _ _
        _ ≤ 1 * |inner ℝ (mx_G ε x - mx_G ε x')
              ((fderiv ℝ (mx_E vs W M) v - (mx_Gam vs W M v * mx_c W v) • ContinuousLinearMap.id ℝ Pos)
                (φ • (x - x')))| := by
            rw [abs_of_nonneg (hom_nn x')]
            exact mul_le_mul_of_nonneg_right (hom_le x') (abs_nonneg _)
        _ = |inner ℝ (mx_G ε x - mx_G ε x')
              ((fderiv ℝ (mx_E vs W M) v - (mx_Gam vs W M v * mx_c W v) • ContinuousLinearMap.id ℝ Pos)
                (φ • (x - x')))| := one_mul _
        _ ≤ ‖mx_G ε x - mx_G ε x'‖ * ‖(fderiv ℝ (mx_E vs W M) v - (mx_Gam vs W M v * mx_c W v) • ContinuousLinearMap.id ℝ Pos)
              (φ • (x - x'))‖ := abs_real_inner_le_norm _ _
        _ ≤ (CG * (1 + Real.log (1 + 8 * hh / ε)) * ‖x - x'‖ / (ε + ‖x‖)) *
              (CR * mx_Gam vs W M v * ‖v‖ ^ 2 * mx_c W v ^ 2 * (φ * ‖x - x'‖)) :=
            mul_le_mul hnorm1 hRK (norm_nonneg _)
              (div_nonneg (mul_nonneg (mul_nonneg hCG0 hLg0) (norm_nonneg _)) (by positivity))
        _ = CG * CR * (1 + Real.log (1 + 8 * hh / ε)) * mx_Gam vs W M v *
              (‖v‖ ^ 2 * mx_c W v ^ 2 / (ε + ‖x‖)) * (φ * ‖x - x'‖ * ‖x - x'‖) := by ring
        _ ≤ CG * CR * (1 + Real.log (1 + 8 * hh / ε)) * mx_Gam vs W M v *
              (‖v‖ ^ 2 * mx_c W v ^ 2 / (ε + ‖x‖)) * κ₀ :=
            mul_le_mul_of_nonneg_left hKd (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCG0 hCR0)
              hLg0) hΓ.le) hP1)
        _ = CG * CR * (1 + Real.log (1 + 8 * hh / ε)) * mx_Gam vs W M v * κ₀ *
              (‖v‖ ^ 2 * mx_c W v ^ 2 / (ε + ‖x‖)) := by ring
  -- the two cases of the main estimate
  have hK0 : 0 ≤ (CG * CR + Com * CD) * (1 + Real.log (1 + 8 * hh / ε)) * κ₀ * mx_Gam vs W M v :=
    mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg hCG0 hCR0) (mul_nonneg hCom0 hCD0))
      hLg0) hκ) hΓ.le
  have hKQ := mul_nonneg hK0 hQnn
  have hMaQ : 0 ≤ CG * CR * (1 + Real.log (1 + 8 * hh / ε)) * mx_Gam vs W M v * κ₀ *
      (‖v‖ ^ 2 * mx_c W v ^ 2 / (ε + ‖x‖) * (if ‖x‖ ≤ mx_pw hh A0 bb W v then (1:ℝ) else 0) +
        mx_c W v / mx_pw hh A0 bb W v * (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0) +
        mx_c W v / mx_pw hh A0 bb W v *
          ∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)) := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCG0 hCR0) hLg0) hΓ.le) hκ) hQnn
  have hid : -((CG * CR + Com * CD) * (1 + Real.log (1 + 8 * hh / ε)) * κ₀ * mx_Gam vs W M v) *
      (‖v‖ ^ 2 * mx_c W v ^ 2 / (ε + ‖x‖) * (if ‖x‖ ≤ mx_pw hh A0 bb W v then (1:ℝ) else 0) +
        mx_c W v / mx_pw hh A0 bb W v * (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0) +
        mx_c W v / mx_pw hh A0 bb W v *
          ∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)) =
      -(CG * CR * (1 + Real.log (1 + 8 * hh / ε)) * mx_Gam vs W M v * κ₀ *
        (‖v‖ ^ 2 * mx_c W v ^ 2 / (ε + ‖x‖) * (if ‖x‖ ≤ mx_pw hh A0 bb W v then (1:ℝ) else 0) +
        mx_c W v / mx_pw hh A0 bb W v * (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0) +
        mx_c W v / mx_pw hh A0 bb W v *
          ∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0))) -
      Com * CD * (1 + Real.log (1 + 8 * hh / ε)) * mx_Gam vs W M v * κ₀ *
        (‖v‖ ^ 2 * mx_c W v ^ 2 / (ε + ‖x‖) * (if ‖x‖ ≤ mx_pw hh A0 bb W v then (1:ℝ) else 0) +
        mx_c W v / mx_pw hh A0 bb W v * (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0) +
        mx_c W v / mx_pw hh A0 bb W v *
          ∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)) := by
    ring
  rw [hid]
  rcases le_or_gt ‖x‖ (2 * mx_pw hh A0 bb W v) with hx2 | hx2
  · -- Case I: ‖x‖ ≤ 2 pw
    have hS2x := hS2 x (by linarith)
    have hT := hT1 hx2
    have hPQ : ‖v‖ ^ 2 * mx_c W v ^ 2 / (ε + ‖x‖) ≤
        ‖v‖ ^ 2 * mx_c W v ^ 2 / (ε + ‖x‖) * (if ‖x‖ ≤ mx_pw hh A0 bb W v then (1:ℝ) else 0) +
        mx_c W v / mx_pw hh A0 bb W v * (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0) +
        mx_c W v / mx_pw hh A0 bb W v *
          ∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0) := by
      rcases le_or_gt ‖x‖ (mx_pw hh A0 bb W v) with hxp | hxp
      · rw [if_pos hxp, if_pos hx2]
        have := mul_nonneg hcp hI0
        linarith
      · rw [if_neg (not_le.2 hxp), if_pos hx2]
        have hP1le : ‖v‖ ^ 2 * mx_c W v ^ 2 / (ε + ‖x‖) ≤ mx_c W v / mx_pw hh A0 bb W v := by
          rw [div_le_div_iff₀ (by positivity) hp]
          have h1 : ‖v‖ ^ 2 * mx_c W v ^ 2 ≤ mx_c W v := by nlinarith [hc1, hc]
          have h2 : mx_pw hh A0 bb W v ≤ ε + ‖x‖ := by linarith
          calc ‖v‖ ^ 2 * mx_c W v ^ 2 * mx_pw hh A0 bb W v ≤ mx_c W v * mx_pw hh A0 bb W v :=
                mul_le_mul_of_nonneg_right h1 hp.le
            _ ≤ mx_c W v * (ε + ‖x‖) := mul_le_mul_of_nonneg_left h2 hc.le
        have := mul_nonneg hcp hI0
        linarith
    have hX1 := mul_le_mul_of_nonneg_left hPQ
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCG0 hCR0) hLg0) hΓ.le) hκ)
    have hX2 := mul_le_mul_of_nonneg_left hIQ
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCom0 hCD0) hLg0) hΓ.le) hκ)
    have hE1 := neg_abs_le (mx_om hh A0 bb W x' v * inner ℝ (mx_G ε x - mx_G ε x')
      ((fderiv ℝ (mx_E vs W M) v - (mx_Gam vs W M v * mx_c W v) • ContinuousLinearMap.id ℝ Pos)
        (φ • (x - x'))))
    have hE2 := neg_abs_le ((mx_om hh A0 bb W x v - mx_om hh A0 bb W x' v) *
      inner ℝ (mx_G ε x) (fderiv ℝ (mx_E vs W M) v (φ • (x - x'))))
    linarith [hAid, hMono, hE1, hE2, hT, hS2x, hX1, hX2]
  · -- Case II: ‖x‖ > 2 pw, so the cutoff at x vanishes
    have hom_x : mx_om hh A0 bb W x v = 0 := mx_h_zero (mx_q_sq_ge hp x hx2.le)
    have hAd1 : mx_om hh A0 bb W x v * inner ℝ (mx_G ε x) (fderiv ℝ (mx_E vs W M) v (φ • (x - x'))) -
        mx_om hh A0 bb W x' v * inner ℝ (mx_G ε x') (fderiv ℝ (mx_E vs W M) v (φ • (x - x'))) =
        (mx_om hh A0 bb W x v - mx_om hh A0 bb W x' v) *
          inner ℝ (mx_G ε x') (fderiv ℝ (mx_E vs W M) v (φ • (x - x'))) := by
      rw [hom_x]
      ring
    by_cases hx'2 : ‖x'‖ ≤ 2 * mx_pw hh A0 bb W v
    · have hS2x' := hS2 x' (by linarith)
      have hE2 := neg_abs_le ((mx_om hh A0 bb W x v - mx_om hh A0 bb W x' v) *
        inner ℝ (mx_G ε x') (fderiv ℝ (mx_E vs W M) v (φ • (x - x'))))
      have hX2 := mul_le_mul_of_nonneg_left hIQ
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCom0 hCD0) hLg0) hΓ.le) hκ)
      linarith [hAd1, hE2, hS2x', hX2, hMaQ]
    · have hom_x' : mx_om hh A0 bb W x' v = 0 := mx_h_zero (mx_q_sq_ge hp x' (not_le.1 hx'2).le)
      have hAd0 : mx_om hh A0 bb W x v * inner ℝ (mx_G ε x) (fderiv ℝ (mx_E vs W M) v (φ • (x - x'))) -
          mx_om hh A0 bb W x' v * inner ℝ (mx_G ε x') (fderiv ℝ (mx_E vs W M) v (φ • (x - x'))) = 0 := by
        rw [hom_x, hom_x']
        ring
      linarith [hAd0, hKQ]

end ChaosF.Proofs
