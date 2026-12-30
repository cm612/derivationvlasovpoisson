module

public import RieszChaos.ProofsB.Zero.ZlgDeriv

/-! # Abstract score estimates for a positive C^2 function (Z3 item 3, first part). -/

@[expose] public section

open Set Metric

namespace RieszChaos

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem zlg_inv_mul {x : ℝ} (hx : 0 < x) (lam : ℝ) :
    x⁻¹ * x ^ (1 - lam) = x ^ (-lam) := by
  have h1 : x ^ (1 - lam) = x * x ^ (-lam) := by
    rw [show 1 - lam = 1 + -lam by ring, Real.rpow_add hx, Real.rpow_one]
  rw [h1, ← mul_assoc, inv_mul_cancel₀ hx.ne', one_mul]

theorem zlg_rpow_sq {x : ℝ} (hx : 0 < x) (p : ℝ) : (x ^ p) ^ 2 = x ^ (2 * p) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
  congr 1
  push_cast
  ring

theorem zlg_sq_neg {x : ℝ} (hx : 0 < x) (lam : ℝ) : x ^ (-(2 * lam)) = (x ^ (-lam)) ^ 2 := by
  rw [zlg_rpow_sq hx]
  congr 1
  ring

theorem zlg_inv_sq_mul {x : ℝ} (hx : 0 < x) (lam : ℝ) :
    (x ^ 2)⁻¹ * (x ^ (1 - lam)) ^ 2 = x ^ (-(2 * lam)) := by
  have h : (x ^ 2)⁻¹ * (x ^ (1 - lam)) ^ 2 = (x⁻¹ * x ^ (1 - lam)) ^ 2 := by
    rw [mul_pow, inv_pow]
  rw [h, zlg_inv_mul hx lam, zlg_sq_neg hx lam]

theorem zlg_rpow_cancel {x : ℝ} (hx : 0 < x) {a b : ℝ} (h : a + b = 0) :
    x ^ a * x ^ b = 1 := by
  rw [← Real.rpow_add hx, h, Real.rpow_zero]

theorem zlg_abs_reg {F : E → ℝ} (hF : ContDiff ℝ 2 F) :
    Differentiable ℝ F ∧ Differentiable ℝ (fderiv ℝ F) := by
  refine ⟨hF.differentiable (by norm_num), ?_⟩
  exact (hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)

theorem zlg_abs_logD {F : E → ℝ} (hF : ContDiff ℝ 2 F) (hpos : ∀ z, 0 < F z) (z : E) :
    fderiv ℝ (fun w => Real.log (F w)) z = (F z)⁻¹ • fderiv ℝ F z :=
  (((zlg_abs_reg hF).1 z).hasFDerivAt.log (hpos z).ne').fderiv

theorem zlg_abs_Lf_hasFDerivAt {F : E → ℝ} (hF : ContDiff ℝ 2 F) (hpos : ∀ z, 0 < F z) (z : E) :
    HasFDerivAt (fun w => (F w)⁻¹ • fderiv ℝ F w)
      ((F z)⁻¹ • fderiv ℝ (fderiv ℝ F) z +
        ((-(F z ^ 2)⁻¹) • fderiv ℝ F z).smulRight (fderiv ℝ F z)) z := by
  have hc : HasFDerivAt (fun w => (F w)⁻¹) ((-(F z ^ 2)⁻¹) • fderiv ℝ F z) z :=
    (hasDerivAt_inv (hpos z).ne').comp_hasFDerivAt z ((zlg_abs_reg hF).1 z).hasFDerivAt
  have hd : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) z) z :=
    ((zlg_abs_reg hF).2 z).hasFDerivAt
  exact hc.smul hd

/-- (a) First derivative of `log F`. -/
theorem zlg_abs_first {F : E → ℝ} {A C lam : ℝ} (hF : ContDiff ℝ 2 F)
    (hpos : ∀ z, 0 < F z) (hA : ∀ z, F z ≤ A) (hlam : 0 < lam) (hC0 : 0 ≤ C)
    (h1 : ∀ z, ‖fderiv ℝ F z‖ ≤ C * F z ^ (1 - lam))
    (h2 : ∀ z, ‖iteratedFDeriv ℝ 2 F z‖ ≤ C * F z ^ (1 - lam)) (z : E) :
    ‖fderiv ℝ (fun w => Real.log (F w)) z‖ ≤ C * F z ^ (-lam) := by
  rw [zlg_abs_logD hF hpos z, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hpos z).le)]
  calc (F z)⁻¹ * ‖fderiv ℝ F z‖ ≤ (F z)⁻¹ * (C * F z ^ (1 - lam)) :=
        mul_le_mul_of_nonneg_left (h1 z) (inv_nonneg.2 (hpos z).le)
    _ = C * ((F z)⁻¹ * F z ^ (1 - lam)) := by ring
    _ = C * F z ^ (-lam) := by rw [zlg_inv_mul (hpos z) lam]

/-- (b) Second derivative of `log F`, in the form `fderiv` of the first derivative. -/
theorem zlg_abs_second_core {F : E → ℝ} {A C lam : ℝ} (hF : ContDiff ℝ 2 F)
    (hpos : ∀ z, 0 < F z) (hA : ∀ z, F z ≤ A) (hlam : 0 < lam) (hC0 : 0 ≤ C)
    (h1 : ∀ z, ‖fderiv ℝ F z‖ ≤ C * F z ^ (1 - lam))
    (h2 : ∀ z, ‖iteratedFDeriv ℝ 2 F z‖ ≤ C * F z ^ (1 - lam)) (z : E) :
    ‖fderiv ℝ (fun w => (F w)⁻¹ • fderiv ℝ F w) z‖ ≤
      (C * A ^ lam + C ^ 2) * F z ^ (-(2 * lam)) := by
  rw [(zlg_abs_Lf_hasFDerivAt hF hpos z).fderiv]
  have hFz := hpos z
  have hd2 : ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ C * F z ^ (1 - lam) := by
    have e : ‖fderiv ℝ (fderiv ℝ F) z‖ = ‖iteratedFDeriv ℝ 2 F z‖ := by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    rw [e]
    exact h2 z
  have t1 : ‖(F z)⁻¹ • fderiv ℝ (fderiv ℝ F) z‖ ≤ C * A ^ lam * F z ^ (-(2 * lam)) := by
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [Real.norm_of_nonneg (inv_nonneg.2 hFz.le)]
    calc (F z)⁻¹ * ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ (F z)⁻¹ * (C * F z ^ (1 - lam)) :=
          mul_le_mul_of_nonneg_left hd2 (inv_nonneg.2 hFz.le)
      _ = C * F z ^ (-lam) := by
          rw [show (F z)⁻¹ * (C * F z ^ (1 - lam)) = C * ((F z)⁻¹ * F z ^ (1 - lam)) by ring,
            zlg_inv_mul hFz lam]
      _ = C * (F z ^ lam * F z ^ (-(2 * lam))) := by
          rw [← Real.rpow_add hFz, show lam + -(2 * lam) = -lam by ring]
      _ ≤ C * (A ^ lam * F z ^ (-(2 * lam))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hFz.le (hA z) hlam.le)
              (Real.rpow_nonneg hFz.le _)) hC0
      _ = C * A ^ lam * F z ^ (-(2 * lam)) := by ring
  have t2 : ‖((-(F z ^ 2)⁻¹) • fderiv ℝ F z).smulRight (fderiv ℝ F z)‖ ≤
      C ^ 2 * F z ^ (-(2 * lam)) := by
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, norm_neg,
      Real.norm_of_nonneg (by positivity)]
    calc (F z ^ 2)⁻¹ * ‖fderiv ℝ F z‖ * ‖fderiv ℝ F z‖
        ≤ (F z ^ 2)⁻¹ * (C * F z ^ (1 - lam)) * (C * F z ^ (1 - lam)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (h1 z) (by positivity))
            (h1 z) (norm_nonneg _)
            (mul_nonneg (by positivity) (mul_nonneg hC0 (Real.rpow_nonneg hFz.le _)))
      _ = C ^ 2 * ((F z ^ 2)⁻¹ * (F z ^ (1 - lam)) ^ 2) := by ring
      _ = C ^ 2 * F z ^ (-(2 * lam)) := by rw [zlg_inv_sq_mul hFz lam]
  calc _ ≤ ‖(F z)⁻¹ • fderiv ℝ (fderiv ℝ F) z‖ +
        ‖((-(F z ^ 2)⁻¹) • fderiv ℝ F z).smulRight (fderiv ℝ F z)‖ :=
          ContinuousLinearMap.opNorm_add_le _ _
    _ ≤ C * A ^ lam * F z ^ (-(2 * lam)) + C ^ 2 * F z ^ (-(2 * lam)) := add_le_add t1 t2
    _ = (C * A ^ lam + C ^ 2) * F z ^ (-(2 * lam)) := by ring

/-- (b) Second derivative of `log F`. -/
theorem zlg_abs_second {F : E → ℝ} {A C lam : ℝ} (hF : ContDiff ℝ 2 F)
    (hpos : ∀ z, 0 < F z) (hA : ∀ z, F z ≤ A) (hlam : 0 < lam) (hC0 : 0 ≤ C)
    (h1 : ∀ z, ‖fderiv ℝ F z‖ ≤ C * F z ^ (1 - lam))
    (h2 : ∀ z, ‖iteratedFDeriv ℝ 2 F z‖ ≤ C * F z ^ (1 - lam)) (z : E) :
    ‖fderiv ℝ (fderiv ℝ (fun w => Real.log (F w))) z‖ ≤
      (C * A ^ lam + C ^ 2) * F z ^ (-(2 * lam)) := by
  rw [show fderiv ℝ (fun w => Real.log (F w)) = fun w => (F w)⁻¹ • fderiv ℝ F w from
    funext (zlg_abs_logD hF hpos)]
  exact zlg_abs_second_core hF hpos hA hlam hC0 h1 h2 z

/-- (c) `F^lam` is Lipschitz with constant `lam * C`. -/
theorem zlg_abs_power {F : E → ℝ} {A C lam : ℝ} (hF : ContDiff ℝ 2 F)
    (hpos : ∀ z, 0 < F z) (hlam : 0 < lam) (hC0 : 0 ≤ C)
    (h1 : ∀ z, ‖fderiv ℝ F z‖ ≤ C * F z ^ (1 - lam)) (z z' : E) :
    ‖F z ^ lam - F z' ^ lam‖ ≤ lam * C * ‖z - z'‖ := by
  have hH : ∀ w, HasFDerivAt (fun u => F u ^ lam) ((lam * F w ^ (lam - 1)) • fderiv ℝ F w) w :=
    fun w => ((zlg_abs_reg hF).1 w).hasFDerivAt.rpow_const (Or.inl (hpos w).ne')
  have hbound : ∀ w ∈ (univ : Set E), ‖fderiv ℝ (fun u => F u ^ lam) w‖ ≤ lam * C := by
    intro w _
    rw [(hH w).fderiv, norm_smul,
      Real.norm_of_nonneg (mul_nonneg hlam.le (Real.rpow_nonneg (hpos w).le _))]
    calc lam * F w ^ (lam - 1) * ‖fderiv ℝ F w‖
        ≤ lam * F w ^ (lam - 1) * (C * F w ^ (1 - lam)) :=
          mul_le_mul_of_nonneg_left (h1 w) (mul_nonneg hlam.le (Real.rpow_nonneg (hpos w).le _))
      _ = lam * C * (F w ^ (lam - 1) * F w ^ (1 - lam)) := by ring
      _ = lam * C := by rw [zlg_rpow_cancel (hpos w) (a := lam - 1) (b := 1 - lam) (by ring),
          mul_one]
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (f := fun u => F u ^ lam) (s := univ)
    (fun x _ => (hH x).differentiableAt) hbound convex_univ (mem_univ z') (mem_univ z)
  exact this

/-- (d) Lipschitz bound for `L = fderiv (log F)`, with constant `4 (C A^lam + C^2) + 3 C (lam C + 1)`. -/
theorem zlg_abs_lip {F : E → ℝ} {A C lam : ℝ} (hF : ContDiff ℝ 2 F)
    (hpos : ∀ z, 0 < F z) (hA : ∀ z, F z ≤ A) (hlam : 0 < lam) (hC0 : 0 ≤ C)
    (h1 : ∀ z, ‖fderiv ℝ F z‖ ≤ C * F z ^ (1 - lam))
    (h2 : ∀ z, ‖iteratedFDeriv ℝ 2 F z‖ ≤ C * F z ^ (1 - lam)) (z z' : E) :
    ‖fderiv ℝ (fun w => Real.log (F w)) z - fderiv ℝ (fun w => Real.log (F w)) z'‖ ≤
      (4 * (C * A ^ lam + C ^ 2) + 3 * C * (lam * C + 1)) * ‖z - z'‖ *
        (F z ^ (-(2 * lam)) + F z' ^ (-(2 * lam))) := by
  rw [zlg_abs_logD hF hpos z, zlg_abs_logD hF hpos z']
  have hK0 : 0 ≤ lam * C := mul_nonneg hlam.le hC0
  have hden : 0 < 2 * (lam * C + 1) := by linarith
  have hHz : 0 < F z ^ lam := Real.rpow_pos_of_pos (hpos z) lam
  have hC'0 : 0 ≤ C * A ^ lam + C ^ 2 :=
    add_nonneg (mul_nonneg hC0 (Real.rpow_nonneg (le_trans (hpos z).le (hA z)) _)) (sq_nonneg C)
  have hC3 : 0 ≤ 3 * C * (lam * C + 1) := mul_nonneg (mul_nonneg (by norm_num) hC0) (by linarith)
  have hQz : 0 ≤ F z ^ (-(2 * lam)) := Real.rpow_nonneg (hpos z).le _
  have hQz' : 0 ≤ F z' ^ (-(2 * lam)) := Real.rpow_nonneg (hpos z').le _
  have hd0 : 0 ≤ ‖z - z'‖ := norm_nonneg _
  by_cases hcase : ‖z - z'‖ ≤ F z ^ lam / (2 * (lam * C + 1))
  · -- Case 1: the segment stays in the region where `F^lam` is comparable to its value at `z`.
    have hr : 0 ≤ F z ^ lam / (2 * (lam * C + 1)) := div_nonneg hHz.le hden.le
    have hball : ∀ w ∈ closedBall z (F z ^ lam / (2 * (lam * C + 1))),
        ‖fderiv ℝ (fun u => (F u)⁻¹ • fderiv ℝ F u) w‖ ≤
          (C * A ^ lam + C ^ 2) * (4 * F z ^ (-(2 * lam))) := by
      intro w hw
      have hwd : ‖w - z‖ ≤ F z ^ lam / (2 * (lam * C + 1)) := by
        have := mem_closedBall.1 hw
        rwa [dist_eq_norm] at this
      have hpw : |F w ^ lam - F z ^ lam| ≤ lam * C * ‖w - z‖ := by
        rw [← Real.norm_eq_abs]
        exact zlg_abs_power (A := A) hF hpos hlam hC0 h1 w z
      have hk : lam * C * ‖w - z‖ ≤ F z ^ lam / 2 := by
        have h6 : lam * C * ‖w - z‖ ≤ lam * C * (F z ^ lam / (2 * (lam * C + 1))) :=
          mul_le_mul_of_nonneg_left hwd hK0
        have h7 : lam * C * (F z ^ lam / (2 * (lam * C + 1))) ≤ F z ^ lam / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ hden (by norm_num)]
          nlinarith [hHz]
        linarith
      have hHw : F z ^ lam / 2 ≤ F w ^ lam := by
        have h8 := (abs_le.1 hpw).1
        linarith
      have hHw_pos : 0 < F z ^ lam / 2 := by positivity
      have hw1 : F w ^ (-lam) ≤ 2 * F z ^ (-lam) := by
        rw [Real.rpow_neg (hpos w).le, Real.rpow_neg (hpos z).le]
        calc (F w ^ lam)⁻¹ ≤ (F z ^ lam / 2)⁻¹ := inv_anti₀ hHw_pos hHw
          _ = 2 * (F z ^ lam)⁻¹ := by rw [inv_div]; ring
      have hw2 : F w ^ (-(2 * lam)) ≤ 4 * F z ^ (-(2 * lam)) := by
        rw [zlg_sq_neg (hpos w) lam, zlg_sq_neg (hpos z) lam]
        calc (F w ^ (-lam)) ^ 2 ≤ (2 * F z ^ (-lam)) ^ 2 :=
              pow_le_pow_left₀ (Real.rpow_nonneg (hpos w).le _) hw1 2
          _ = 4 * (F z ^ (-lam)) ^ 2 := by ring
      calc _ ≤ (C * A ^ lam + C ^ 2) * F w ^ (-(2 * lam)) :=
            zlg_abs_second_core hF hpos hA hlam hC0 h1 h2 w
        _ ≤ (C * A ^ lam + C ^ 2) * (4 * F z ^ (-(2 * lam))) :=
            mul_le_mul_of_nonneg_left hw2 hC'0
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
      (f := fun u => (F u)⁻¹ • fderiv ℝ F u) (s := closedBall z (F z ^ lam / (2 * (lam * C + 1))))
      (C := (C * A ^ lam + C ^ 2) * (4 * F z ^ (-(2 * lam))))
      (fun x _ => (zlg_abs_Lf_hasFDerivAt hF hpos x).differentiableAt) hball
      (convex_closedBall _ _) (mem_closedBall_self hr)
      (mem_closedBall.2 (by rw [dist_eq_norm, norm_sub_rev]; exact hcase))
    rw [norm_sub_rev]
    refine hmv.trans ?_
    rw [norm_sub_rev z' z]
    nlinarith [mul_nonneg (mul_nonneg hC'0 hd0) hQz', mul_nonneg (mul_nonneg hC3 hd0)
      (add_nonneg hQz hQz')]
  · -- Case 2: the distance is at least `F z^lam / (2 (lam C + 1))`.
    replace hcase := not_le.1 hcase
    obtain ⟨a, ha⟩ : ∃ a, a = F z ^ (-lam) := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = F z' ^ (-lam) := ⟨_, rfl⟩
    obtain ⟨d, hd⟩ : ∃ d, d = ‖z - z'‖ := ⟨_, rfl⟩
    rw [← hd] at hcase hd0
    have ha_pos : 0 < a := by rw [ha]; exact Real.rpow_pos_of_pos (hpos z) _
    have hb0 : 0 ≤ b := by rw [hb]; exact Real.rpow_nonneg (hpos z').le _
    have ha0 : 0 ≤ a := ha_pos.le
    have hHa : F z ^ lam * a = 1 := by
      rw [ha, Real.rpow_neg (hpos z).le, mul_inv_cancel₀ hHz.ne']
    have hlt : F z ^ lam < 2 * (lam * C + 1) * d := by
      have h := (div_lt_iff₀ hden).1 hcase
      linarith
    have h1' : 1 ≤ 2 * (lam * C + 1) * d * a := by
      have := mul_lt_mul_of_pos_right hlt ha_pos
      linarith
    have hA1 : a ≤ 2 * (lam * C + 1) * d * a ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left h1' ha0]
    have hB1 : b ≤ 2 * (lam * C + 1) * d * (a * b) := by
      nlinarith [mul_le_mul_of_nonneg_left h1' hb0]
    have hab : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]
    have hK1 : 0 ≤ (lam * C + 1) * d := mul_nonneg (by linarith) hd0
    have hsum : a + b ≤ 3 * (lam * C + 1) * d * (a ^ 2 + b ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hab hK1, mul_nonneg hK1 (sq_nonneg b),
        mul_nonneg hK1 (sq_nonneg a)]
    have hL1 : ‖fderiv ℝ (fun w => Real.log (F w)) z‖ ≤ C * a := by
      rw [ha]; exact zlg_abs_first hF hpos hA hlam hC0 h1 h2 z
    have hL2 : ‖fderiv ℝ (fun w => Real.log (F w)) z'‖ ≤ C * b := by
      rw [hb]; exact zlg_abs_first hF hpos hA hlam hC0 h1 h2 z'
    have hQa : F z ^ (-(2 * lam)) = a ^ 2 := by rw [zlg_sq_neg (hpos z) lam, ha]
    have hQb : F z' ^ (-(2 * lam)) = b ^ 2 := by rw [zlg_sq_neg (hpos z') lam, hb]
    rw [← zlg_abs_logD hF hpos z, ← zlg_abs_logD hF hpos z', ← hd, hQa, hQb]
    have hfin : C * (a + b) ≤ 3 * C * (lam * C + 1) * d * (a ^ 2 + b ^ 2) := by
      have := mul_le_mul_of_nonneg_left hsum hC0
      nlinarith [this]
    calc _ ≤ ‖fderiv ℝ (fun w => Real.log (F w)) z‖ +
          ‖fderiv ℝ (fun w => Real.log (F w)) z'‖ := norm_sub_le _ _
      _ ≤ C * a + C * b := add_le_add hL1 hL2
      _ = C * (a + b) := by ring
      _ ≤ 3 * C * (lam * C + 1) * d * (a ^ 2 + b ^ 2) := hfin
      _ ≤ (4 * (C * A ^ lam + C ^ 2) + 3 * C * (lam * C + 1)) * d * (a ^ 2 + b ^ 2) := by
          have : 0 ≤ 4 * (C * A ^ lam + C ^ 2) := by linarith
          nlinarith [mul_nonneg (mul_nonneg this hd0) (add_nonneg (sq_nonneg a) (sq_nonneg b))]

end RieszChaos
