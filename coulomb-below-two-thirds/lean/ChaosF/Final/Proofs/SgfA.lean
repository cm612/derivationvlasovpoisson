module

public import ChaosF.Final.Proofs.FluxKer
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Part B (sgf), elementary inequalities: the entropy inequalities `u <= 6 klFun u` (`u >= 2`) and
`(s-1)^2 <= 6 klFun s` (`0 <= s <= 2`), and the kernel bound `||K * w||_inf <= C W^(1/3) M^(2/3)`
for `0 <= w <= M`, `int w <= W` (the splitting bound `flx_kernel_split` with the optimal radius). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory InformationTheory Set Filter
open scoped ENNReal

/-- `u <= 6 klFun u` for `u >= 2`. -/
lemma sgf_klFun_ge {u : ℝ} (hu : 2 ≤ u) : u ≤ 6 * klFun u := by
  have hu0 : 0 < u := by linarith
  have hlog : Real.log 2 + 1 - 2 / u ≤ Real.log u := by
    have h := Real.one_sub_inv_le_log_of_pos (x := u / 2) (by positivity)
    rw [Real.log_div hu0.ne' (by norm_num)] at h
    have e : (u / 2)⁻¹ = 2 / u := by field_simp
    rw [e] at h
    linarith
  have hlog' : u * (Real.log 2 + 1 - 2 / u) ≤ u * Real.log u := mul_le_mul_of_nonneg_left hlog hu0.le
  have e2 : u * (Real.log 2 + 1 - 2 / u) = u * Real.log 2 + u - 2 := by field_simp
  have hl2 := Real.log_two_gt_d9
  have hk : klFun u = u * Real.log u - u + 1 := by unfold klFun; ring
  rw [hk]
  nlinarith

/-- `(s-1)^2 <= 6 klFun s` for `0 <= s <= 2`. -/
lemma sgf_sq_le_klFun {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2) : (s - 1) ^ 2 ≤ 6 * klFun s := by
  have hk : klFun s = s * Real.log s - s + 1 := by unfold klFun; ring
  rcases hs0.eq_or_lt with h | h
  · rw [← h]; norm_num [klFun]
  · set q := Real.sqrt s with hq
    have hq0 : 0 < q := Real.sqrt_pos.2 h
    have hqs : q * q = s := Real.mul_self_sqrt hs0
    have hq2 : q ≤ 1.42 := by nlinarith
    have hlog : 1 - q⁻¹ ≤ Real.log q := Real.one_sub_inv_le_log_of_pos hq0
    have hls : Real.log s = 2 * Real.log q := by
      rw [← hqs, Real.log_mul hq0.ne' hq0.ne']; ring
    have h1 : s * Real.log s ≥ 2 * s * (1 - q⁻¹) := by
      rw [hls]; nlinarith
    have h2 : 2 * s * (1 - q⁻¹) = 2 * q * q - 2 * q := by
      rw [← hqs]; field_simp
    have hc : (q + 1) ^ 2 ≤ 6 := by nlinarith
    have h3 : (s - 1) ^ 2 ≤ 6 * (q - 1) ^ 2 := by
      rw [← hqs]
      nlinarith [mul_nonneg (sq_nonneg (q - 1)) (sub_nonneg.2 hc)]
    have h4 : (q - 1) ^ 2 ≤ klFun s := by
      rw [hk]; nlinarith
    nlinarith [sq_nonneg (q - 1)]

/-- Kernel bound: `∫ |K(x-y)| w(y) dy <= (3 vol(B_1) + 1) W^(1/3) M^(2/3)` for `0 <= w <= M`, `∫ w <= W`. -/
theorem sgf_kern_real {M W : ℝ} (hM : 0 < M) (hW : 0 < W) (w : Pos → ℝ) (hw0 : ∀ y, 0 ≤ w y)
    (hwM : ∀ y, w y ≤ M) (hwi : Integrable w) (hwW : ∫ y, w y ≤ W) (x : Pos) :
    ∫ y, ‖CoulombCutoff.coulombKernel 1 (x - y)‖ * w y ≤
      (3 * volume.real (Metric.ball (0 : Pos) 1) + 1) * W ^ (1 / 3 : ℝ) * M ^ (2 / 3 : ℝ) := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = W ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = M ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; exact Real.rpow_pos_of_pos hW _
  have hb0 : 0 < b := by rw [hb]; exact Real.rpow_pos_of_pos hM _
  have ha3 : a ^ 3 = W := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hW.le]; norm_num
  have hb3 : b ^ 3 = M := by
    rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul hM.le]; norm_num
  have hM23 : M ^ (2 / 3 : ℝ) = b ^ 2 := by
    rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul hM.le]; norm_num
  have hW13 : W ^ (1 / 3 : ℝ) = a := ha.symm
  have hle : (a / b)⁻¹ ^ 2 * ∫ y, w y ≤ (a / b)⁻¹ ^ 2 * W :=
    mul_le_mul_of_nonneg_left hwW (sq_nonneg _)
  refine (flx_kernel_split (a / b) M (div_pos ha0 hb0) w hw0 hwM hwi x).trans ?_
  refine (add_le_add le_rfl hle).trans (le_of_eq ?_)
  rw [hW13, hM23, ← ha3, ← hb3]
  field_simp

end ChaosF.Proofs
