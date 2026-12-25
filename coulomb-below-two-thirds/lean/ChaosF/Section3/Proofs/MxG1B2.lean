module

public import ChaosF.Section3.Proofs.MxG1B

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

lemma mx_F_deriv_bound {K hh A0 bb W : ℝ} {x v : Pos} (hW : 0 < W) (hh0 : 0 < hh) (hA : 0 ≤ A0)
    (hb : 0 < bb) (hK0 : 0 ≤ K) (hqS : mx_Sym K W (mx_q hh A0 bb W))
    (hc : ‖x‖ ≤ 2 * mx_pw hh A0 bb W v) (i : ℕ) (hi1 : 1 ≤ i) (hi3 : i ≤ 3) :
    ‖iteratedFDeriv ℝ i (fun v' => ‖x‖ ^ 2 * mx_q hh A0 bb W v') v‖ * √(W ^ 2 + ‖v‖ ^ 2) ^ i
      ≤ 4 * |K| := by
  have hqi := hqS.2.2.2 v i hi3
  rw [show (fun v' => ‖x‖ ^ 2 * mx_q hh A0 bb W v') = (‖x‖ ^ 2) • mx_q hh A0 bb W from rfl,
    iteratedFDeriv_const_smul_apply (mx_contDiffAt_nat hqS.2.1 i v), norm_smul,
    Real.norm_of_nonneg (sq_nonneg _)]
  have hs : 0 < √(W ^ 2 + ‖v‖ ^ 2) := mx_scale_pos hW v
  have hsi : 0 < √(W ^ 2 + ‖v‖ ^ 2) ^ i := pow_pos hs i
  have h4 := mx_q_sq_le hh0 hA hb hW x v hc
  calc ‖x‖ ^ 2 * ‖iteratedFDeriv ℝ i (mx_q hh A0 bb W) v‖ * √(W ^ 2 + ‖v‖ ^ 2) ^ i
      ≤ ‖x‖ ^ 2 * (K * mx_q hh A0 bb W v * (√(W ^ 2 + ‖v‖ ^ 2) ^ i)⁻¹) * √(W ^ 2 + ‖v‖ ^ 2) ^ i :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqi (sq_nonneg _)) hsi.le
    _ = K * (‖x‖ ^ 2 * mx_q hh A0 bb W v) := by field_simp
    _ ≤ K * 4 := mul_le_mul_of_nonneg_left h4 hK0
    _ ≤ 4 * |K| := by linarith [le_abs_self K]

theorem mx_om_fderiv_x : ∀ (hh A0 bb W : ℝ) (x y v : Pos),
    fderiv ℝ (fun x' => mx_om hh A0 bb W x' v) x y =
      deriv mx_h (‖x‖ ^ 2 * mx_q hh A0 bb W v) * (2 * mx_q hh A0 bb W v * inner ℝ x y) := by
  intro hh A0 bb W x y v
  have hF0 := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (mx_q hh A0 bb W v)
  have hF : HasFDerivAt (fun x' : Pos => ‖x'‖ ^ 2 * mx_q hh A0 bb W v)
      (mx_q hh A0 bb W v • (2 • innerSL ℝ x)) x := by
    convert hF0 using 1
    funext x'
    ring
  have hd : HasDerivAt mx_h (deriv mx_h (‖x‖ ^ 2 * mx_q hh A0 bb W v)) (‖x‖ ^ 2 * mx_q hh A0 bb W v) :=
    ((mx_h_contDiff.differentiable (by simp)).differentiableAt).hasDerivAt
  have hcomp := hd.comp_hasFDerivAt x hF
  have hfd : fderiv ℝ (fun x' => mx_om hh A0 bb W x' v) x =
      deriv mx_h (‖x‖ ^ 2 * mx_q hh A0 bb W v) • (mx_q hh A0 bb W v • (2 • innerSL ℝ x)) :=
    hcomp.fderiv
  rw [hfd]
  first
    | (simp only [ContinuousLinearMap.coe_smul', Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]; ring)
    | (simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring)
    | (simp only [innerSL_apply_apply, smul_eq_mul, ContinuousLinearMap.smul_apply]; ring)

theorem mx_om_dx_bound : ∃ C : ℝ, ∀ (hh A0 bb W : ℝ) (x y v : Pos), 0 < W → W ≤ 1 → 0 ≤ A0 →
    0 < bb → 0 < hh →
    |fderiv ℝ (fun x' => mx_om hh A0 bb W x' v) x y| ≤
      C * ‖y‖ / mx_pw hh A0 bb W v * (if mx_pw hh A0 bb W v ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then 1 else 0) := by
  obtain ⟨K1, hK1⟩ := mx_h_bound
  have hdb : ∀ s : ℝ, ‖deriv mx_h s‖ ≤ K1 := fun s => by
    have := hK1 1 (by norm_num) s
    rwa [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one] at this
  have hK10 : 0 ≤ K1 := le_trans (norm_nonneg _) (hdb 0)
  refine ⟨4 * |K1|, fun hh A0 bb W x y v hW hW1 hA hb hh0 => ?_⟩
  rw [mx_om_fderiv_x]
  have hp := mx_pw_pos hh A0 bb W hh0 hA hb hW v
  by_cases hi : mx_pw hh A0 bb W v ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * mx_pw hh A0 bb W v
  · rw [if_pos hi, mul_one]
    have hqx : mx_q hh A0 bb W v * ‖x‖ ≤ 2 / mx_pw hh A0 bb W v := by
      unfold mx_q
      rw [mx_q_eq hp, inv_mul_eq_div, div_le_div_iff₀ (by positivity) hp]
      nlinarith [hi.2]
    have hq0 : 0 ≤ mx_q hh A0 bb W v := by unfold mx_q; positivity
    have hinner : |inner ℝ x y| ≤ ‖x‖ * ‖y‖ := abs_real_inner_le_norm x y
    have h1 := hdb (‖x‖ ^ 2 * mx_q hh A0 bb W v)
    have h2 : 2 * mx_q hh A0 bb W v * |inner ℝ x y| ≤ 2 * mx_q hh A0 bb W v * (‖x‖ * ‖y‖) :=
      mul_le_mul_of_nonneg_left hinner (by positivity)
    have h3 : mx_q hh A0 bb W v * ‖x‖ * ‖y‖ ≤ 2 / mx_pw hh A0 bb W v * ‖y‖ :=
      mul_le_mul_of_nonneg_right hqx (norm_nonneg _)
    calc |deriv mx_h (‖x‖ ^ 2 * mx_q hh A0 bb W v) * (2 * mx_q hh A0 bb W v * inner ℝ x y)|
        = ‖deriv mx_h (‖x‖ ^ 2 * mx_q hh A0 bb W v)‖ * (2 * mx_q hh A0 bb W v * |inner ℝ x y|) := by
          rw [abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * mx_q hh A0 bb W v)]
      _ ≤ K1 * (2 * mx_q hh A0 bb W v * |inner ℝ x y|) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ K1 * (2 * mx_q hh A0 bb W v * (‖x‖ * ‖y‖)) := mul_le_mul_of_nonneg_left h2 hK10
      _ ≤ K1 * (2 * (2 / mx_pw hh A0 bb W v * ‖y‖)) := by
          apply mul_le_mul_of_nonneg_left _ hK10
          linarith [h3]
      _ = 4 * |K1| * ‖y‖ / mx_pw hh A0 bb W v := by
          rw [abs_of_nonneg hK10]; ring
  · rw [if_neg hi, mul_zero]
    have hz : deriv mx_h (‖x‖ ^ 2 * mx_q hh A0 bb W v) = 0 := by
      by_cases h1 : ‖x‖ < mx_pw hh A0 bb W v
      · exact mx_deriv_zero_of (Or.inl (mx_q_sq_lt hh0 hA hb hW x v h1))
      · exact mx_deriv_zero_of (Or.inr (mx_q_sq_gt hh0 hA hb hW x v
          (by by_contra h; exact hi ⟨not_lt.1 h1, not_lt.1 h⟩)))
    rw [hz, zero_mul, abs_zero]


theorem mx_om_dv_dx_bound : ∃ C : ℝ, ∀ (hh A0 bb W : ℝ) (x y v : Pos), 0 < W → W ≤ 1 → 0 ≤ A0 →
    0 < bb → 0 < hh → ∀ m : ℕ, m ≤ 2 →
    ‖iteratedFDeriv ℝ m (fun v' => fderiv ℝ (fun x' => mx_om hh A0 bb W x' v') x y) v‖ ≤
      C * ‖y‖ / mx_pw hh A0 bb W v * √(mx_c W v) ^ m *
        (if mx_pw hh A0 bb W v ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then 1 else 0) := by
  obtain ⟨Kd, hKd⟩ := mx_dh_bound
  obtain ⟨K, hKq⟩ := mx_q_sym
  have hdh : ContDiff ℝ (⊤ : ℕ∞) (deriv mx_h) := (contDiff_infty_iff_deriv.1 mx_h_contDiff).2
  have hKd0 : 0 ≤ Kd := le_trans (norm_nonneg _) (hKd 0 (by norm_num) 0)
  refine ⟨16 * (2 * |Kd| * (max 1 (4 * |K|)) ^ 2) * |K|, fun hh A0 bb W x y v hW hW1 hA hb hh0 m hm => ?_⟩
  have hqS := hKq hh A0 bb W hW hW1 hA hb hh0
  have hK0 : 0 ≤ K := hqS.1
  have hD1 : 1 ≤ max 1 (4 * |K|) := le_max_left _ _
  have hsq : √(mx_c W v) = (√(W ^ 2 + ‖v‖ ^ 2))⁻¹ := by
    unfold mx_c
    rw [Real.sqrt_inv]
  have hs : 0 < √(W ^ 2 + ‖v‖ ^ 2) := mx_scale_pos hW v
  have hp := mx_pw_pos hh A0 bb W hh0 hA hb hW v
  have hcont : ContinuousAt (fun v' => ‖x‖ ^ 2 * mx_q hh A0 bb W v') v :=
    continuousAt_const.mul (hqS.2.1.continuous.continuousAt)
  have hF : ContDiff ℝ (⊤ : ℕ∞) (fun v' => ‖x‖ ^ 2 * mx_q hh A0 bb W v') :=
    contDiff_const.mul hqS.2.1
  have hfc : ContDiff ℝ (⊤ : ℕ∞) (fun v' => deriv mx_h (‖x‖ ^ 2 * mx_q hh A0 bb W v')) :=
    hdh.comp hF
  have hjq : ∀ j : ℕ, j ≤ 2 → ‖iteratedFDeriv ℝ j (mx_q hh A0 bb W) v‖ ≤
      K * mx_q hh A0 bb W v * √(mx_c W v) ^ j := by
    intro j hj
    have h := hqS.2.2.2 v j (by omega)
    rw [hsq, inv_pow]
    exact h
  have hC2j : ∀ j : ℕ, ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) = 2 ^ j := fun j => by
    exact_mod_cast Nat.sum_range_choose j
  by_cases hi : mx_pw hh A0 bb W v ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * mx_pw hh A0 bb W v
  · rw [if_pos hi, mul_one]
    have hc : ‖x‖ ≤ 2 * mx_pw hh A0 bb W v := hi.2
    have hfb : ∀ i : ℕ, i ≤ 2 → ‖iteratedFDeriv ℝ i
        (fun v' => deriv mx_h (‖x‖ ^ 2 * mx_q hh A0 bb W v')) v‖ ≤
        2 * |Kd| * (max 1 (4 * |K|)) ^ 2 * √(mx_c W v) ^ i := by
      intro i hi2
      have hch := mx_comp_bound (g := deriv mx_h) (F := fun v' => ‖x‖ ^ 2 * mx_q hh A0 bb W v')
        (Kg := Kd) (A := 4 * |K|) (a := W) hdh hF hW hKd v
        (fun j hj1 hj3 => mx_F_deriv_bound hW hh0 hA hb hK0 hqS hc j hj1 hj3) i (by omega)
      have hs2 : 0 < √(W ^ 2 + ‖v‖ ^ 2) ^ i := pow_pos hs i
      have hbnd : (i.factorial : ℝ) * Kd * (max 1 (4 * |K|)) ^ i ≤
          2 * |Kd| * (max 1 (4 * |K|)) ^ 2 := by
        have hf2 : (i.factorial : ℝ) ≤ 2 := by
          interval_cases i <;> norm_num [Nat.factorial]
        have hDi : (max 1 (4 * |K|)) ^ i ≤ (max 1 (4 * |K|)) ^ 2 := pow_le_pow_right₀ hD1 hi2
        have step1 : (i.factorial : ℝ) * Kd ≤ 2 * |Kd| :=
          mul_le_mul hf2 (le_abs_self Kd) hKd0 (by norm_num)
        exact mul_le_mul step1 hDi (by positivity) (by positivity)
      rw [hsq, inv_pow]
      have hne := hs2.ne'
      calc ‖iteratedFDeriv ℝ i (fun v' => deriv mx_h (‖x‖ ^ 2 * mx_q hh A0 bb W v')) v‖
          = (‖iteratedFDeriv ℝ i (fun v' => deriv mx_h (‖x‖ ^ 2 * mx_q hh A0 bb W v')) v‖ *
              √(W ^ 2 + ‖v‖ ^ 2) ^ i) / √(W ^ 2 + ‖v‖ ^ 2) ^ i := by field_simp
        _ ≤ ((i.factorial : ℝ) * Kd * (max 1 (4 * |K|)) ^ i) / √(W ^ 2 + ‖v‖ ^ 2) ^ i :=
            div_le_div_of_nonneg_right hch hs2.le
        _ ≤ (2 * |Kd| * (max 1 (4 * |K|)) ^ 2) / √(W ^ 2 + ‖v‖ ^ 2) ^ i :=
            div_le_div_of_nonneg_right hbnd hs2.le
        _ = 2 * |Kd| * (max 1 (4 * |K|)) ^ 2 * (√(W ^ 2 + ‖v‖ ^ 2) ^ i)⁻¹ := div_eq_mul_inv _ _
    have hG : ContDiff ℝ (⊤ : ℕ∞) (fun v' => deriv mx_h (‖x‖ ^ 2 * mx_q hh A0 bb W v') *
        mx_q hh A0 bb W v') := hfc.mul hqS.2.1
    have hq0 : 0 ≤ mx_q hh A0 bb W v := by
      unfold mx_q
      exact Real.rpow_nonneg hp.le _
    have hGv : ∀ j : ℕ, j ≤ 2 → ‖iteratedFDeriv ℝ j (fun v' => deriv mx_h (‖x‖ ^ 2 * mx_q hh A0 bb W v') *
        mx_q hh A0 bb W v') v‖ ≤
        4 * (2 * |Kd| * (max 1 (4 * |K|)) ^ 2 * K * mx_q hh A0 bb W v * √(mx_c W v) ^ j) := by
      intro j hj
      have hL := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) hfc hqS.2.1 v (n := j) (by exact_mod_cast le_top)
      have hterm : ∀ i ∈ Finset.range (j + 1),
          (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun v' => deriv mx_h (‖x‖ ^ 2 * mx_q hh A0 bb W v')) v‖ *
            ‖iteratedFDeriv ℝ (j - i) (mx_q hh A0 bb W) v‖ ≤
          (j.choose i : ℝ) * (2 * |Kd| * (max 1 (4 * |K|)) ^ 2 * K * mx_q hh A0 bb W v * √(mx_c W v) ^ j) := by
        intro i hi
        have hi' : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have h1 := hfb i (by omega)
        have h2 := hjq (j - i) (by omega)
        have hpow : √(mx_c W v) ^ i * √(mx_c W v) ^ (j - i) = √(mx_c W v) ^ j := by
          rw [← pow_add, Nat.add_sub_cancel' hi']
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        calc _ ≤ (2 * |Kd| * (max 1 (4 * |K|)) ^ 2 * √(mx_c W v) ^ i) *
              (K * mx_q hh A0 bb W v * √(mx_c W v) ^ (j - i)) :=
              mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ = _ := by rw [← hpow]; ring
      calc _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (fun v' => deriv mx_h (‖x‖ ^ 2 * mx_q hh A0 bb W v')) v‖ *
            ‖iteratedFDeriv ℝ (j - i) (mx_q hh A0 bb W) v‖ := hL
        _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
            (2 * |Kd| * (max 1 (4 * |K|)) ^ 2 * K * mx_q hh A0 bb W v * √(mx_c W v) ^ j) :=
            Finset.sum_le_sum hterm
        _ = 2 ^ j * (2 * |Kd| * (max 1 (4 * |K|)) ^ 2 * K * mx_q hh A0 bb W v * √(mx_c W v) ^ j) := by
            rw [← Finset.sum_mul, hC2j j]
        _ ≤ 4 * (2 * |Kd| * (max 1 (4 * |K|)) ^ 2 * K * mx_q hh A0 bb W v * √(mx_c W v) ^ j) := by
            have h2j : (2 : ℝ) ^ j ≤ 4 := by
              interval_cases j <;> norm_num
            apply mul_le_mul_of_nonneg_right h2j
            have : 0 ≤ K := hK0
            positivity
    have hfun : (fun v' => fderiv ℝ (fun x' => mx_om hh A0 bb W x' v') x y) =
        fun v' => (2 * inner ℝ x y) * (deriv mx_h (‖x‖ ^ 2 * mx_q hh A0 bb W v') * mx_q hh A0 bb W v') := by
      funext v'
      rw [mx_om_fderiv_x]
      ring
    have hsmul : (fun v' => (2 * inner ℝ x y) * (deriv mx_h (‖x‖ ^ 2 * mx_q hh A0 bb W v') *
        mx_q hh A0 bb W v')) = (2 * inner ℝ x y) • (fun v' => deriv mx_h (‖x‖ ^ 2 * mx_q hh A0 bb W v') *
        mx_q hh A0 bb W v') := rfl
    rw [hfun, hsmul, iteratedFDeriv_const_smul_apply (mx_contDiffAt_nat hG m v), norm_smul]
    have hn : ‖(2 : ℝ) * inner ℝ x y‖ ≤ 2 * (‖x‖ * ‖y‖) := by
      rw [Real.norm_eq_abs, abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x y) (by norm_num)
    have hqx : mx_q hh A0 bb W v * ‖x‖ ≤ 2 / mx_pw hh A0 bb W v := by
      unfold mx_q
      rw [mx_q_eq hp, inv_mul_eq_div, div_le_div_iff₀ (by positivity) hp]
      nlinarith [hi.2]
    have hmain : ‖(2 : ℝ) * inner ℝ x y‖ * ‖iteratedFDeriv ℝ m (fun v' => deriv mx_h (‖x‖ ^ 2 * mx_q hh A0 bb W v') *
        mx_q hh A0 bb W v') v‖ ≤
        16 * (2 * |Kd| * (max 1 (4 * |K|)) ^ 2) * K * ‖y‖ / mx_pw hh A0 bb W v * √(mx_c W v) ^ m := by
      calc _ ≤ (2 * (‖x‖ * ‖y‖)) *
            (4 * (2 * |Kd| * (max 1 (4 * |K|)) ^ 2 * K * mx_q hh A0 bb W v * √(mx_c W v) ^ m)) :=
            mul_le_mul hn (hGv m hm) (norm_nonneg _) (by positivity)
        _ = (8 * (2 * |Kd| * (max 1 (4 * |K|)) ^ 2) * K * ‖y‖ * √(mx_c W v) ^ m) *
            (mx_q hh A0 bb W v * ‖x‖) := by ring
        _ ≤ (8 * (2 * |Kd| * (max 1 (4 * |K|)) ^ 2) * K * ‖y‖ * √(mx_c W v) ^ m) *
            (2 / mx_pw hh A0 bb W v) := mul_le_mul_of_nonneg_left hqx (by positivity)
        _ = 16 * (2 * |Kd| * (max 1 (4 * |K|)) ^ 2) * K * ‖y‖ / mx_pw hh A0 bb W v * √(mx_c W v) ^ m := by
            ring
    have hCK : 16 * (2 * |Kd| * (max 1 (4 * |K|)) ^ 2) * K ≤
        16 * (2 * |Kd| * (max 1 (4 * |K|)) ^ 2) * |K| :=
      mul_le_mul_of_nonneg_left (le_abs_self K) (by positivity)
    have hfin : 16 * (2 * |Kd| * (max 1 (4 * |K|)) ^ 2) * K * ‖y‖ / mx_pw hh A0 bb W v * √(mx_c W v) ^ m
        ≤ 16 * (2 * |Kd| * (max 1 (4 * |K|)) ^ 2) * |K| * ‖y‖ / mx_pw hh A0 bb W v * √(mx_c W v) ^ m := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply div_le_div_of_nonneg_right _ hp.le
      exact mul_le_mul_of_nonneg_right hCK (norm_nonneg y)
    exact le_trans hmain hfin
  · rw [if_neg hi, mul_zero]
    have hcase : ‖x‖ ^ 2 * mx_q hh A0 bb W v < 1 ∨ 4 < ‖x‖ ^ 2 * mx_q hh A0 bb W v := by
      by_cases h1 : ‖x‖ < mx_pw hh A0 bb W v
      · exact Or.inl (mx_q_sq_lt hh0 hA hb hW x v h1)
      · exact Or.inr (mx_q_sq_gt hh0 hA hb hW x v
          (by by_contra h; exact hi ⟨not_lt.1 h1, not_lt.1 h⟩))
    have hzero_near : (fun v' => fderiv ℝ (fun x' => mx_om hh A0 bb W x' v') x y) =ᶠ[𝓝 v]
        fun _ => (0 : ℝ) := by
      rcases hcase with h | h
      · filter_upwards [hcont.eventually_lt continuousAt_const h] with v' hv'
        rw [mx_om_fderiv_x, mx_deriv_zero_of (Or.inl hv'), zero_mul]
      · filter_upwards [continuousAt_const.eventually_lt hcont h] with v' hv'
        rw [mx_om_fderiv_x, mx_deriv_zero_of (Or.inr hv'), zero_mul]
    rcases Nat.eq_zero_or_pos m with rfl | hm1
    · rw [norm_iteratedFDeriv_zero]
      have h0 : fderiv ℝ (fun x' => mx_om hh A0 bb W x' v) x y = 0 := hzero_near.eq_of_nhds
      rw [h0]
      simp
    · rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hzero_near m).eq_of_nhds,
        iteratedFDeriv_const_of_ne (by omega)]
      simp

end ChaosF.Proofs
