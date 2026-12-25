module

public import RieszChaos.ProofsB.N2Deriv.N2DerivFlow

/-!
# N2: the velocity-derivative row `L¹` bound of `A`

Derivative bounds for the raw and centred annular kernels and the main
`L² B^d` row bound for `∂_v A`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators

namespace RieszChaos.N2

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

/-! ## Weighted local Lipschitz bounds of the raw kernel -/

lemma rawKernelFun_local_lipschitz {α B c nu d : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (hB : 0 < B) (hc : 0 < c) (hnu : 0 < nu) (hcB : c ≤ B)
    (hα : 0 < α) (hd0 : 0 ≤ d) (hdα : α ≤ 2 - d)
    {Cχ : ℝ} (hCχ0 : 0 ≤ Cχ) (hCχ : ∀ r : ℝ, 0 < r → |deriv χ r| ≤ Cχ)
    {Y W : Pos} (hYc : c / 2 ≤ ‖Y‖) (hY2B : ‖Y‖ ≤ 2 * B) (hY1 : ‖Y‖ ≤ 1 / 2) :
    ∀ Y' W', ‖Y' - Y‖ ≤ c / 16 → ‖W' - W‖ ≤ nu / 4 →
      ‖rawKernelFun α χ B c nu (Y', W') - rawKernelFun α χ B c nu (Y, W)‖ ≤
        (4 * (2 + α) + 6 * Cχ) * ‖Y‖ ^ (-(3 - d)) * ‖Y' - Y‖ +
        (Cχ * ‖Y‖ ^ (-(2 - d)) * (if ‖W‖ ≤ 3 * nu then nu⁻¹ else 0)) * ‖W' - W‖ := by
  have hYpos : 0 < ‖Y‖ := by linarith
  have hballY : ∀ Y' : Pos, ‖Y' - Y‖ ≤ c / 16 → Y' ∈ Metric.ball Y (‖Y‖ / 4) := by
    intro Y' hY'
    have hc4 : c / 16 ≤ ‖Y‖ / 8 := by linarith
    have hY4 : ‖Y‖ / 8 ≤ ‖Y‖ / 4 := by linarith
    rw [Metric.mem_ball, dist_eq_norm]
    linarith
  -- sfun and vfun
  set sfun : Pos → ℝ := fun Y : Pos => χ (‖Y‖ / B) - χ (‖Y‖ / c) with hsfun
  set vfun : Pos → ℝ := fun W : Pos => 1 - χ (‖W‖ / nu) with hvfun
  have hs_abs : ∀ Y' : Pos, |sfun Y'| ≤ 1 := by
    intro Y'
    have hge : 0 ≤ χ (‖Y'‖ / B) - χ (‖Y'‖ / c) := cutFactor_mono_sub hχ hB hc hcB Y'
    have hle : χ (‖Y'‖ / B) - χ (‖Y'‖ / c) ≤ 1 := by
      have h1 : χ (‖Y'‖ / B) ≤ 1 := hχ.le_one (div_nonneg (norm_nonneg _) hB.le)
      have h2 : 0 ≤ χ (‖Y'‖ / c) := hχ.nonneg (div_nonneg (norm_nonneg _) hc.le)
      linarith
    rw [hsfun]
    exact (abs_le.mpr ⟨by linarith, hle⟩)
  have hv_abs : ∀ W' : Pos, |vfun W'| ≤ 1 := by
    intro W'
    have h1 : χ (‖W'‖ / nu) ≤ 1 := hχ.le_one (div_nonneg (norm_nonneg _) hnu.le)
    have h2 : 0 ≤ χ (‖W'‖ / nu) := hχ.nonneg (div_nonneg (norm_nonneg _) hnu.le)
    rw [hvfun]
    exact (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hs_lip : ∀ Y' : Pos, ‖Y' - Y‖ ≤ c / 16 →
      |sfun Y' - sfun Y| ≤ (6 * Cχ / ‖Y‖) * ‖Y' - Y‖ := by
    intro Y' hY'
    have hB' : |χ (‖Y'‖ / B) - χ (‖Y‖ / B)| ≤ (Cχ / B) * ‖Y' - Y‖ :=
      cut_norm_lipschitz hχ hCχ0 hCχ hB Y' Y
    have hBle : Cχ / B ≤ 2 * Cχ / ‖Y‖ := by
      rw [div_le_div_iff₀ hB hYpos]
      nlinarith [hCχ0, hY2B]
    have hc' : |χ (‖Y'‖ / c) - χ (‖Y‖ / c)| ≤ (4 * Cχ / ‖Y‖) * ‖Y' - Y‖ := by
      by_cases hbig : 2 * c + c / 16 < ‖Y‖
      · have hYzero : χ (‖Y'‖ / c) = 0 := by
          refine hχ.eq_zero _ ?_
          rw [le_div_iff₀ hc]
          have hlow : ‖Y‖ - c / 16 ≤ ‖Y'‖ := by
            have habs := abs_le.mp (abs_norm_sub_norm_le Y' Y)
            linarith [habs.1]
          linarith
        have hYzero0 : χ (‖Y‖ / c) = 0 := by
          refine hχ.eq_zero _ ?_
          rw [le_div_iff₀ hc]
          linarith
        rw [hYzero, hYzero0, sub_self, abs_zero]
        positivity
      · have hc' := cut_norm_lipschitz hχ hCχ0 hCχ hc Y' Y
        have hY4c : ‖Y‖ ≤ 4 * c := by linarith
        have hcle : Cχ / c ≤ 4 * Cχ / ‖Y‖ := by
          rw [div_le_div_iff₀ hc hYpos]
          nlinarith [hCχ0, hY4c]
        calc |χ (‖Y'‖ / c) - χ (‖Y‖ / c)|
            ≤ (Cχ / c) * ‖Y' - Y‖ := hc'
          _ ≤ (4 * Cχ / ‖Y‖) * ‖Y' - Y‖ := by gcongr
    have htri : |sfun Y' - sfun Y| ≤
        |χ (‖Y'‖ / B) - χ (‖Y‖ / B)| + |χ (‖Y'‖ / c) - χ (‖Y‖ / c)| := by
      rw [hsfun]
      calc |(χ (‖Y'‖ / B) - χ (‖Y'‖ / c)) - (χ (‖Y‖ / B) - χ (‖Y‖ / c))|
          = |(χ (‖Y'‖ / B) - χ (‖Y‖ / B)) -
              (χ (‖Y'‖ / c) - χ (‖Y‖ / c))| := by congr 1; ring
        _ ≤ |χ (‖Y'‖ / B) - χ (‖Y‖ / B)| +
              |χ (‖Y'‖ / c) - χ (‖Y‖ / c)| := abs_sub _ _
    calc |sfun Y' - sfun Y|
        ≤ |χ (‖Y'‖ / B) - χ (‖Y‖ / B)| + |χ (‖Y'‖ / c) - χ (‖Y‖ / c)| := htri
      _ ≤ (Cχ / B) * ‖Y' - Y‖ + (4 * Cχ / ‖Y‖) * ‖Y' - Y‖ := add_le_add hB' hc'
      _ ≤ (2 * Cχ / ‖Y‖) * ‖Y' - Y‖ + (4 * Cχ / ‖Y‖) * ‖Y' - Y‖ := by
          exact add_le_add (mul_le_mul_of_nonneg_right hBle (norm_nonneg _)) (le_rfl)
      _ = (6 * Cχ / ‖Y‖) * ‖Y' - Y‖ := by ring
  have hv_lip : ∀ W' : Pos, ‖W' - W‖ ≤ nu / 4 →
      |vfun W' - vfun W| ≤ (if ‖W‖ ≤ 3 * nu then Cχ / nu else 0) * ‖W' - W‖ := by
    intro W' hW'
    by_cases hW3 : ‖W‖ ≤ 3 * nu
    · rw [if_pos hW3]
      have h1 : |χ (‖W'‖ / nu) - χ (‖W‖ / nu)| ≤ (Cχ / nu) * ‖W' - W‖ :=
        cut_norm_lipschitz hχ hCχ0 hCχ hnu W' W
      have hEq : vfun W' - vfun W = -(χ (‖W'‖ / nu) - χ (‖W‖ / nu)) := by
        rw [hvfun]; ring
      rw [hEq, abs_neg]
      exact h1
    · rw [if_neg hW3]
      have hWgt : 3 * nu < ‖W‖ := lt_of_not_ge hW3
      have hW'gt : 2 * nu < ‖W'‖ := by
        have habs := abs_le.mp (abs_norm_sub_norm_le W' W)
        have hlow : ‖W‖ - ‖W'‖ ≤ ‖W' - W‖ := by linarith [habs.1]
        linarith
      have hv' : χ (‖W'‖ / nu) = 0 := by
        refine hχ.eq_zero _ ?_
        rw [le_div_iff₀ hnu]
        linarith
      have hv0 : χ (‖W‖ / nu) = 0 := by
        refine hχ.eq_zero _ ?_
        rw [le_div_iff₀ hnu]
        linarith
      simp [hvfun, hv', hv0]
  intro Y' W' hY' hW'
  have hYm := hballY Y' hY'
  have hKdef := rieszKernel_ball_bound (hα := hα) (hd0 := hd0) (hdα := hdα) hYpos hY1
  have hKdiff := (hKdef Y' hYm).2
  have hKY : ‖rieszKernel α Y‖ ≤ ‖Y‖ ^ (-(2 - d)) := by
    rw [norm_rieszKernel α (by intro h0; rw [h0, norm_zero] at hYpos; exact hYpos.ne' rfl)]
    exact Real.rpow_le_rpow_of_exponent_ge hYpos (le_trans hY1 (by norm_num)) (by linarith)
  have hdecomp : rawKernelFun α χ B c nu (Y', W') - rawKernelFun α χ B c nu (Y, W) =
      (sfun Y' * vfun W') • (rieszKernel α Y' - rieszKernel α Y) +
      (sfun Y' * vfun W' - sfun Y * vfun W) • rieszKernel α Y := by
    unfold rawKernelFun cutFactor
    rw [show sfun Y' = χ (‖Y'‖ / B) - χ (‖Y'‖ / c) from rfl,
      show sfun Y = χ (‖Y‖ / B) - χ (‖Y‖ / c) from rfl,
      show vfun W' = 1 - χ (‖W'‖ / nu) from rfl,
      show vfun W = 1 - χ (‖W‖ / nu) from rfl]
    rw [smul_sub, sub_smul]
    abel
  rw [hdecomp]
  have h1 : ‖(sfun Y' * vfun W') • (rieszKernel α Y' - rieszKernel α Y)‖
      ≤ 4 * (2 + α) * ‖Y‖ ^ (-(3 - d)) * ‖Y' - Y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    have habs : |sfun Y'| * |vfun W'| ≤ 1 := by
      have := hs_abs Y'; have := hv_abs W'
      nlinarith [abs_nonneg (sfun Y'), abs_nonneg (vfun W')]
    calc |sfun Y'| * |vfun W'| * ‖rieszKernel α Y' - rieszKernel α Y‖
        ≤ 1 * (4 * (2 + α) * ‖Y‖ ^ (-(3 - d)) * ‖Y' - Y‖) := by
          gcongr
      _ = 4 * (2 + α) * ‖Y‖ ^ (-(3 - d)) * ‖Y' - Y‖ := by ring
  have h2 : ‖(sfun Y' * vfun W' - sfun Y * vfun W) • rieszKernel α Y‖
      ≤ (6 * Cχ * ‖Y‖ ^ (-(3 - d))) * ‖Y' - Y‖ +
        (Cχ * ‖Y‖ ^ (-(2 - d)) * (if ‖W‖ ≤ 3 * nu then nu⁻¹ else 0)) * ‖W' - W‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hsplit : sfun Y' * vfun W' - sfun Y * vfun W =
        (sfun Y' - sfun Y) * vfun W' + sfun Y * (vfun W' - vfun W) := by ring
    rw [hsplit]
    have habs1 : |(sfun Y' - sfun Y) * vfun W'| ≤ |sfun Y' - sfun Y| := by
      rw [abs_mul]; nlinarith [abs_nonneg (sfun Y' - sfun Y), hv_abs W']
    have habs2 : |sfun Y * (vfun W' - vfun W)| ≤ |vfun W' - vfun W| := by
      rw [abs_mul]; nlinarith [abs_nonneg (vfun W' - vfun W), hs_abs Y]
    have hsum : |(sfun Y' - sfun Y) * vfun W' + sfun Y * (vfun W' - vfun W)|
        ≤ |sfun Y' - sfun Y| + |vfun W' - vfun W| := by
      calc _ ≤ |(sfun Y' - sfun Y) * vfun W'| + |sfun Y * (vfun W' - vfun W)| := abs_add_le _ _
        _ ≤ |sfun Y' - sfun Y| + |vfun W' - vfun W| := add_le_add habs1 habs2
    have hsum2 : |(sfun Y' - sfun Y) * vfun W' + sfun Y * (vfun W' - vfun W)| *
        ‖rieszKernel α Y‖
        ≤ (|sfun Y' - sfun Y| + |vfun W' - vfun W|) * ‖Y‖ ^ (-(2 - d)) := by
      exact mul_le_mul hsum hKY (norm_nonneg _) (by positivity)
    have hslt := hs_lip Y' hY'
    have hvlt := hv_lip W' hW'
    calc |(sfun Y' - sfun Y) * vfun W' + sfun Y * (vfun W' - vfun W)| *
          ‖rieszKernel α Y‖
        ≤ (|sfun Y' - sfun Y| + |vfun W' - vfun W|) * ‖Y‖ ^ (-(2 - d)) := hsum2
      _ ≤ ((6 * Cχ / ‖Y‖) * ‖Y' - Y‖ +
            (if ‖W‖ ≤ 3 * nu then Cχ / nu else 0) * ‖W' - W‖) * ‖Y‖ ^ (-(2 - d)) := by
          gcongr
      _ = (6 * Cχ * ‖Y‖ ^ (-(3 - d))) * ‖Y' - Y‖ +
          (Cχ * ‖Y‖ ^ (-(2 - d)) * (if ‖W‖ ≤ 3 * nu then nu⁻¹ else 0)) * ‖W' - W‖ := by
          have hpow : (1 / ‖Y‖) * ‖Y‖ ^ (-(2 - d)) = ‖Y‖ ^ (-(3 - d)) := by
            rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hYpos]
            congr 1
            ring
          have hpow2 : (‖Y‖ ^ (-(2 - d))) * (if ‖W‖ ≤ 3 * nu then Cχ / nu else 0) =
              Cχ * ‖Y‖ ^ (-(2 - d)) * (if ‖W‖ ≤ 3 * nu then nu⁻¹ else 0) := by
            split_ifs <;> ring
          have hEq : ((6 * Cχ / ‖Y‖) * ‖Y' - Y‖ +
                (if ‖W‖ ≤ 3 * nu then Cχ / nu else 0) * ‖W' - W‖) * ‖Y‖ ^ (-(2 - d)) =
              (6 * Cχ * ((1 / ‖Y‖) * ‖Y‖ ^ (-(2 - d)))) * ‖Y' - Y‖ +
                (‖Y‖ ^ (-(2 - d)) * (if ‖W‖ ≤ 3 * nu then Cχ / nu else 0)) * ‖W' - W‖ := by
            ring
          rw [hEq, hpow]
          rw [hpow2]
  calc ‖(sfun Y' * vfun W') • (rieszKernel α Y' - rieszKernel α Y) +
        (sfun Y' * vfun W' - sfun Y * vfun W) • rieszKernel α Y‖
      ≤ ‖(sfun Y' * vfun W') • (rieszKernel α Y' - rieszKernel α Y)‖ +
        ‖(sfun Y' * vfun W' - sfun Y * vfun W) • rieszKernel α Y‖ := norm_add_le _ _
    _ ≤ 4 * (2 + α) * ‖Y‖ ^ (-(3 - d)) * ‖Y' - Y‖ +
        ((6 * Cχ * ‖Y‖ ^ (-(3 - d))) * ‖Y' - Y‖ +
          (Cχ * ‖Y‖ ^ (-(2 - d)) * (if ‖W‖ ≤ 3 * nu then nu⁻¹ else 0)) * ‖W' - W‖) :=
        add_le_add h1 h2
    _ = (4 * (2 + α) + 6 * Cχ) * ‖Y‖ ^ (-(3 - d)) * ‖Y' - Y‖ +
        (Cχ * ‖Y‖ ^ (-(2 - d)) * (if ‖W‖ ≤ 3 * nu then nu⁻¹ else 0)) * ‖W' - W‖ := by ring

noncomputable def rawKernelVelFirst (α : ℝ) (χ : ℝ → ℝ) (B c ν : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (r s : ℝ) (z w : Phase) : Pos →L[ℝ] Pos :=
  fderiv ℝ (fun v : Pos => rawKernel α χ B c ν Φ r s (position z, v) w) (velocity z)

lemma fderiv_slice_rawKernel_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {α B c ν d A Bv : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (hB : 0 < B) (hc : 0 < c) (hnu : 0 < ν) (hcB : c ≤ B)
    (hα : 0 < α) (hd0 : 0 ≤ d) (hdα : α ≤ 2 - d) (h2B : 2 * B ≤ 1 / 2)
    {Cχ : ℝ} (hCχ0 : 0 ≤ Cχ) (hCχ : ∀ r : ℝ, 0 < r → |deriv χ r| ≤ Cχ)
    (hA0 : 0 ≤ A) (hBv0 : 0 ≤ Bv)
    (Y W : Pos) {v₀ : H} {φ : H → Pos × Pos}
    (hφ : ∀ v : H, ‖(φ v).1 - Y‖ ≤ A * ‖v - v₀‖ ∧ ‖(φ v).2 - W‖ ≤ Bv * ‖v - v₀‖) :
    ‖fderiv ℝ (fun v : H => rawKernelFun α χ B c ν (φ v)) v₀‖ ≤
      if ‖Y‖ < c / 2 ∨ 2 * B < ‖Y‖ then 0 else
        (4 * (2 + α) + 6 * Cχ) * A * ‖Y‖ ^ (-(3 - d)) +
        Cχ * Bv * ν⁻¹ * ‖Y‖ ^ (-(2 - d)) * (if ‖W‖ ≤ 3 * ν then (1 : ℝ) else 0) := by
  by_cases hout : ‖Y‖ < c / 2 ∨ 2 * B < ‖Y‖
  · rw [if_pos hout]
    -- local constancy of the raw kernel near Y, hence zero derivative
    have hzero : ∀ᶠ v in 𝓝 v₀, rawKernelFun α χ B c ν (φ v) = 0 := by
      rcases hout with hlt | hgt
      · have hpos : 0 < A + 1 := by linarith
        have hball : Metric.ball v₀ (c / (4 * (A + 1))) ∈ 𝓝 v₀ :=
          Metric.ball_mem_nhds _ (by positivity)
        filter_upwards [hball] with v hv
        have hd : ‖v - v₀‖ < c / (4 * (A + 1)) := by
          simpa [Metric.mem_ball, dist_eq_norm] using hv
        have h1 := (hφ v).1
        have h2 : A * ‖v - v₀‖ ≤ (A / (A + 1)) * (c / 4) := by
          have hle : A ≤ A + 1 := by linarith
          calc A * ‖v - v₀‖ ≤ A * (c / (4 * (A + 1))) :=
                mul_le_mul_of_nonneg_left hd.le hA0
            _ = A / (A + 1) * (c / 4) := by field_simp [hpos.ne']
        have h3 : A / (A + 1) ≤ 1 := by
          rw [div_le_one hpos]; linarith
        have hY' : ‖(φ v).1‖ < c := by
          have hle : ‖(φ v).1‖ ≤ ‖Y‖ + ‖(φ v).1 - Y‖ := by
            calc ‖(φ v).1‖ = ‖((φ v).1 - Y) + Y‖ := by rw [sub_add_cancel]
              _ ≤ ‖(φ v).1 - Y‖ + ‖Y‖ := norm_add_le _ _
              _ = ‖Y‖ + ‖(φ v).1 - Y‖ := by ring
          nlinarith
        exact rawKernelFun_eq_zero_of_norm_lt hχ hB hc hcB hY'
      · have hpos : 0 < A + 1 := by linarith
        have hball : Metric.ball v₀ ((‖Y‖ - 2 * B) / (2 * (A + 1))) ∈ 𝓝 v₀ :=
          Metric.ball_mem_nhds _ (by positivity)
        filter_upwards [hball] with v hv
        have hd : ‖v - v₀‖ < (‖Y‖ - 2 * B) / (2 * (A + 1)) := by
          simpa [Metric.mem_ball, dist_eq_norm] using hv
        have h1 := (hφ v).1
        have h2 : A * ‖v - v₀‖ ≤ (A / (A + 1)) * ((‖Y‖ - 2 * B) / 2) := by
          calc A * ‖v - v₀‖ ≤ A * ((‖Y‖ - 2 * B) / (2 * (A + 1))) :=
                mul_le_mul_of_nonneg_left hd.le hA0
            _ = A / (A + 1) * ((‖Y‖ - 2 * B) / 2) := by field_simp [hpos.ne']
        have h3 : A / (A + 1) ≤ 1 := by
          rw [div_le_one hpos]; linarith
        have hgt' : 2 * B < ‖(φ v).1‖ := by
          have hlow : ‖Y‖ - ‖(φ v).1‖ ≤ ‖(φ v).1 - Y‖ := by
            have habs := abs_le.mp (abs_norm_sub_norm_le (φ v).1 Y)
            linarith [habs.1]
          nlinarith
        exact rawKernelFun_eq_zero_of_twoB'_le hχ hB hc hnu hcB hgt'.le
    have hconst : HasFDerivAt (fun _ : H => (0 : Pos)) (0 : H →L[ℝ] Pos) v₀ :=
      hasFDerivAt_const (0 : Pos) v₀
    have hd0' : HasFDerivAt (fun v : H => rawKernelFun α χ B c ν (φ v))
        (0 : H →L[ℝ] Pos) v₀ := hconst.congr_of_eventuallyEq hzero
    rw [hd0'.fderiv]
    simp
  · rw [if_neg hout]
    push_neg at hout
    obtain ⟨hYc, hY2B⟩ := hout
    have hYpos : 0 < ‖Y‖ := by linarith
    have hY1 : ‖Y‖ ≤ 1 / 2 := le_trans hY2B h2B
    have hposA : 0 < A + 1 := by linarith
    have hposB : 0 < Bv + 1 := by linarith
    set δ : ℝ := min (c / (16 * (A + 1))) (ν / (4 * (Bv + 1))) with hδ
    have hδpos : 0 < δ := lt_min (by positivity) (by positivity)
    have hlip : ∀ᶠ v in 𝓝 v₀,
        ‖rawKernelFun α χ B c ν (φ v) - rawKernelFun α χ B c ν (φ v₀)‖ ≤
          ((4 * (2 + α) + 6 * Cχ) * A * ‖Y‖ ^ (-(3 - d)) +
            Cχ * Bv * ν⁻¹ * ‖Y‖ ^ (-(2 - d)) *
              (if ‖W‖ ≤ 3 * ν then (1 : ℝ) else 0)) * ‖v - v₀‖ := by
      have hball : Metric.ball v₀ δ ∈ 𝓝 v₀ := Metric.ball_mem_nhds _ hδpos
      filter_upwards [hball] with v hv
      have hd : ‖v - v₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hv
      have hY' : ‖(φ v).1 - Y‖ ≤ c / 16 := by
        have hle := (hφ v).1
        have h1 : A * ‖v - v₀‖ ≤ A * δ := mul_le_mul_of_nonneg_left hd.le hA0
        have hδ1 : δ ≤ c / (16 * (A + 1)) := min_le_left _ _
        have h2 : A * δ ≤ A * (c / (16 * (A + 1))) := mul_le_mul_of_nonneg_left hδ1 hA0
        have h3 : A * (c / (16 * (A + 1))) = (A / (A + 1)) * (c / 16) := by
          field_simp [hposA.ne']
        have h4 : A / (A + 1) ≤ 1 := by rw [div_le_one hposA]; linarith
        nlinarith
      have hW' : ‖(φ v).2 - W‖ ≤ ν / 4 := by
        have hle := (hφ v).2
        have hδ2 : δ ≤ ν / (4 * (Bv + 1)) := min_le_right _ _
        have h2 : Bv * δ ≤ Bv * (ν / (4 * (Bv + 1))) := mul_le_mul_of_nonneg_left hδ2 hBv0
        have h3 : Bv * (ν / (4 * (Bv + 1))) = (Bv / (Bv + 1)) * (ν / 4) := by
          field_simp [hposB.ne']
        have h4 : Bv / (Bv + 1) ≤ 1 := by rw [div_le_one hposB]; linarith
        nlinarith [mul_le_mul_of_nonneg_left hd.le hBv0]
      have hbase0 : φ v₀ = (Y, W) := by
        refine Prod.ext ?_ ?_
        · have := (hφ v₀).1
          simp only [sub_self, norm_zero, mul_zero] at this
          exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
        · have := (hφ v₀).2
          simp only [sub_self, norm_zero, mul_zero] at this
          exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
      have hloc := rawKernelFun_local_lipschitz hχ hB hc hnu hcB hα hd0 hdα hCχ0 hCχ
        hYc hY2B hY1 (φ v).1 (φ v).2 hY' hW'
      rw [hbase0]
      change ‖rawKernelFun α χ B c ν ((φ v).1, (φ v).2) -
        rawKernelFun α χ B c ν (Y, W)‖ ≤ _
      refine hloc.trans ?_
      have hcoef : (4 * (2 + α) + 6 * Cχ) * ‖Y‖ ^ (-(3 - d)) * ‖(φ v).1 - Y‖ +
          (Cχ * ‖Y‖ ^ (-(2 - d)) * (if ‖W‖ ≤ 3 * ν then ν⁻¹ else 0)) * ‖(φ v).2 - W‖ ≤
          ((4 * (2 + α) + 6 * Cχ) * A * ‖Y‖ ^ (-(3 - d)) +
            Cχ * Bv * ν⁻¹ * ‖Y‖ ^ (-(2 - d)) *
              (if ‖W‖ ≤ 3 * ν then (1 : ℝ) else 0)) * ‖v - v₀‖ := by
        have hYpow0 : 0 ≤ ‖Y‖ ^ (-(3 - d)) := Real.rpow_nonneg hYpos.le _
        have hYpow20 : 0 ≤ ‖Y‖ ^ (-(2 - d)) := Real.rpow_nonneg hYpos.le _
        have h1 := mul_le_mul_of_nonneg_left (hφ v).1
          (by positivity : 0 ≤ (4 * (2 + α) + 6 * Cχ) * ‖Y‖ ^ (-(3 - d)))
        have h2 := (hφ v).2
        have h3 : (Cχ * ‖Y‖ ^ (-(2 - d)) * (if ‖W‖ ≤ 3 * ν then ν⁻¹ else 0)) *
            ‖(φ v).2 - W‖ ≤
            Cχ * Bv * ν⁻¹ * ‖Y‖ ^ (-(2 - d)) *
              (if ‖W‖ ≤ 3 * ν then (1 : ℝ) else 0) * ‖v - v₀‖ := by
          split_ifs with hW3
          · have := mul_le_mul_of_nonneg_left h2
              (by positivity : 0 ≤ Cχ * ‖Y‖ ^ (-(2 - d)) * ν⁻¹)
            calc (Cχ * ‖Y‖ ^ (-(2 - d)) * ν⁻¹) * ‖(φ v).2 - W‖
                ≤ (Cχ * ‖Y‖ ^ (-(2 - d)) * ν⁻¹) * (Bv * ‖v - v₀‖) := this
              _ = Cχ * Bv * ν⁻¹ * ‖Y‖ ^ (-(2 - d)) * 1 * ‖v - v₀‖ := by ring
          · simp
        calc (4 * (2 + α) + 6 * Cχ) * ‖Y‖ ^ (-(3 - d)) * ‖(φ v).1 - Y‖ +
              (Cχ * ‖Y‖ ^ (-(2 - d)) * (if ‖W‖ ≤ 3 * ν then ν⁻¹ else 0)) * ‖(φ v).2 - W‖
            ≤ (4 * (2 + α) + 6 * Cχ) * ‖Y‖ ^ (-(3 - d)) * (A * ‖v - v₀‖) +
              Cχ * Bv * ν⁻¹ * ‖Y‖ ^ (-(2 - d)) *
                (if ‖W‖ ≤ 3 * ν then (1 : ℝ) else 0) * ‖v - v₀‖ :=
              add_le_add h1 h3
          _ = ((4 * (2 + α) + 6 * Cχ) * A * ‖Y‖ ^ (-(3 - d)) +
                Cχ * Bv * ν⁻¹ * ‖Y‖ ^ (-(2 - d)) *
                  (if ‖W‖ ≤ 3 * ν then (1 : ℝ) else 0)) * ‖v - v₀‖ := by ring
      exact hcoef
    exact norm_fderiv_le_of_lip' (𝕜 := ℝ)
      (by positivity) hlip

lemma norm_rawKernelVelFirst_le {α B c ν d Ap Bv : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (hB : 0 < B) (hc : 0 < c) (hnu : 0 < ν) (hcB : c ≤ B)
    (hα : 0 < α) (hd0 : 0 ≤ d) (hdα : α ≤ 2 - d) (h2B : 2 * B ≤ 1 / 2)
    {Cχ : ℝ} (hCχ0 : 0 ≤ Cχ) (hCχ : ∀ r : ℝ, 0 < r → |deriv χ r| ≤ Cχ)
    (hAp0 : 0 ≤ Ap) (hBv0 : 0 ≤ Bv) (Φ : ℝ → ℝ → Phase → Phase) {r s : ℝ}
    (hposlip : ∀ (x v₁ v₂ : Pos),
      ‖position (Φ r s (x, v₁)) - position (Φ r s (x, v₂))‖ ≤ Ap * ‖v₁ - v₂‖)
    (hvellip : ∀ (x v₁ v₂ : Pos),
      ‖velocity (Φ r s (x, v₁)) - velocity (Φ r s (x, v₂))‖ ≤ Bv * ‖v₁ - v₂‖)
    (z w : Phase) :
    ‖rawKernelVelFirst α χ B c ν Φ r s z w‖ ≤
      if ‖relPos Φ r s z w‖ < c / 2 ∨ 2 * B < ‖relPos Φ r s z w‖ then 0 else
        (4 * (2 + α) + 6 * Cχ) * Ap * ‖relPos Φ r s z w‖ ^ (-(3 - d)) +
        Cχ * Bv * ν⁻¹ * ‖relPos Φ r s z w‖ ^ (-(2 - d)) *
          (if ‖relVel Φ r s z w‖ ≤ 3 * ν then (1 : ℝ) else 0) := by
  set Y : Pos := relPos Φ r s z w with hY
  set W : Pos := relVel Φ r s z w with hW
  let φ : Pos → Pos × Pos := fun v : Pos =>
    (relPos Φ r s (position z, v) w, relVel Φ r s (position z, v) w)
  have hz : ((position z, velocity z) : Phase) = z := by cases z <;> rfl
  have hφ : ∀ v : Pos, ‖(φ v).1 - Y‖ ≤ Ap * ‖v - velocity z‖ ∧
      ‖(φ v).2 - W‖ ≤ Bv * ‖v - velocity z‖ := by
    intro v
    constructor
    · have h := hposlip (position z) v (velocity z)
      have hEq : relPos Φ r s (position z, v) w - Y =
          position (Φ r s (position z, v)) - position (Φ r s (position z, velocity z)) := by
        rw [hY]; unfold relPos; rw [hz]; abel
      rw [hEq]
      simpa [hz] using h
    · have h := hvellip (position z) v (velocity z)
      have hEq : relVel Φ r s (position z, v) w - W =
          velocity (Φ r s (position z, v)) - velocity (Φ r s (position z, velocity z)) := by
        rw [hW]; unfold relVel; rw [hz]; abel
      rw [hEq]
      simpa [hz] using h
  have hdy : (fun v : Pos => rawKernel α χ B c ν Φ r s (position z, v) w) =
      fun v : Pos => rawKernelFun α χ B c ν (φ v) := by
    funext v
    exact rawKernel_eq_fun α χ B c ν Φ r s (position z, v) w
  have hmain := fderiv_slice_rawKernel_le (α := α) (B := B) (c := c) (ν := ν) (d := d)
    (A := Ap) (Bv := Bv) hχ hB hc hnu hcB hα hd0 hdα h2B hCχ0 hCχ hAp0 hBv0 Y W
    (v₀ := velocity z) (φ := φ) hφ
  simpa [rawKernelVelFirst, hdy] using hmain

end RieszChaos.N2
