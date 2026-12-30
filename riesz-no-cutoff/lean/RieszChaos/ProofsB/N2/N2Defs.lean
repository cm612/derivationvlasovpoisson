module

public import RieszChaos.Setting.Linearised
public import RieszChaos.ProofsB.ShellVisits
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# N2: definitions for the row and force-weighted bounds of `A`, `LU`, `∂_v A`

This file defines the raw annular shell force of TeX 1033–1038, its centring
in the second variable, the triangular and plain time integrals `A` and `LU`
of TeX 1044–1047, and their basic support and measurability properties.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.N2

open RieszChaos

/-! ## The annular force kernel and its centring -/

/-- Relative position at time `r` of the two independent characteristics
issued at time `s`. -/
noncomputable def relPos (Φ : ℝ → ℝ → Phase → Phase) (r s : ℝ) (z z' : Phase) : Pos :=
  position (Φ r s z) - position (Φ r s z')

/-- Relative velocity at time `r` of the two independent characteristics
issued at time `s`. -/
noncomputable def relVel (Φ : ℝ → ℝ → Phase → Phase) (r s : ℝ) (z z' : Phase) : Pos :=
  velocity (Φ r s z) - velocity (Φ r s z')

/-- The scalar cutoff factor
`(χ(|Y|/B) - χ(|Y|/c)) (1 - χ(|W|/ν))` of TeX 1035–1038. -/
noncomputable def cutFactor (χ : ℝ → ℝ) (B c nu : ℝ) (Y W : Pos) : ℝ :=
  (χ (‖Y‖ / B) - χ (‖Y‖ / c)) * (1 - χ (‖W‖ / nu))

/-- The raw annular force kernel `R_{ik}` of TeX 1033–1038. -/
noncomputable def rawKernel (α : ℝ) (χ : ℝ → ℝ) (B c nu : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (r s : ℝ) (z z' : Phase) : Pos :=
  cutFactor χ B c nu (relPos Φ r s z z') (relVel Φ r s z z') •
    rieszKernel α (relPos Φ r s z z')

/-- Centring of the raw annular kernel in the second variable with respect
to the time-`s` Vlasov marginal `f_s dz`. -/
noncomputable def centring (α : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ) (B c nu : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (r s : ℝ) (z : Phase) : Pos :=
  ∫ w : Phase, rawKernel α χ B c nu Φ r s z w ∂(vlasovMeasure f s)

/-- The annular force kernel centred in the second variable. -/
noncomputable def centredKernel (α : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ) (B c nu : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (r s : ℝ) (z z' : Phase) : Pos :=
  rawKernel α χ B c nu Φ r s z z' - centring α f χ B c nu Φ r s z

/-- The triangular time integral `A = ∫_0^L (1 - u/L) R_{ik}(u) du` of
TeX 1044–1045, with the characteristics issued at `s`. -/
noncomputable def n2A (α : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ) (B c nu L s : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (z z' : Phase) : Pos :=
  ∫ u in (0 : ℝ)..L, (1 - u / L) • centredKernel α f χ B c nu Φ (s + u) s z z'

/-- `L U = ∫_0^L R_{ik}(u) du`, the unnormalised version of `U` of
TeX 1045–1046. -/
noncomputable def n2LU (α : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ) (B c nu L s : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (z z' : Phase) : Pos :=
  ∫ u in (0 : ℝ)..L, centredKernel α f χ B c nu Φ (s + u) s z z'

/-! ## Elementary support and size facts for the cutoff factor -/

lemma cutFactor_eq_zero_of_le_c {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {B c nu : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hcB : c ≤ B) {Y W : Pos} (hY : ‖Y‖ ≤ c) :
    cutFactor χ B c nu Y W = 0 := by
  have h1 : χ (‖Y‖ / B) = 1 := by
    refine hχ.eq_one _ (by positivity) ?_
    rw [div_le_one hB]
    exact hY.trans hcB
  have h2 : χ (‖Y‖ / c) = 1 := by
    refine hχ.eq_one _ (by positivity) ?_
    rw [div_le_one hc]
    exact hY
  simp [cutFactor, h1, h2]

lemma cutFactor_eq_zero_of_twoB_le {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {B c nu : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hcB : c ≤ B) {Y W : Pos} (hY : 2 * B ≤ ‖Y‖) :
    cutFactor χ B c nu Y W = 0 := by
  have hBpos : 0 < B := hB
  have h1 : χ (‖Y‖ / B) = 0 := by
    refine hχ.eq_zero _ ?_
    rw [le_div_iff₀ hBpos]
    linarith
  have h2 : χ (‖Y‖ / c) = 0 := by
    refine hχ.eq_zero _ ?_
    rw [le_div_iff₀ hc]
    nlinarith [hY, hcB]
  simp [cutFactor, h1, h2]

lemma cutFactor_mono_sub {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {B c : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hcB : c ≤ B) (Y : Pos) :
    0 ≤ χ (‖Y‖ / B) - χ (‖Y‖ / c) := by
  have hYB : 0 ≤ ‖Y‖ / B := div_nonneg (norm_nonneg Y) hB.le
  have hle : ‖Y‖ / B ≤ ‖Y‖ / c := by
    gcongr
  have := hχ.mono hYB hle
  linarith

lemma cutFactor_nonneg {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {B c nu : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hnu : 0 < nu) (hcB : c ≤ B) (Y W : Pos) :
    0 ≤ cutFactor χ B c nu Y W := by
  have h1 : 0 ≤ χ (‖Y‖ / B) - χ (‖Y‖ / c) := cutFactor_mono_sub hχ hB hc hcB Y
  have hW : 0 ≤ ‖W‖ / nu := div_nonneg (norm_nonneg W) hnu.le
  have h2 : χ (‖W‖ / nu) ≤ 1 := hχ.le_one hW
  exact mul_nonneg h1 (by linarith)

lemma cutFactor_le_one {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {B c nu : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hnu : 0 < nu) (hcB : c ≤ B) (Y W : Pos) :
    cutFactor χ B c nu Y W ≤ 1 := by
  have h1 : χ (‖Y‖ / B) - χ (‖Y‖ / c) ≤ 1 := by
    have hY : 0 ≤ ‖Y‖ / c := div_nonneg (norm_nonneg Y) hc.le
    have hle : χ (‖Y‖ / B) ≤ 1 := hχ.le_one (div_nonneg (norm_nonneg Y) hB.le)
    have hge : 0 ≤ χ (‖Y‖ / c) := hχ.nonneg hY
    linarith
  have h2 : 1 - χ (‖W‖ / nu) ≤ 1 := by
    have hW : 0 ≤ ‖W‖ / nu := div_nonneg (norm_nonneg W) hnu.le
    have := hχ.nonneg hW
    linarith
  have h1n : 0 ≤ χ (‖Y‖ / B) - χ (‖Y‖ / c) := cutFactor_mono_sub hχ hB hc hcB Y
  have h2n : 0 ≤ 1 - χ (‖W‖ / nu) := by
    have hW : 0 ≤ ‖W‖ / nu := div_nonneg (norm_nonneg W) hnu.le
    have := hχ.le_one hW
    linarith
  calc (χ (‖Y‖ / B) - χ (‖Y‖ / c)) * (1 - χ (‖W‖ / nu))
      ≤ 1 * (1 - χ (‖W‖ / nu)) := mul_le_mul_of_nonneg_right h1 h2n
    _ = 1 - χ (‖W‖ / nu) := one_mul _
    _ ≤ 1 := h2

lemma cutFactor_abs_le_one {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {B c nu : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hnu : 0 < nu) (hcB : c ≤ B) (Y W : Pos) :
    |cutFactor χ B c nu Y W| ≤ 1 := by
  rw [abs_of_nonneg (cutFactor_nonneg hχ hB hc hnu hcB Y W)]
  exact cutFactor_le_one hχ hB hc hnu hcB Y W

/-! ## Pointwise bound of the raw annular kernel in terms of the relative position -/

lemma norm_rieszKernel_le_rpow {α d : ℝ} (hd : α ≤ 2 - d) {Y : Pos}
    (hY0 : 0 < ‖Y‖) (hY1 : ‖Y‖ ≤ 1) :
    ‖rieszKernel α Y‖ ≤ ‖Y‖ ^ (-(2 - d)) := by
  have hne : Y ≠ 0 := norm_pos_iff.mp hY0
  rw [norm_rieszKernel α hne]
  rw [Real.rpow_neg hY0.le, Real.rpow_neg hY0.le]
  rw [inv_le_inv₀ (Real.rpow_pos_of_pos hY0 _) (Real.rpow_pos_of_pos hY0 _)]
  exact Real.rpow_le_rpow_of_exponent_ge hY0 hY1 (by linarith)

lemma norm_rawKernel_le {α d : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {B c nu : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hnu : 0 < nu) (hcB : c ≤ B) (hd : α ≤ 2 - d)
    (Φ : ℝ → ℝ → Phase → Phase) (r s : ℝ) (z z' : Phase)
    (hle1 : ‖relPos Φ r s z z'‖ ≤ 1) :
    ‖rawKernel α χ B c nu Φ r s z z'‖ ≤
      if c < ‖relPos Φ r s z z'‖ then ‖relPos Φ r s z z'‖ ^ (-(2 - d)) else 0 := by
  unfold rawKernel
  rw [norm_smul, Real.norm_eq_abs]
  by_cases h : c < ‖relPos Φ r s z z'‖
  · rw [if_pos h]
    have hpos : 0 < ‖relPos Φ r s z z'‖ := lt_of_lt_of_le hc h.le
    have hcut : |cutFactor χ B c nu (relPos Φ r s z z') (relVel Φ r s z z')| ≤ 1 :=
      cutFactor_abs_le_one hχ hB hc hnu hcB _ _
    calc |cutFactor χ B c nu (relPos Φ r s z z') (relVel Φ r s z z')| *
          ‖rieszKernel α (relPos Φ r s z z')‖
        ≤ 1 * ‖rieszKernel α (relPos Φ r s z z')‖ :=
          mul_le_mul_of_nonneg_right hcut (norm_nonneg _)
      _ ≤ ‖relPos Φ r s z z'‖ ^ (-(2 - d)) := by
          simpa using norm_rieszKernel_le_rpow hd hpos hle1
  · rw [if_neg h]
    have hle : ‖relPos Φ r s z z'‖ ≤ c := le_of_not_gt h
    rw [cutFactor_eq_zero_of_le_c hχ hB hc hcB hle]
    simp

lemma rawKernel_eq_zero_of_twoB_le {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {B c nu : ℝ} (hB : 0 < B) (hc : 0 < c) (hnu : 0 < nu) (hcB : c ≤ B)
    (Φ : ℝ → ℝ → Phase → Phase) (r s : ℝ) (z z' : Phase)
    (hY : 2 * B ≤ ‖relPos Φ r s z z'‖) :
    rawKernel α χ B c nu Φ r s z z' = 0 := by
  unfold rawKernel
  rw [cutFactor_eq_zero_of_twoB_le hχ hB hc hcB hY]
  simp

end RieszChaos.N2
