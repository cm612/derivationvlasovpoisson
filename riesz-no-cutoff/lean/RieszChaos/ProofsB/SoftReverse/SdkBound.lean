module

public import RieszChaos.ProofsB.SoftReverse.SdyDefs

/-! # Pointwise bounds for the regularised kernel `T_s = sdyW` (prefix `sdk_`) -/

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.ProofsB.SoftUniform

/-- Oddness of the regularised kernel. -/
lemma sdk_K_neg {α R : ℝ} {χ : ℝ → ℝ} (hR : 0 < R) (y : Pos) :
    regularisedKernel α χ R (-y) = - regularisedKernel α χ R y := by
  rw [regularisedKernel_of_pos hR, regularisedKernel_of_pos hR, rieszKernel_neg,
    norm_neg, smul_neg]

/-- `sdyE 2 d` is at most `1/d²`. -/
lemma sdk_E_le {d : ℝ} (hd : 0 < d) (x : Pos) : sdyE 2 d x ≤ 1 / d ^ 2 := by
  unfold sdyE
  have hm : d ≤ max ‖x‖ d := le_max_right _ _
  have hp : 0 < max ‖x‖ d := lt_of_lt_of_le hd hm
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hp.le, Real.rpow_natCast, one_div]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hd.le hm 2)

/-- `sdyE 2 d` is nonnegative. -/
lemma sdk_E_nonneg {d : ℝ} (hd : 0 < d) (x : Pos) : 0 ≤ sdyE 2 d x :=
  Real.rpow_nonneg (le_max_of_le_right hd.le) _

/-- Pointwise bound of `sdyW` by the envelope. -/
lemma sdk_W_abs {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) (z z' : Phase) :
    abs (sdyW χ d g Φ s z z') ≤ C * C * (sdyE 2 d (sdyX Φ s z z') + 1) := by
  have hC : 0 ≤ C := le_trans zero_le_one hD.C_one
  have hψ := hD.score s hs (Φ s 0 z)
  have hK := hD.ker (sdyX Φ s z z')
  have hE := hD.field s hs (position (Φ s 0 z))
  have hE0 := sdk_E_nonneg hD.d_pos (sdyX Φ s z z')
  unfold sdyW regularisedPulledBackKernel regularisedLinearisedKernel regularisedForceKernel
  calc abs (⟪velocityScore g s (Φ s 0 z), regularisedKernel 2 χ d (position (Φ s 0 z) - position (Φ s 0 z'))
          - regularisedRieszField 2 χ d g s (position (Φ s 0 z))⟫_ℝ)
      ≤ ‖velocityScore g s (Φ s 0 z)‖ * ‖regularisedKernel 2 χ d (position (Φ s 0 z) - position (Φ s 0 z'))
          - regularisedRieszField 2 χ d g s (position (Φ s 0 z))‖ := abs_real_inner_le_norm _ _
    _ ≤ C * (C * sdyE 2 d (sdyX Φ s z z') + C) :=
        mul_le_mul hψ (le_trans (norm_sub_le _ _) (add_le_add hK hE)) (norm_nonneg _) hC
    _ = C * C * (sdyE 2 d (sdyX Φ s z z') + 1) := by ring

/-- First bound of `sdyW`: envelope plus one, and `1/d²`. -/
theorem sdk_W_bound (C : ℝ) : ∃ C' : ℝ, 0 ≤ C' ∧
    ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase),
      SdyData C d T χ g Φ → ∀ s ∈ softTimeInterval T, ∀ z z' : Phase,
        abs (sdyW χ d g Φ s z z') ≤ C' * (sdyE 2 d (sdyX Φ s z z') + 1) ∧
          abs (sdyW χ d g Φ s z z') ≤ C' / d ^ 2 := by
  refine ⟨2 * (C * C), mul_nonneg (by norm_num) (mul_self_nonneg C), ?_⟩
  intro d T χ g Φ hD s hs z z'
  have h0 := sdk_W_abs hD hs z z'
  have hd := hD.d_pos
  have hC2 : 0 ≤ C * C := mul_self_nonneg C
  have hE := sdk_E_le hd (sdyX Φ s z z')
  have hE0 := sdk_E_nonneg hd (sdyX Φ s z z')
  have hd2 : 1 ≤ 1 / d ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [hD.d_le, hd]
  constructor
  · nlinarith
  · have : C * C * (sdyE 2 d (sdyX Φ s z z') + 1) ≤ C * C * (2 * (1 / d ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ hC2
      linarith
    calc abs (sdyW χ d g Φ s z z') ≤ C * C * (sdyE 2 d (sdyX Φ s z z') + 1) := h0
      _ ≤ C * C * (2 * (1 / d ^ 2)) := this
      _ = 2 * (C * C) / d ^ 2 := by ring

/-- The symmetrised kernel splits into a difference of scores against the kernel and two centring terms. -/
lemma sdk_B_split {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) (s : ℝ) (z z' : Phase) :
    sdyB χ d g Φ s z z' =
      ⟪velocityScore g s (Φ s 0 z) - velocityScore g s (Φ s 0 z'),
          regularisedKernel 2 χ d (sdyX Φ s z z')⟫_ℝ
        - ⟪velocityScore g s (Φ s 0 z), regularisedRieszField 2 χ d g s (position (Φ s 0 z))⟫_ℝ
        - ⟪velocityScore g s (Φ s 0 z'), regularisedRieszField 2 χ d g s (position (Φ s 0 z'))⟫_ℝ := by
  have hneg : position (Φ s 0 z') - position (Φ s 0 z) = -sdyX Φ s z z' := by
    unfold sdyX; exact (neg_sub _ _).symm
  unfold sdyB sdyW regularisedPulledBackKernel regularisedLinearisedKernel regularisedForceKernel
  unfold sdyX at *
  rw [hneg, sdk_K_neg hD.d_pos]
  simp only [inner_sub_left, inner_sub_right, inner_neg_right]
  ring

/-- Bound of the symmetrised kernel `sdyB`. -/
theorem sdk_B_bound (C : ℝ) : ∃ C' : ℝ, 0 ≤ C' ∧
    ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase),
      SdyData C d T χ g Φ → ∀ s ∈ softTimeInterval T, ∀ z z' : Phase,
        abs (sdyB χ d g Φ s z z') ≤
          C' * (min 1 (dist (Φ s 0 z) (Φ s 0 z')) * sdyE 2 d (sdyX Φ s z z') + 1) := by
  refine ⟨2 * (C * C), mul_nonneg (by norm_num) (mul_self_nonneg C), ?_⟩
  intro d T χ g Φ hD s hs z z'
  have hC : 0 ≤ C := le_trans zero_le_one hD.C_one
  have hd := hD.d_pos
  have hψ1 := hD.score s hs (Φ s 0 z)
  have hψ2 := hD.score s hs (Φ s 0 z')
  have hl := hD.score_lip s hs (Φ s 0 z) (Φ s 0 z')
  have hK := hD.ker (sdyX Φ s z z')
  have hE1 := hD.field s hs (position (Φ s 0 z))
  have hE2 := hD.field s hs (position (Φ s 0 z'))
  have hEn := sdk_E_nonneg hd (sdyX Φ s z z')
  set δ := dist (Φ s 0 z) (Φ s 0 z') with hδ
  have hδ0 : 0 ≤ δ := dist_nonneg
  have hΔ : ‖velocityScore g s (Φ s 0 z) - velocityScore g s (Φ s 0 z')‖ ≤ 2 * C * min 1 δ := by
    have hΔ2 : ‖velocityScore g s (Φ s 0 z) - velocityScore g s (Φ s 0 z')‖ ≤ 2 * C :=
      le_trans (norm_sub_le _ _) (by linarith)
    rcases le_total δ 1 with h | h
    · rw [min_eq_right h]; nlinarith
    · rw [min_eq_left h]; linarith
  have hm0 : 0 ≤ min 1 δ := le_min zero_le_one hδ0
  have hm1 : min 1 δ ≤ 1 := min_le_left _ _
  rw [sdk_B_split hD s z z']
  have t1 := abs_real_inner_le_norm (velocityScore g s (Φ s 0 z) - velocityScore g s (Φ s 0 z'))
    (regularisedKernel 2 χ d (sdyX Φ s z z'))
  have t2 := abs_real_inner_le_norm (velocityScore g s (Φ s 0 z))
    (regularisedRieszField 2 χ d g s (position (Φ s 0 z)))
  have t3 := abs_real_inner_le_norm (velocityScore g s (Φ s 0 z'))
    (regularisedRieszField 2 χ d g s (position (Φ s 0 z')))
  have u1 : abs (⟪velocityScore g s (Φ s 0 z) - velocityScore g s (Φ s 0 z'),
      regularisedKernel 2 χ d (sdyX Φ s z z')⟫_ℝ) ≤
      (2 * C * min 1 δ) * (C * sdyE 2 d (sdyX Φ s z z')) :=
    le_trans t1 (mul_le_mul hΔ hK (norm_nonneg _) (by positivity))
  have u2 : abs (⟪velocityScore g s (Φ s 0 z), regularisedRieszField 2 χ d g s (position (Φ s 0 z))⟫_ℝ) ≤ C * C :=
    le_trans t2 (mul_le_mul hψ1 hE1 (norm_nonneg _) hC)
  have u3 : abs (⟪velocityScore g s (Φ s 0 z'), regularisedRieszField 2 χ d g s (position (Φ s 0 z'))⟫_ℝ) ≤ C * C :=
    le_trans t3 (mul_le_mul hψ2 hE2 (norm_nonneg _) hC)
  have hsplit := abs_sub (⟪velocityScore g s (Φ s 0 z) - velocityScore g s (Φ s 0 z'),
      regularisedKernel 2 χ d (sdyX Φ s z z')⟫_ℝ
        - ⟪velocityScore g s (Φ s 0 z), regularisedRieszField 2 χ d g s (position (Φ s 0 z))⟫_ℝ)
      ⟪velocityScore g s (Φ s 0 z'), regularisedRieszField 2 χ d g s (position (Φ s 0 z'))⟫_ℝ
  have hsplit2 := abs_sub (⟪velocityScore g s (Φ s 0 z) - velocityScore g s (Φ s 0 z'),
      regularisedKernel 2 χ d (sdyX Φ s z z')⟫_ℝ)
      ⟪velocityScore g s (Φ s 0 z), regularisedRieszField 2 χ d g s (position (Φ s 0 z))⟫_ℝ
  have hmE : 0 ≤ min 1 δ * sdyE 2 d (sdyX Φ s z z') := mul_nonneg hm0 hEn
  have hCC : 0 ≤ C * C := mul_self_nonneg C
  have hfin : 2 * C * min 1 δ * (C * sdyE 2 d (sdyX Φ s z z')) =
      2 * (C * C) * (min 1 δ * sdyE 2 d (sdyX Φ s z z')) := by ring
  rw [hfin] at u1
  nlinarith [hsplit, hsplit2, u1, u2, u3, hmE, hCC]
