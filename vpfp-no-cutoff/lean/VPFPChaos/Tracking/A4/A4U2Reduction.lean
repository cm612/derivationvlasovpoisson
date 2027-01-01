module

public import VPFPChaos.Tracking.A4.A4Residuals
public import VPFPChaos.Tracking.A4.UniformGradientIntegral
public import VPFPChaos.Tracking.A4.UniformBackward
public import VPFPChaos.Tracking.A4.A4Arithmetic

/-!
# A4 support: exact reduction of the second `U` branch to the averaged cubic kernel

The frozen second branch `trkA4_U2Branch` asks for
`‖G(s,z)‖ ≤ C a⁻² / √(ν (t - s))`, uniformly in the field, noise law and flow.
The sharp pointwise bound `trkA4_G_norm_le_kernel_integral_uniform` expresses `G`
through the averaged cubic kernel
`∫_W (a + |y - X_t(z,w)|)⁻³ dW(w)`, while `trkA4_G_norm_le_h_uniform` supplies the
first branch `‖G‖ ≤ C (t - s) a⁻³`.

This file isolates the one remaining analytic input `trkA4_KernelU2Input`: in the
regime `a² ≤ ν (t - s)³` (where the first branch is too large), the averaged cubic
kernel is bounded by `C a⁻² / ((t - s) √(ν (t - s)))`.  In the complementary regime
`ν (t - s)³ ≤ a²` the first branch already gives the desired `a⁻² / √(ν (t - s))`
bound.  Consequently `trkA4_U2Branch_of_kernelU2Input` reduces the exact frozen
`trkA4_U2Branch` to the single kernel estimate, with the same quantifier order and a
positive constant depending only on the parameters before `ν, N`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- The averaged cubic kernel bound in the regime `a² ≤ ν (t-s)³`:
`∫_W (a + |y - X_t(z,w)|)⁻³ dW(w) ≤ C a⁻² / ((t-s) √(ν (t-s)))`,
uniform in `z`, the field, noise law, flow and `N`. -/
def trkA4_KernelU2Input : Prop :=
  ∀ (T C₀ m κ : ℝ), 0 < T → 3 < m → 0 < κ →
  ∀ (φ : Pos → ℝ), trkA4_Mollifier φ →
  ∀ (lam : ℝ), 0 < lam → lam ≤ κ / 2 → lam ≤ 1 / 2 →
    ∃ C : ℝ, 0 < C ∧
      ∀ (ν : ℝ), 0 < ν → ν ≤ 1 →
      ∀ (E : ℝ → Pos → Pos),
        Measurable (fun p : ℝ × Pos => E p.1 p.2) →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀) →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖) →
      ∀ (W : Measure C(ℝ≥0, Pos)), IsWienerMeasure W →
      ∀ (N : ℕ), 2 ≤ N →
      ∀ (Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase),
        trkA4_Flow ν T E W Φ →
        ∀ (y : Pos) (_k : Fin 3) (t : ℝ), 0 ≤ t → t ≤ T →
          ∀ s : ℝ, 0 ≤ s → s < t →
            (trkA4_a N) ^ 2 ≤ ν * (t - s) ^ 3 →
            ∀ z : Phase,
              (∫ w : C(ℝ≥0, Pos),
                  (trkA4_a N + ‖y - (trkA4_end Φ w s t z).1‖) ^ (-(3 : ℝ)) ∂W) ≤
                C * ((trkA4_a N) ^ 2)⁻¹ /
                  ((t - s) * Real.sqrt (ν * (t - s)))

/-- Elementary inequality: if `ν h³ ≤ a²`, then `a⁻³ h ≤ a⁻² / √(ν h)`. -/
lemma trkA4_cubic_mul_le_inv_sq_div_sqrt {a ν h : ℝ} (ha : 0 < a) (hν : 0 < ν)
    (hh : 0 < h) (hreg : ν * h ^ 3 ≤ a ^ 2) :
    a ^ (-(3 : ℝ)) * h ≤ (a ^ 2)⁻¹ / Real.sqrt (ν * h) := by
  have hsqrtpos : 0 < Real.sqrt (ν * h) := Real.sqrt_pos.mpr (mul_pos hν hh)
  have hmulsq : (h * Real.sqrt (ν * h)) ^ 2 ≤ a ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_pos hν hh).le]
    have heq : h ^ 2 * (ν * h) = ν * h ^ 3 := by ring
    rw [heq]
    exact hreg
  have hle : h * Real.sqrt (ν * h) ≤ a := by
    have h0 : 0 ≤ h * Real.sqrt (ν * h) := mul_nonneg hh.le (Real.sqrt_nonneg _)
    nlinarith [sq_nonneg (h * Real.sqrt (ν * h) - a), hmulsq, ha]
  have hpow : a ^ (-(3 : ℝ)) = (a ^ 3)⁻¹ := by
    rw [Real.rpow_neg ha.le]
    norm_num
  have ha3pos : 0 < a ^ 3 := by positivity
  rw [hpow]
  rw [le_div_iff₀' hsqrtpos]
  have h1 : (a ^ 3)⁻¹ * (h * Real.sqrt (ν * h)) ≤ (a ^ 3)⁻¹ * a :=
    mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr ha3pos.le)
  have h2 : (a ^ 3)⁻¹ * a = (a ^ 2)⁻¹ := by
    field_simp [ha.ne']
  calc Real.sqrt (ν * h) * ((a ^ 3)⁻¹ * h)
      = (a ^ 3)⁻¹ * (h * Real.sqrt (ν * h)) := by ring
    _ ≤ (a ^ 3)⁻¹ * a := h1
    _ = (a ^ 2)⁻¹ := h2

/-- **Exact reduction.** The single averaged-kernel estimate `trkA4_KernelU2Input`
implies the frozen second branch `trkA4_U2Branch`. -/
theorem trkA4_U2Branch_of_kernelU2Input (hK : trkA4_KernelU2Input) :
    trkA4_U2Branch := by
  intro T C₀ m κ hT hm hκ φ hφ lam hlam hlamκ hlam1
  obtain ⟨CK, hCKpos, hCK⟩ := hK T C₀ m κ hT hm hκ φ hφ lam hlam hlamκ hlam1
  obtain ⟨CG, hCG0, hG⟩ :=
    trkA4_G_norm_le_kernel_integral_uniform hφ T C₀ hT.le
  obtain ⟨CU, hCU0, hU⟩ := trkA4_G_norm_le_h_uniform hφ T C₀ hT.le
  let C : ℝ := max (CG * CK) CU + 1
  have hCpos : 0 < C := by
    have h1 : 0 ≤ max (CG * CK) CU := le_trans (mul_nonneg hCG0 hCKpos.le) (le_max_left _ _)
    dsimp [C]
    linarith
  have hCgeCG : CG * CK ≤ C := by
    have := le_max_left (CG * CK) CU
    dsimp [C]; linarith
  have hCgeCU : CU ≤ C := by
    have := le_max_right (CG * CK) CU
    dsimp [C]; linarith
  refine ⟨C, hCpos, ?_⟩
  intro ν hν hν1 E hE_meas hE_bdd hE_lip W hW N hN Φ hΦ y k t ht0 htT s hs hst z
  let a : ℝ := trkA4_a N
  have ha : 0 < a := trkA4_a_pos hN
  by_cases hst_eq : s = t
  · subst hst_eq
    -- `s = t`: the first branch gives `G = 0`, and the right side is `0`.
    have h1 := hU ν hν.le E hE_meas hE_bdd hE_lip W hW Φ hΦ s s hs le_rfl htT y k a ha z
    have hzero : ‖trkA4_G φ a W Φ s s y k z‖ ≤ 0 := by
      simpa using h1
    have hR : C * (((trkA4_a N) ^ 2)⁻¹ / Real.sqrt (ν * (s - s))) = 0 := by
      simp
    rw [hR]
    exact hzero
  · have hlt : s < t := lt_of_le_of_ne hst hst_eq
    have hpos : 0 < t - s := sub_pos.mpr hlt
    have hh_nn : 0 ≤ t - s := hpos.le
    have hsqrtpos : 0 < Real.sqrt (ν * (t - s)) :=
      Real.sqrt_pos.mpr (mul_pos hν hpos)
    by_cases hreg : a ^ 2 ≤ ν * (t - s) ^ 3
    · -- large-time regime: use the averaged cubic kernel input
      have hknl := hCK ν hν hν1 E hE_meas hE_bdd hE_lip W hW N hN Φ hΦ y k t ht0 htT s hs hlt hreg z
      have hGbound := hG ν hν.le E hE_meas hE_bdd hE_lip s t hs hst htT hpos W hW Φ hΦ
        y k a ha z
      have hstep : ‖trkA4_G φ a W Φ s t y k z‖ ≤
          CG * (t - s) * (CK * (a ^ 2)⁻¹ /
            ((t - s) * Real.sqrt (ν * (t - s)))) := by
        have hCGnn : 0 ≤ CG * (t - s) := mul_nonneg hCG0 hh_nn
        exact hGbound.trans (mul_le_mul_of_nonneg_left hknl hCGnn)
      have hsimp : CG * (t - s) * (CK * (a ^ 2)⁻¹ /
            ((t - s) * Real.sqrt (ν * (t - s)))) =
          (CG * CK) * ((a ^ 2)⁻¹ / Real.sqrt (ν * (t - s))) := by
        field_simp [hpos.ne', hsqrtpos.ne']
      have hfinal : (CG * CK) * ((a ^ 2)⁻¹ / Real.sqrt (ν * (t - s))) ≤
          C * ((a ^ 2)⁻¹ / Real.sqrt (ν * (t - s))) := by
        refine mul_le_mul_of_nonneg_right hCgeCG ?_
        positivity
      calc ‖trkA4_G φ a W Φ s t y k z‖
          ≤ (CG * CK) * ((a ^ 2)⁻¹ / Real.sqrt (ν * (t - s))) := by
            rw [← hsimp]; exact hstep
        _ ≤ C * ((a ^ 2)⁻¹ / Real.sqrt (ν * (t - s))) := hfinal
    · -- short-time regime: the first branch implies the second
      have hregle : ν * (t - s) ^ 3 ≤ a ^ 2 := le_of_not_ge hreg
      have hUbound := hU ν hν.le E hE_meas hE_bdd hE_lip W hW Φ hΦ s t hs hst htT
        y k a ha z
      have hcube := trkA4_cubic_mul_le_inv_sq_div_sqrt ha hν hpos hregle
      calc ‖trkA4_G φ a W Φ s t y k z‖
          ≤ CU * a ^ (-(3 : ℝ)) * (t - s) := hUbound
        _ = CU * (a ^ (-(3 : ℝ)) * (t - s)) := by ring
        _ ≤ CU * ((a ^ 2)⁻¹ / Real.sqrt (ν * (t - s))) := by
            exact mul_le_mul_of_nonneg_left hcube hCU0
        _ ≤ C * ((a ^ 2)⁻¹ / Real.sqrt (ν * (t - s))) := by
            refine mul_le_mul_of_nonneg_right hCgeCU ?_
            positivity

end VPFPChaos.Tracking.A4
