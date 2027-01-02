module

public import VPFPChaos.Tracking.Core.Kolm.ExpAlg
public import VPFPChaos.Tracking.Core.Kolm.ExpLop
public import VPFPChaos.Tracking.Core.Kolm.ExpNoise
public import VPFPChaos.Tracking.Core.Kolm.Remainder

/-!
# Pointwise second-order estimate of the one-step flow

For a single path `w` of the Wiener process, the flow `Φ_w = trkS2_flowMap w s (s+h) z` is
compared with the second-order kick polynomial `trkCK_Fy` evaluated at the Wiener increment.  The
error is bounded pointwise by a linear combination of the noise moments (`trkCK_maj_int` turns it
into an expectation bound).
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core

open CoulombCutoff MeasureTheory ProbabilityTheory VPFPChaos.Dynkin VPFPChaos.Tracking.S2
open scoped NNReal
open Set

/-- The noise at the end point is the scaled Wiener increment. -/
lemma trkCK_Lmap_incr {ν s h : ℝ} (w : C(ℝ≥0, Pos)) (hs : 0 ≤ s) (hh : 0 ≤ h) :
    trkCK_Lmap ν (trkCK_incr s h w) = ((0 : Pos), trkS2_noise ν w s (s + h)) := by
  rw [trkCK_Lmap_apply, trkCK_noise_eq_incr ν w hs (by linarith : s ≤ s + h), add_sub_cancel_left]
  unfold trkCK_incr
  rw [Real.toNNReal_add hs hh]

/-- Norm of a pair with zero first component. -/
lemma trkCK_norm_zero_pair (N : Pos) : ‖((0 : Pos), N)‖ = ‖N‖ := by
  rw [Prod.norm_def]
  simp

/-- Coefficients of the monomial majorant of the pointwise error. -/
noncomputable abbrev trkCK_a1 (K β C1 : ℝ) : ℝ := 8 / 3 * K * (1 + β + C1) ^ 3 + K * C1 / 3
noncomputable abbrev trkCK_a2 (K β C1 : ℝ) : ℝ := K * C1 / 2
noncomputable abbrev trkCK_a3 (K β C1 : ℝ) : ℝ := K * C1 / 2 + K * C1 ^ 2
noncomputable abbrev trkCK_a4 (K β C1 : ℝ) : ℝ := 8 / 3 * K * (1 + β + C1) ^ 3
noncomputable abbrev trkCK_a5 (K β C1 : ℝ) : ℝ := K * C1 + K * C1 * β
noncomputable abbrev trkCK_a6 (K β C1 : ℝ) : ℝ :=
  8 / 3 * K * (1 + β + C1) ^ 3 + 2 / 3 * K * C1 + K * C1 * β + K * C1 + K * C1 ^ 2

/-- The pointwise second-order error of the one-step flow on a single Wiener path. -/
theorem trkCK_pointwise {T C₀ ν : ℝ} {E : ℝ → Pos → Pos} (hE : trkS2_FieldData T C₀ E)
    (hT : 0 < T) (hν : 0 ≤ ν) {M : ℝ}
    (hM : ∀ q ∈ Icc (0 : ℝ) T ×ˢ (univ : Set Pos),
      ‖iteratedFDeriv ℝ 1 (fun p : ℝ × Pos => E p.1 p.2) q‖ ≤ M)
    (hS : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2)) {K : ℝ} (hK : 0 ≤ K)
    {g : Pos × Pos → ℝ} (hg : ContDiff ℝ 3 g)
    (hg1 : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ y : Pos × Pos, ‖iteratedFDeriv ℝ j g y‖ ≤ K)
    (z : Pos × Pos) (w : C(ℝ≥0, Pos)) {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) (hh1 : h ≤ 1)
    (hsT : s + h ≤ T) {β C1 : ℝ} (hβ0 : 0 ≤ β) (hC10 : 0 ≤ C1)
    (hβ : ‖((z.2 : Pos), E s z.1)‖ ≤ β) (hC1 : C₀ + M * (1 + ‖z.2‖ + C₀) + (1 + M) ≤ C1) :
    |g (trkS2_flowMap hE hT.le hν w s (s + h) z) - g z - trkCK_Fy g z E ν s h (trkCK_incr s h w)|
      ≤ trkCK_a1 K β C1 * ‖trkS2_noise ν w s (s + h)‖ ^ 3
        + trkCK_a2 K β C1 * (h * ‖trkS2_noise ν w s (s + h)‖ ^ 2)
        + trkCK_a3 K β C1 * (∫ u in s..s + h, ‖trkS2_noise ν w s u‖ ^ 2)
        + trkCK_a4 K β C1 * (h ^ 2 * ∫ u in s..s + h, ‖trkS2_noise ν w s u‖ ^ 3)
        + trkCK_a5 K β C1 * (∫ u in s..s + h, ‖trkS2_noise ν w s u‖)
        + trkCK_a6 K β C1 * h ^ 2 := by
  have h0 : 0 ≤ h := hh.le
  have hL := trkCK_Lmap_incr (ν := ν) w hs h0
  have hR := trkCK_R_bound hE hT.le hν hM hS w hs hh hh1 hsT z
  have herr := trkCK_err_bound (g := g) (K := K) hg
    (fun y => hg1 1 le_rfl (by norm_num) y) (fun y => hg1 2 (by norm_num) (by norm_num) y)
    (fun y => hg1 3 (by norm_num) le_rfl y) z ((0 : Pos), trkS2_noise ν w s (s + h))
    (z.2, E s z.1) (trkS2_flowMap hE hT.le hν w s (s + h) z - (z + ((0 : Pos), trkS2_noise ν w s (s + h))
      + h • (z.2, E s z.1))) h
  have hΦ : z + (((0 : Pos), trkS2_noise ν w s (s + h)) + h • (z.2, E s z.1)
      + (trkS2_flowMap hE hT.le hν w s (s + h) z - (z + ((0 : Pos), trkS2_noise ν w s (s + h))
        + h • (z.2, E s z.1)))) = trkS2_flowMap hE hT.le hν w s (s + h) z := by
    abel
  rw [hΦ] at herr
  have hFy : trkCK_Fy g z E ν s h (trkCK_incr s h w) =
      fderiv ℝ g z ((0 : Pos), trkS2_noise ν w s (s + h)) + h * fderiv ℝ g z (z.2, E s z.1)
        + (1 / 2 : ℝ) * trkCK_bil (iteratedFDeriv ℝ 2 g z) ((0 : Pos), trkS2_noise ν w s (s + h))
            ((0 : Pos), trkS2_noise ν w s (s + h))
        + (h / 2) * (trkCK_bil (iteratedFDeriv ℝ 2 g z) ((0 : Pos), trkS2_noise ν w s (s + h))
            (z.2, E s z.1) + trkCK_bil (iteratedFDeriv ℝ 2 g z) (z.2, E s z.1)
              ((0 : Pos), trkS2_noise ν w s (s + h)))
        + (h ^ 2 / 2) * trkCK_bil (iteratedFDeriv ℝ 2 g z) (z.2, E s z.1) (z.2, E s z.1) := by
    unfold trkCK_Fy
    rw [hL]
  rw [hFy]
  refine le_trans herr ?_
  -- the remainder and the norms
  set N := trkS2_noise ν w s (s + h) with hN
  set R := trkS2_flowMap hE hT.le hν w s (s + h) z - (z + ((0 : Pos), N) + h • (z.2, E s z.1))
    with hRdef
  set J := ∫ u in s..s + h, ‖trkS2_noise ν w s u‖ with hJdef
  have hJ0 : 0 ≤ J := intervalIntegral.integral_nonneg (by linarith) (fun u _ => norm_nonneg _)
  have hnb : ‖h • (z.2, E s z.1)‖ = h * ‖(z.2, E s z.1)‖ := by
    rw [norm_smul, Real.norm_of_nonneg h0]
  have hpa : ‖((0 : Pos), N) + h • (z.2, E s z.1)‖ ≤ ‖N‖ + h * β := by
    have h1' := norm_add_le ((0 : Pos), N) (h • (z.2, E s z.1))
    rw [trkCK_norm_zero_pair, hnb] at h1'
    have : h * ‖(z.2, E s z.1)‖ ≤ h * β := mul_le_mul_of_nonneg_left hβ h0
    linarith
  have hd : ‖((0 : Pos), N) + h • (z.2, E s z.1) + R‖ ≤ ‖N‖ + h * β + ‖R‖ := by
    have := norm_add_le (((0 : Pos), N) + h • (z.2, E s z.1)) R
    linarith
  have hr : ‖R‖ ≤ C1 * (h ^ 2 + J) := by
    have h2 : 0 ≤ h ^ 2 + J := by positivity
    have := mul_le_mul_of_nonneg_right hC1 h2
    linarith [hR, this]
  exact trkCK_err_maj hK hβ0 hC10 (norm_nonneg N) hJ0
    (intervalIntegral.integral_nonneg (by linarith) (fun u _ => by positivity))
    (intervalIntegral.integral_nonneg (by linarith) (fun u _ => by positivity)) h0 hh1
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hd hpa hr
    (trkCK_J_sq_le w hh) (trkCK_J_cube_le w hh) (trkCK_xJ_le w hh)

end VPFPChaos.Tracking.Core
