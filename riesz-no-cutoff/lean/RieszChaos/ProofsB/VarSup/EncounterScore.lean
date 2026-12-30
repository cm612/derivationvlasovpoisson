module

public import RieszChaos.Setting.Linearised
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace RieszChaos.ProofsB

set_option maxHeartbeats 200000 in
/-- Opposite cosine phases on the two velocity neighborhoods produce a score
difference close to twice the oscillation direction after normalization. -/
theorem varSup_encounter_score {L θ δ : ℝ} {f : ℝ → Phase → ℝ} {s : ℝ}
    {p q : Phase} {e v v' : Pos} (he : ‖e‖ = 1)
    (hcos : ∀ u : Pos, ‖u - v‖ ≤ 4 * δ → |Real.cos (L * u 0) - 1| ≤ θ / 4)
    (hcos' : ∀ u : Pos, ‖u - v'‖ ≤ 4 * δ → |Real.cos (L * u 0) + 1| ≤ θ / 4)
    (hp : ‖p.2 - v‖ ≤ 4 * δ) (hq : ‖q.2 - v'‖ ≤ 4 * δ)
    (hA : ∀ z : Phase, ‖L⁻¹ • velocityScore f s z - Real.cos (L * z.2 0) • e‖ ≤ θ / 4) :
    ‖L⁻¹ • (velocityScore f s p - velocityScore f s q) - (2 : ℝ) • e‖ ≤ θ := by
  have hp' : ‖L⁻¹ • velocityScore f s p - e‖ ≤ θ / 2 := by
    have h : ‖Real.cos (L * p.2 0) • e - e‖ ≤ θ / 4 := by
      have hvec : (Real.cos (L * p.2 0) - 1) • e = Real.cos (L * p.2 0) • e - e := by
        rw [sub_smul, one_smul]
      rw [← hvec, norm_smul, he, mul_one, Real.norm_eq_abs]
      exact hcos p.2 hp
    exact (norm_sub_le_norm_sub_add_norm_sub _ (Real.cos (L * p.2 0) • e) _).trans
      (by linarith [hA p])
  have hq' : ‖L⁻¹ • velocityScore f s q - -e‖ ≤ θ / 2 := by
    have h : ‖Real.cos (L * q.2 0) • e - -e‖ ≤ θ / 4 := by
      have hvec : (Real.cos (L * q.2 0) + 1) • e = Real.cos (L * q.2 0) • e - -e := by
        rw [add_smul, one_smul, sub_neg_eq_add]
      rw [← hvec, norm_smul, he, mul_one, Real.norm_eq_abs]
      exact hcos' q.2 hq
    exact (norm_sub_le_norm_sub_add_norm_sub _ (Real.cos (L * q.2 0) • e) _).trans
      (by linarith [hA q])
  have h : L⁻¹ • (velocityScore f s p - velocityScore f s q) - (2 : ℝ) • e =
      (L⁻¹ • velocityScore f s p - e) - (L⁻¹ • velocityScore f s q - -e) := by
    rw [smul_sub, two_smul]
    abel
  rw [h]
  exact (norm_sub_le _ _).trans (by linarith)

set_option maxHeartbeats 200000 in
/-- A bound on score variation along the flow and a velocity displacement bound
propagate the normalized initial cosine approximation to time `s`. -/
theorem varSup_encounter_score_time {L θ : ℝ} {f : ℝ → Phase → ℝ} {s : ℝ}
    {X : ℝ → Phase → Phase} {e : Pos} (he : ‖e‖ = 1) (hL : 0 ≤ L)
    (hA : ∀ z : Phase, ‖L⁻¹ • velocityScore f 0 z - Real.cos (L * z.2 0) • e‖ ≤ θ / 12)
    (hscore : ∀ z : Phase,
      ‖L⁻¹ • (velocityScore f s (X s z) - velocityScore f 0 z)‖ ≤ θ / 12)
    (hvel : ∀ z : Phase, L * ‖(X s z).2 - z.2‖ ≤ θ / 12) :
    ∀ z : Phase, ‖L⁻¹ • velocityScore f s (X s z) -
      Real.cos (L * (X s z).2 0) • e‖ ≤ θ / 4 := by
  intro z
  let a : ℝ := L * z.2 0
  let b : ℝ := L * (X s z).2 0
  have hcoord : ‖(z.2 - (X s z).2) 0‖ ≤ ‖z.2 - (X s z).2‖ :=
    PiLp.norm_apply_le (z.2 - (X s z).2) 0
  have hphase : |a - b| ≤ θ / 12 := by
    change |L * z.2 0 - L * (X s z).2 0| ≤ θ / 12
    rw [← mul_sub, abs_mul, abs_of_nonneg hL]
    have h := mul_le_mul_of_nonneg_left hcoord hL
    rw [PiLp.sub_apply, Real.norm_eq_abs, norm_sub_rev z.2] at h
    exact h.trans (hvel z)
  have hcos : ‖Real.cos a • e - Real.cos b • e‖ ≤ θ / 12 := by
    rw [← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs]
    exact (Real.abs_cos_sub_cos_le a b).trans hphase
  have hfirst : ‖L⁻¹ • velocityScore f s (X s z) - Real.cos a • e‖ ≤ θ / 12 + θ / 12 := by
    have hs := hscore z
    rw [smul_sub] at hs
    exact (norm_sub_le_norm_sub_add_norm_sub _ (L⁻¹ • velocityScore f 0 z) _).trans
      (add_le_add hs (hA z))
  change ‖L⁻¹ • velocityScore f s (X s z) - Real.cos b • e‖ ≤ θ / 4
  exact (norm_sub_le_norm_sub_add_norm_sub _ (Real.cos a • e) _).trans (by linarith)

end RieszChaos.ProofsB
