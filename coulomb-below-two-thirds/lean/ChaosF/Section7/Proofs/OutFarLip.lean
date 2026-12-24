module

public import ChaosF.Section2.Proofs.ExtKernel
public import CoulombCutoff.Infra.Potential.LogLipschitz
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # A spatial modulus for the far row on the reference mesh -/

@[expose] public section

namespace ChaosF.Proofs

open Set

lemma out_radial_lip {χ : ℝ → ℝ} (hχ : RadialCutoff χ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → |χ x - χ y| ≤ L * |x - y| := by
  obtain ⟨L, hL⟩ := hχ.smooth.contDiffOn.exists_lipschitzOnWith
    (by simp) (convex_Icc (0 : ℝ) 2) isCompact_Icc
  have he (x : ℝ) : χ (min x 2) = χ x := by
    rcases le_total x 2 with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, hχ.outer 2 le_rfl, hχ.outer x h]
  refine ⟨L, L.coe_nonneg, fun x y hx hy => ?_⟩
  have h := hL.dist_le_mul (min x 2) (show min x 2 ∈ Icc (0 : ℝ) 2 from
    ⟨le_min hx (by norm_num), min_le_right _ _⟩)
    (min y 2) (show min y 2 ∈ Icc (0 : ℝ) 2 from ⟨le_min hy (by norm_num), min_le_right _ _⟩)
  rw [he, he, Real.dist_eq, Real.dist_eq] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
  simpa only [sub_self, abs_zero, max_eq_left (abs_nonneg (x - y))] using
    abs_min_sub_min_le_max x 2 y 2

private lemma out_lip_outer {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ)
    {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → |χ x - χ y| ≤ L * |x - y|)
    {ε d : ℝ} (hε : 0 < ε) (hc : ε ≤ d / 16) {x y : Pos}
    (hx : d / 4 ≤ ‖x‖) (hxy : ‖x - y‖ ≤ d / 8) :
    ‖outForce χ ζ ε d x - outForce χ ζ ε d y‖ ≤
      (64 * L + 512) * ‖x - y‖ / d ^ 3 := by
  have hd : 0 < d := by linarith
  have hx0 : x ≠ 0 := norm_pos_iff.mp (by linarith)
  have hy : ε ≤ ‖y‖ := by linarith [norm_sub_norm_le x y]
  let A (v : Pos) := 1 - χ (‖v‖ / (d / 4))
  let K := CoulombCutoff.coulombKernel 1
  have hA : ‖A x - A y‖ ≤ L * (‖x - y‖ / (d / 4)) := by
    unfold A
    rw [Real.norm_eq_abs, show ∀ a b : ℝ, 1 - a - (1 - b) = b - a from fun a b => by ring, abs_sub_comm]
    refine (hlip _ _ (by positivity) (by positivity)).trans ?_
    rw [← sub_div, abs_div, abs_of_pos (show 0 < d / 4 by positivity)]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (abs_norm_sub_norm_le x y) (by positivity)) hL
  have ha : ‖A y‖ ≤ 1 := by
    unfold A
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(hχ.range (‖y‖ / (d / 4))).1, (hχ.range (‖y‖ / (d / 4))).2]
  have hK : ‖K x‖ ≤ ((d / 4) ^ 2)⁻¹ := by
    unfold K
    rw [RepulsiveChaos.norm_coulomb]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hx 2)
  have hdiff : ‖K x - K y‖ ≤ 8 * ‖x - y‖ * ((d / 4) ^ 3)⁻¹ := by
    have h := CoulombCutoff.norm_coulombKernel_sub_le 1 hx0
      (show 2 * ‖x - y‖ ≤ ‖x‖ by linarith)
    rw [abs_one, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hx 3)) (by positivity))
  rw [xt_out_factor, xt_out_factor, xt_coreForce_far hζ hε (show ε ≤ ‖x‖ by linarith),
    xt_coreForce_far hζ hε hy, ← xt_K_eq x, ← xt_K_eq y]
  change ‖A x • K x - A y • K y‖ ≤ _
  rw [show A x • K x - A y • K y = (A x - A y) • K x + A y • (K x - K y) by
    rw [sub_smul (A x) (A y) (K x), smul_sub (A y) (K x) (K y)]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  refine (add_le_add (mul_le_mul hA hK (norm_nonneg _) (by positivity))
    (mul_le_mul ha hdiff (norm_nonneg _) zero_le_one)).trans_eq ?_
  ring

theorem out_far_lip {χ : ℝ → ℝ} (hχ : RadialCutoff χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ζ : ℝ → ℝ, Cutoff ζ → ∀ ε d : ℝ, 0 < ε → ε ≤ d / 16 →
      ∀ x y : Pos, ‖x - y‖ ≤ d / 8 →
        ‖outForce χ ζ ε d x - outForce χ ζ ε d y‖ ≤ C * ‖x - y‖ / d ^ 3 := by
  obtain ⟨L, hL, hlip⟩ := out_radial_lip hχ
  refine ⟨64 * L + 512, by positivity, ?_⟩
  intro ζ hζ ε d hε hc x y hxy
  have hd : 0 < d := by linarith
  by_cases hx : d / 4 ≤ ‖x‖
  · exact out_lip_outer hχ hζ hL hlip hε hc hx hxy
  by_cases hy : d / 4 ≤ ‖y‖
  · rw [norm_sub_rev, norm_sub_rev x]
    exact out_lip_outer hχ hζ hL hlip hε hc hy (by rwa [norm_sub_rev])
  rw [xt_out_zero hχ hd (le_of_not_ge hx), xt_out_zero hχ hd (le_of_not_ge hy), sub_zero, norm_zero]
  positivity

end ChaosF.Proofs
