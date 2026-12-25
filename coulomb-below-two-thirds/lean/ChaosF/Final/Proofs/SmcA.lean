module

public import ChaosF.Final.Proofs.SmcDefs

/-! # Part F, `main_smooth_core` by coupling: L0 (the flow class of `K`, and the bound `N^2`).

`smc_flowKernel` takes `Cutoff ζ` as an extra hypothesis (repair): the Lipschitz bound of the core force for `|x| >= m` is
`ChaosF.Proofs.tag_flowKernel`, which needs it. -/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set Filter
open scoped ENNReal ContDiff Topology

theorem smc_coreRadius_rpow (β : ℝ) (hβ : BetaRange β) (N : ℕ) (hN : 1 ≤ N) :
    coreRadius β N ^ (-2 : ℝ) ≤ (N : ℝ) ^ (2 : ℝ) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  unfold coreRadius
  rw [← Real.rpow_mul (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [hβ.2])

theorem smc_bound (ζ : ℝ → ℝ) (β : ℝ) (hβ : BetaRange β) (C₁ : ℝ) (hC₁ : 0 ≤ C₁) (N : ℕ) (hN : 1 ≤ N)
    (K : Pos → Pos) (hK : smc_Core ζ β C₁ N K) : ∀ x, ‖K x‖ ≤ C₁ * (N : ℝ) ^ 2 := by
  intro x
  have h1 := smc_coreRadius_rpow β hβ N hN
  have h2 : C₁ * coreRadius β N ^ (-2 : ℝ) ≤ C₁ * (N : ℝ) ^ (2 : ℝ) :=
    mul_le_mul_of_nonneg_left h1 hC₁
  rw [Real.rpow_two] at h2
  exact (hK.bounded x).trans h2

theorem smc_flowKernel (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β C₁ : ℝ) (N : ℕ) (hN : 1 ≤ N) (K : Pos → Pos)
    (hK : smc_Core ζ β C₁ N K) : General.FlowKernel K := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hε : 0 < coreRadius β N := Real.rpow_pos_of_pos hNpos _
  set B := C₁ * coreRadius β N ^ (-2 : ℝ) with hB
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hK.bounded 0)
  have hsm : ContDiff ℝ 1 K := hK.smooth.of_le (by exact_mod_cast le_top)
  refine ⟨hK.radial, fun η _ => ⟨B, fun x _ => hK.bounded x⟩, fun η hη => ?_⟩
  set m : ℝ := max η (smc_r N) with hm_def
  have hm0 : 0 < m := lt_max_of_lt_left hη
  have hmη : η ≤ m := le_max_left _ _
  have hmr : smc_r N ≤ m := le_max_right _ _
  obtain ⟨Lc, hLc0, hLc⟩ := (ChaosF.Proofs.tag_flowKernel ζ hζ hε).lipschitz_away m hm0
  obtain ⟨Lb, hLb⟩ : ∃ L : NNReal, LipschitzOnWith L K (Metric.closedBall (0 : Pos) (m + 1)) :=
    (hsm.contDiffOn (s := Metric.closedBall (0 : Pos) (m + 1))).exists_lipschitzOnWith one_ne_zero
      (convex_closedBall _ _) (isCompact_closedBall _ _)
  have hLb0 : (0 : ℝ) ≤ Lb := Lb.2
  have hcore : ∀ x y : Pos, m ≤ ‖x‖ → m ≤ ‖y‖ → ‖K x - K y‖ ≤ Lc * ‖x - y‖ := by
    intro x y hx hy
    rw [hK.eq_core x (hmr.trans hx), hK.eq_core y (hmr.trans hy)]
    exact hLc x y hx hy
  have hball : ∀ x y : Pos, ‖x‖ ≤ m + 1 → ‖y‖ ≤ m + 1 → ‖K x - K y‖ ≤ (Lb : ℝ) * ‖x - y‖ := by
    intro x y hx hy
    have := hLb.dist_le_mul x (mem_closedBall_zero_iff.2 hx) y (mem_closedBall_zero_iff.2 hy)
    rwa [dist_eq_norm, dist_eq_norm] at this
  have hfar : ∀ x y : Pos, 1 ≤ ‖x - y‖ → ‖K x - K y‖ ≤ (2 * B) * ‖x - y‖ := by
    intro x y hxy
    have h1 : ‖K x - K y‖ ≤ ‖K x‖ + ‖K y‖ := norm_sub_le _ _
    have h2 : ‖K x‖ + ‖K y‖ ≤ 2 * B := by linarith [hK.bounded x, hK.bounded y]
    exact (h1.trans h2).trans (le_mul_of_one_le_right (by linarith) hxy)
  refine ⟨Lc + 2 * B + Lb, by linarith, fun x y hx hy => ?_⟩
  have hL1 : Lc ≤ Lc + 2 * B + Lb := by linarith
  have hL2 : 2 * B ≤ Lc + 2 * B + Lb := by linarith
  have hL3 : (Lb : ℝ) ≤ Lc + 2 * B + Lb := by linarith
  by_cases hboth : m ≤ ‖x‖ ∧ m ≤ ‖y‖
  · exact (hcore x y hboth.1 hboth.2).trans (mul_le_mul_of_nonneg_right hL1 (norm_nonneg _))
  by_cases hfa : 1 ≤ ‖x - y‖
  · exact (hfar x y hfa).trans (mul_le_mul_of_nonneg_right hL2 (norm_nonneg _))
  have hxy : ‖x - y‖ < 1 := not_le.1 hfa
  have t1 : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by have := norm_sub_norm_le x y; linarith
  have t2 : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
    have := norm_sub_norm_le y x
    rw [norm_sub_rev y x] at this
    linarith
  have hor : ‖x‖ < m ∨ ‖y‖ < m := (not_and_or.1 hboth).imp not_le.1 not_le.1
  have hx1 : ‖x‖ ≤ m + 1 := by rcases hor with h | h <;> linarith
  have hy1 : ‖y‖ ≤ m + 1 := by rcases hor with h | h <;> linarith
  exact (hball x y hx1 hy1).trans (mul_le_mul_of_nonneg_right hL3 (norm_nonneg _))

end ChaosF
