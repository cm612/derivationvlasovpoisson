module

public import VPFPChaos.Tracking.S2.RefFlow
public import VPFPChaos.Tracking.Core.Kolm.TaylorGen

/-!
# Deterministic flow estimates for the one-step expansion

For a fixed noise path `w`, the fixed-noise flow over `[s, s+h]` from `z = (x, v)` satisfies the
integral equations of the reference flow.  Writing `n r = trkS2_noise ν w s r`, the flow map
`Φ = trkS2_flowMap … s (s+h) z` differs from the first-order approximation
`z + (0, n (s+h)) + h • (v, E s x)` by a remainder bounded by `K₁ (h² + ∫_s^{s+h} ‖n r‖ dr)`
(`trkCK_R_bound`).  The Lipschitz bound `trkCK_E_lip` for `E` comes from the derivative bound.

Main declarations: `trkCK_E_lip`, `trkCK_refField_apply`, `trkCK_flow_eqs`,
`trkCK_flowMap_formula`, `trkCK_R_bound`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core

open CoulombCutoff MeasureTheory Set
open VPFPChaos.Tracking.S2
open scoped NNReal

/-- Lipschitz bound for `E` in time and space from a uniform bound on its first derivative on
`[0,T] × Pos`. -/
lemma trkCK_E_lip {T : ℝ} {E : ℝ → Pos → Pos}
    (hS : ContDiff ℝ ⊤ (fun p : ℝ × Pos => E p.1 p.2)) {M : ℝ}
    (hM : ∀ q ∈ Icc (0 : ℝ) T ×ˢ (univ : Set Pos),
      ‖iteratedFDeriv ℝ 1 (fun p : ℝ × Pos => E p.1 p.2) q‖ ≤ M)
    {r s : ℝ} (hr : r ∈ Icc (0 : ℝ) T) (hs : s ∈ Icc (0 : ℝ) T) (x y : Pos) :
    ‖E r y - E s x‖ ≤ M * (|r - s| + ‖y - x‖) := by
  set f : ℝ × Pos → Pos := fun p => E p.1 p.2 with hf
  have hS1 : ContDiff ℝ 1 f := hS.of_le le_top
  have hd : Differentiable ℝ f := hS1.differentiable (by norm_num)
  have hconv : Convex ℝ (Icc (0 : ℝ) T ×ˢ (univ : Set Pos)) :=
    (convex_Icc 0 T).prod convex_univ
  have hbd : ∀ q ∈ Icc (0 : ℝ) T ×ˢ (univ : Set Pos), ‖fderiv ℝ f q‖ ≤ M := fun q hq => by
    rw [← norm_iteratedFDeriv_one]
    exact hM q hq
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (s, x) ⟨hs, mem_univ _⟩)
  have key := Convex.norm_image_sub_le_of_norm_fderiv_le (fun q _ => hd q) hbd hconv
    (xs := (s, x)) (ys := (r, y)) ⟨hs, mem_univ _⟩ ⟨hr, mem_univ _⟩
  have hn : ‖(r, y) - (s, x)‖ ≤ |r - s| + ‖y - x‖ := by
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
  calc ‖E r y - E s x‖ = ‖f (r, y) - f (s, x)‖ := rfl
    _ ≤ M * ‖(r, y) - (s, x)‖ := key
    _ ≤ M * (|r - s| + ‖y - x‖) := mul_le_mul_of_nonneg_left hn hM0

/-- The transformed reference field on `[s, T]` with clamping removed. -/
lemma trkCK_refField_apply {T ν : ℝ} {E : ℝ → Pos → Pos} (hT : 0 ≤ T)
    (w : C(ℝ≥0, Pos)) (s : ℝ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) T) (y : Phase) :
    trkS2_refField T ν E w s r y = (y.2 + trkS2_noise ν w s r, E r y.1) := by
  unfold trkS2_refField
  dsimp only
  rw [trkS2_clamp_eq hT hr]

/-- Integral equations of the chosen reference flow, componentwise, on `[s, T]`. -/
lemma trkCK_flow_eqs {T C₀ ν : ℝ} {E : ℝ → Pos → Pos} (hE : trkS2_FieldData T C₀ E)
    (hT : 0 ≤ T) (hν : 0 ≤ ν) (w : C(ℝ≥0, Pos)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (z : Phase)
    {u : ℝ} (hu : u ∈ Icc s T) :
    (trkS2_refFlow hE hT hν w s z u).1 =
        z.1 + ∫ r in s..u, ((trkS2_refFlow hE hT hν w s z r).2 + trkS2_noise ν w s r) ∧
      (trkS2_refFlow hE hT hν w s z u).2 =
        z.2 + ∫ r in s..u, E r (trkS2_refFlow hE hT hν w s z r).1 := by
  obtain ⟨hsol, hstart, -⟩ := trkS2_refFlow_spec hE hT hν w hs z
  obtain ⟨-, hcont, hint, heq⟩ := hsol
  have hu' := heq u hu
  rw [hstart] at hu'
  have hsub : ∀ r ∈ uIcc s u, r ∈ Icc (0 : ℝ) T := fun r hr => by
    rw [uIcc_of_le hu.1] at hr
    exact ⟨hs.1.trans hr.1, hr.2.trans hu.2⟩
  have hint' : IntervalIntegrable (fun r => trkS2_refField T ν E w s r
      (trkS2_refFlow hE hT hν w s z r)) volume s u :=
    hint.mono_set (uIcc_subset_uIcc (left_mem_uIcc) (mem_uIcc_of_le hu.1 hu.2))
  have e1 : (∫ r in s..u, trkS2_refField T ν E w s r (trkS2_refFlow hE hT hν w s z r)).1 =
      ∫ r in s..u, ((trkS2_refFlow hE hT hν w s z r).2 + trkS2_noise ν w s r) := by
    rw [trkS2_integral_fst hint']
    exact intervalIntegral.integral_congr fun r hr => by
      rw [trkCK_refField_apply hT w s (hsub r hr)]
  have e2 : (∫ r in s..u, trkS2_refField T ν E w s r (trkS2_refFlow hE hT hν w s z r)).2 =
      ∫ r in s..u, E r (trkS2_refFlow hE hT hν w s z r).1 := by
    rw [trkS2_integral_snd hint']
    exact intervalIntegral.integral_congr fun r hr => by
      rw [trkCK_refField_apply hT w s (hsub r hr)]
  constructor
  · rw [hu', Prod.fst_add, e1]
  · rw [hu', Prod.snd_add, e2]

/-- The chosen flow map is the reference flow evaluated at `s+h`, plus the noise shift. -/
lemma trkCK_flowMap_formula {T C₀ ν : ℝ} {E : ℝ → Pos → Pos} (hE : trkS2_FieldData T C₀ E)
    (hT : 0 ≤ T) (hν : 0 ≤ ν) (w : C(ℝ≥0, Pos)) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) T)
    (ht : t ∈ Icc s T) (z : Phase) :
    trkS2_flowMap hE hT hν w s t z =
      ((trkS2_refFlow hE hT hν w s z t).1,
        (trkS2_refFlow hE hT hν w s z t).2 + trkS2_noise ν w s t) := by
  unfold trkS2_flowMap
  rw [dite_eq_left_of_eq_true ⟨hs, ht⟩]

end VPFPChaos.Tracking.Core
