module

public import ChaosF.Section7.Proofs.ArrMonotone

/-! # Monotonicity of the array tests in their output constants -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set

variable {N : ℕ} {F : Pred} {L : Restart N} {χ : ℝ → ℝ} {back : Bool} {Z : Config N}
  {Y : Fin N→Fin N→ℝ→Pos} {κ Λ A B c d : ℝ} {S₀ S : Finset (Fin N)}

private theorem arr_tau_nonneg (N : ℕ) : 0 ≤ scTau N := by unfold scTau powScale; positivity
private theorem arr_rho_nonneg (N : ℕ) : 0 ≤ scRho N := by unfold scRho powScale; positivity
private theorem arr_charge_nonneg (N : ℕ) : 0 ≤ charge N := by unfold charge; positivity
private theorem arr_ff_nonneg (N : ℕ) : 0 ≤ ff N := by
  have := arr_tau_nonneg N
  unfold ff
  positivity

theorem w1_hat_visits_mono (hh : 0 ≤ L.I.h) (hab : A ≤ B)
    (h : Visits F L back Z Y κ A S) :
    Visits F L back Z Y κ B S := by
  have ht := arr_tau_nonneg N
  refine ⟨h.speed,fun i hi => (h.degree i hi).trans hab,?_,?_,?_⟩
  · intro z hz
    have hz₀ : 0 ≤ z := (show 0 ≤ F.E.ε N by unfold Env.ε coreRadius; positivity).trans hz.1
    exact (h.sum z hz).trans (mul_le_mul_of_nonneg_right hab (by positivity))
  · intro z hz
    exact (h.square z hz).trans (mul_le_mul_of_nonneg_right hab ht)
  · intro z hz x
    exact (h.ball z hz x).trans (mul_le_mul_of_nonneg_right hab (by positivity))

theorem w1_hat_tubes_mono (hh : 0 ≤ L.I.h) (hab : A ≤ B)
    (h : Tubes F L back Z Y κ A S) :
    Tubes F L back Z Y κ B S := by
  have ht := arr_tau_nonneg N
  have hf := arr_ff_nonneg N
  have hq := arr_charge_nonneg N
  have hf₀ : 0 ≤ scRf N := by unfold scRf powScale; positivity
  have hmin (u : ℝ) : 0 ≤ min 1 (u^4) := le_min zero_le_one (by positivity)
  refine ⟨?_,?_,fun i hi => (h.row i hi).trans hab,fun k => (h.col k).trans hab,?_⟩
  · intro w y u t₁ t₂ h₁ h₂ h₃ h₄ h₅ h₆ h₇
    have := hmin u
    exact (h.coarse w y u t₁ t₂ h₁ h₂ h₃ h₄ h₅ h₆ h₇).trans
      (mul_le_mul_of_nonneg_right hab (by positivity))
  · intro z hz w y u t₁ t₂ h₁ h₂ h₃ h₄ h₅ h₆
    have hy₀ := hf₀.trans h₅
    have := hmin u
    refine (h.weighted z hz w y u t₁ t₂ h₁ h₂ h₃ h₄ h₅ h₆).trans
      (mul_le_mul_of_nonneg_right hab ?_)
    split_ifs <;> positivity
  · intro z hz x y u h₁ h₂ h₃ h₄
    have := hmin u
    exact (h.sparse z hz x y u h₁ h₂ h₃ h₄).trans
      (mul_le_mul_of_nonneg_right hab (by positivity))


end ChaosF.Proofs
