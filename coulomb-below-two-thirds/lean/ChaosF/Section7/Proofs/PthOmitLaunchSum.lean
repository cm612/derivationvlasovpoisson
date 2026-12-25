module

public import ChaosF.Section7.Proofs.PthOmitTransport

@[expose] public section

namespace ChaosF.Proofs
open Set S6 S7

/-- The transported omitted marks from both launches obey the combined velocity budget. -/
theorem pth_omit_launch_sum {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ : ℝ) (hN : 2 ≤ N)
    (hF : ∀ b, F.Setup (L.I.from' b) P Bs T pad Cf cf N)
    {χ : ℝ → ℝ} {κ c₀ c Λ₀ Λ₁ : ℝ} {m₁ : ℕ} {S₀ S : Finset (Fin N)}
    {U : Fin N → ℝ → Pos} (h : PathData F L Z U χ κ c₀ c Λ₀ Λ Λ₁ m₁ S₀ S)
    (hΛ : 0 ≤ Λ₁) (hh : 0 < L.I.h) (b : Bool) :
    (∑ p ∈ (Finset.univ ×ˢ Sᶜ : Finset (Bool × Fin N)),
      2 * (1 + ‖(pth_omit_launch F L Z b p.1 p.2).2‖) * Λ₁) ≤
      4 * (1 + |Cf|) * Λ₁ ^ 2 * L.I.P := by
  let C := 2 * (1 + |Cf|) * Λ₁
  have hC : 0 ≤ C := by unfold C; positivity
  have hmoment (a : Bool) : (∑ k ∈ Sᶜ, (1 + ‖(Z (L.I.from' a) k).2‖)) ≤ Λ₁ * L.I.P := by
    refine le_trans (Finset.sum_le_sum fun k _ => ?_) (h.omitted a)
    apply le_add_of_nonneg_right
    exact mul_nonneg (inv_nonneg.mpr hh.le)
      (intervalIntegral.integral_nonneg h.ok.order fun _ _ => norm_nonneg _)
  have hrow (a : Bool) :
      (∑ k ∈ Sᶜ, 2 * (1 + ‖(pth_omit_launch F L Z b a k).2‖) * Λ₁) ≤ C * (Λ₁ * L.I.P) := by
    calc
      _ ≤ ∑ k ∈ Sᶜ, C * (1 + ‖(Z (L.I.from' a) k).2‖) := by
        apply Finset.sum_le_sum
        intro k _
        have ht := (pth_omit_transport F L Z P Bs T pad Cf cf Λ₀ hN hF h.ok b a k).2
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num)) hΛ).trans_eq
          (by unfold C; ring)
      _ = C * ∑ k ∈ Sᶜ, (1 + ‖(Z (L.I.from' a) k).2‖) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmoment a) hC
  rw [Finset.sum_product, Fintype.sum_bool]
  exact (add_le_add (hrow true) (hrow false)).trans_eq (by unfold C; ring)

end ChaosF.Proofs
