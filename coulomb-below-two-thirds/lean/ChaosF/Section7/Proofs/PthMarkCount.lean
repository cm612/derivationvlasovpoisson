module

public import ChaosF.Section7.RestartDefs

@[expose] public section

namespace ChaosF.Proofs
open S6 S7 Set MeasureTheory

variable {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (χ : ℝ → ℝ)
variable {κ c₀ c Λ₀ Λ Λ₁ : ℝ} {m₁ : ℕ} {S₀ S : Finset (Fin N)}
  {U : Fin N → ℝ → Pos}

/-- Each omitted label contributes at least one to the contact-list budget. -/
theorem pth_mark_complement (h : PathData F L Z U χ κ c₀ c Λ₀ Λ Λ₁ m₁ S₀ S)
    (ht : L.I.InTime F.E.T) (hh : 0 < L.I.h) :
    (S₀ᶜ.card : ℝ) ≤ Λ₀ * L.I.P := by
  calc
    _ = ∑ j ∈ S₀ᶜ, (1 : ℝ) := by simp
    _ ≤ ∑ j ∈ S₀ᶜ, (1 + ‖(Z L.I.a j).2‖ + ‖(Z L.I.b j).2‖ +
        L.I.h⁻¹ * ∫ u in L.I.a..L.I.b, ‖(Z u j).2‖) := by
      apply Finset.sum_le_sum
      intro j _
      have hg : 0 ≤ ∫ u in L.I.a..L.I.b, ‖(Z u j).2‖ :=
        intervalIntegral.integral_nonneg ht.order fun _ _ => norm_nonneg _
      linarith [norm_nonneg (Z L.I.a j).2, norm_nonneg (Z L.I.b j).2,
        mul_nonneg (inv_nonneg.mpr hh.le) hg]
    _ ≤ _ := h.list.contact.omitted

/-- The omitted partners at a given label fit within the restart's allowance. -/
theorem pth_mark_count (h : PathData F L Z U χ κ c₀ c Λ₀ Λ Λ₁ m₁ S₀ S)
    (ht : L.I.InTime F.E.T) (hh : 0 < L.I.h) (hΛ : 0 ≤ Λ₀) (i : Fin N) :
    ((S₀ᶜ.erase i).card : ℝ) ≤ Λ₀ ^ 2 * pPlus L.I.h N := by
  calc
    _ ≤ (S₀ᶜ.card : ℝ) := by exact_mod_cast Finset.card_erase_le (s := S₀ᶜ) (a := i)
    _ ≤ Λ₀ * L.I.P := pth_mark_complement F L Z χ h ht hh
    _ ≤ Λ₀ * (Λ₀ * pPlus L.I.h N) := mul_le_mul_of_nonneg_left h.ok.allow.2 hΛ
    _ = _ := by ring

end ChaosF.Proofs
