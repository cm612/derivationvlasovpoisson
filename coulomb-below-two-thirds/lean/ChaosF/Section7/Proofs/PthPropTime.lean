module

public import ChaosF.Section7.Proofs.PthRegularFlow
public import ChaosF.Section7.Proofs.PthCompareSelect

/-! # Time and logarithmic scales for the propagated errors -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7

theorem pth_prop_time {N : ℕ} (hN : 2 ≤ N) (L : Restart N)
    (hlevel : L.Outer ∨ L.InnerL) :
    0 < L.Ltime ∧ L.Ltime ≤ L.I.h ∧ L.Ltime ≤ L.ℓ ∧ L.Ltime ≤ scTau N ∧
    L.I.h ≤ sch1 N ∧ scd1 N ≤ L.I.d := by
  obtain ⟨hh,hhℓ,hℓτ,_⟩ := pth_regular_flow_scales hN L hlevel
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp := zero_lt_one.trans_le hn
  have h₁ : 0 < sch1 N := Real.rpow_pos_of_pos hp _
  have hℓ := hh.trans_le hhℓ
  have hτ := hℓ.trans_le hℓτ
  have ht : L.Ltime ≤ L.I.h := by
    rw [Restart.Ltime, div_le_iff₀ hτ]
    rcases hlevel with h|h
    · rw [h.1,h.2.2.1,mul_comm]
    · rw [h.1,h.2.2.1,sch1,scH,scTau,powScale,powScale,powScale,
        ← Real.rpow_add hp, ← Real.rpow_add hp]
      apply Real.rpow_le_rpow_of_exponent_le hn
      norm_num [eta]
  refine ⟨div_pos (mul_pos hℓ h₁) hτ,ht,ht.trans hhℓ,ht.trans (hhℓ.trans hℓτ),?_⟩
  rcases hlevel with h|h
  · exact ⟨h.1.le,h.2.1.ge⟩
  · rw [h.1,h.2.1]
    constructor <;> apply Real.rpow_le_rpow_of_exponent_le hn <;> norm_num [eta]

end ChaosF.Proofs
