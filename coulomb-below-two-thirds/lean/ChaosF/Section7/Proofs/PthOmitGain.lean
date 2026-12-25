module

public import ChaosF.Section7.Proofs.PthOmitScale
public import ChaosF.Section7.Proofs.PthScales

@[expose] public section

namespace ChaosF.Proofs

/-- The omitted-source gain absorbs the logarithmic factors in the restart allowance. -/
theorem pth_omit_gain (D Cl C₁ : ℝ) (ml m₂ : ℕ) (hD : 0 ≤ D) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ I : Step N, I.Scales → 0 ≤ I.P →
      I.P ≤ (Cl * logScale N ^ ml) * pPlus I.h N →
      D * logScale N * (C₁ * logScale N ^ m₂) ^ 2 * I.P * scTau N ^ 3 ≤
        (N : ℝ) ^ (-(1 / 100 : ℝ)) * (likelihoodScale N * I.h) := by
  obtain ⟨N₀, hsmall⟩ := pth_log_small (2 * D * C₁ ^ 2 * |Cl|) (1 / 100)
    (1 + 2 * m₂ + ml) (by norm_num)
  refine ⟨N₀, fun N hn hN I hs _ hP => ?_⟩
  have hn₂ : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0 : ℝ) < N := by linarith
  have hh : 0 < I.h := by
    rcases hs with ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ <;>
      rw [he] <;> exact Real.rpow_pos_of_pos hp _
  have hh₀ : 0 < hc I.h N := by
    unfold hc
    exact lt_min hh (mul_pos (Real.rpow_pos_of_pos hp _)
      (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hp _) _))
  have hplus : 0 ≤ pPlus I.h N :=
    mul_nonneg (Real.rpow_nonneg hp.le _) (by unfold muPlus; positivity)
  let G := logScale N
  let M := D * G * (C₁ * G ^ m₂) ^ 2
  let W := |Cl| * G ^ ml
  let V := likelihoodScale N * I.h
  have hG : 0 ≤ G := Real.log_nonneg (show 1 ≤ 2 * (N : ℝ) by linarith)
  have hM : 0 ≤ M := by unfold M; positivity
  have hW : 0 ≤ W := by unfold W; positivity
  have hV : 0 ≤ V := mul_nonneg (Real.rpow_nonneg hp.le _) hh.le
  have hbudget : I.P ≤ W * pPlus I.h N := hP.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self Cl) (pow_nonneg hG _)) hplus)
  have hdom : 2 * M * W ≤ (N : ℝ) ^ (1 / 100 : ℝ) := by
    have hR := Real.rpow_pos_of_pos hp (1 / 100 : ℝ)
    have hlog := (div_le_iff₀ hR).mp (hsmall N hn)
    calc
      _ = (2 * D * C₁ ^ 2 * |Cl|) * G ^ (1 + 2 * m₂ + ml) := by
        unfold M W
        rw [pow_add, pow_add, pow_one, pow_mul G 2 m₂, pow_right_comm G 2 m₂]
        ring
      _ ≤ 1 / 2 * (N : ℝ) ^ (1 / 100 : ℝ) := hlog
      _ ≤ _ := by linarith
  calc
    _ ≤ M * (W * pPlus I.h N) * scTau N ^ 3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbudget hM)
        (pow_nonneg (Real.rpow_nonneg hp.le _) _)
    _ = (M * W) * (pPlus I.h N * scTau N ^ 3) := by ring
    _ ≤ (M * W) * (2 * powScale (-20000) N * V) :=
      mul_le_mul_of_nonneg_left (pth_omit_scale hN I hs) (mul_nonneg hM hW)
    _ = (2 * M * W) * powScale (-20000) N * V := by ring
    _ ≤ (N : ℝ) ^ (1 / 100 : ℝ) * powScale (-20000) N * V :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdom (Real.rpow_nonneg hp.le _)) hV
    _ = _ := by
      unfold powScale
      rw [← Real.rpow_add hp]
      congr 2
      norm_num [eta]

end ChaosF.Proofs
