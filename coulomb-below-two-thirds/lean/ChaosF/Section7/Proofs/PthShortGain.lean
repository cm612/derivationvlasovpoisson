module

public import ChaosF.Section7.Proofs.PthShortScale
public import ChaosF.Section7.Proofs.PthScales

@[expose] public section

namespace ChaosF.Proofs

/-- The omitted-source gain absorbs the logarithmic factors in the restart allowance. -/
theorem pth_short_gain (D Cl : ℝ) (ml m : ℕ) (hD : 0 ≤ D) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ I : Step N, I.Scales → 0 ≤ I.P →
      I.P ≤ (Cl * logScale N ^ ml) * pPlus I.h N →
      ∀ X : ℝ, 0 ≤ X → pPlus I.h N * X ≤ 6 * powScale (-20000) N * (likelihoodScale N * I.h) →
      D * logScale N ^ m * I.P * X ≤
        (N : ℝ) ^ (-(1 / 100 : ℝ)) * (likelihoodScale N * I.h) := by
  obtain ⟨N₀, hsmall⟩ := pth_log_small (6 * D * |Cl|) (1 / 100)
    (m + ml) (by norm_num)
  refine ⟨N₀, fun N hn hN I hs _ hP X hX hXs => ?_⟩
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
  let M := D * G ^ m
  let W := |Cl| * G ^ ml
  let V := likelihoodScale N * I.h
  have hG : 0 ≤ G := Real.log_nonneg (show 1 ≤ 2 * (N : ℝ) by linarith)
  have hM : 0 ≤ M := by unfold M; positivity
  have hW : 0 ≤ W := by unfold W; positivity
  have hV : 0 ≤ V := mul_nonneg (Real.rpow_nonneg hp.le _) hh.le
  have hbudget : I.P ≤ W * pPlus I.h N := hP.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self Cl) (pow_nonneg hG _)) hplus)
  have hdom : 6 * M * W ≤ (N : ℝ) ^ (1 / 100 : ℝ) := by
    have hR := Real.rpow_pos_of_pos hp (1 / 100 : ℝ)
    have hlog := (div_le_iff₀ hR).mp (hsmall N hn)
    calc
      _ = (6 * D * |Cl|) * G ^ (m + ml) := by
        unfold M W
        rw [pow_add]
        ring
      _ ≤ 1 / 2 * (N : ℝ) ^ (1 / 100 : ℝ) := hlog
      _ ≤ _ := by linarith
  calc
    _ ≤ M * (W * pPlus I.h N) * X :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbudget hM)
        hX
    _ = (M * W) * (pPlus I.h N * X) := by ring
    _ ≤ (M * W) * (6 * powScale (-20000) N * V) :=
      mul_le_mul_of_nonneg_left hXs (mul_nonneg hM hW)
    _ = (6 * M * W) * powScale (-20000) N * V := by ring
    _ ≤ (N : ℝ) ^ (1 / 100 : ℝ) * powScale (-20000) N * V :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdom (Real.rpow_nonneg hp.le _)) hV
    _ = _ := by
      unfold powScale
      rw [← Real.rpow_add hp]
      congr 2
      norm_num [eta]

end ChaosF.Proofs
