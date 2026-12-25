module

public import ChaosF.Section9.LongDefs
public import ChaosF.Section7.Proofs.PthScales

/-! The slow speed range and the small coefficient needed to absorb its error. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc eW)
open S9

lemma lngC_slow_small (A C₁ : ℝ) (hA : 0 < A) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ D : S3.Block N, ∀ U : ℝ,
      0 < U → U ≤ logScale N ^ 4 * sc eW N →
      U ≤ 1 ∧ 32*U ≤ (par D).R1 N ∧ 10*U ≤ (par D).Rflat N ∧
      2 * (A * (100*logScale N)^3) * (2048 * C₁^4 * (N:ℝ)^(-(par D).ν)) ≤ 1/8 := by
  let δ : ℝ := (3/4) * (6*eta)
  let K : ℝ := 2 * A * 100^3 * 2048 * C₁^4
  obtain ⟨N₁, h₁⟩ := pth_log_small 32 δ 4 (by norm_num [δ, eta])
  obtain ⟨N₂, h₂⟩ := pth_log_small (4*K) (6*eta) 3 (by norm_num [eta])
  refine ⟨max N₁ N₂, fun N hN hN₂ D U hU hs => ?_⟩
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN₂
  have hN₀ : (0 : ℝ) < N := by linarith
  have hN₁ : (1 : ℝ) ≤ N := by linarith
  have hδ : δ ≤ 6*eta := by norm_num [δ, eta]
  have hδW : δ ≤ -eW := by norm_num [δ, eW, eta]
  have hW : 0 < sc eW N := Real.rpow_pos_of_pos hN₀ _
  have hscale : 32 * logScale N ^ 4 ≤ sc δ N := by
    have h := h₁ N ((le_max_left _ _).trans hN)
    exact (div_le_one₀ (Real.rpow_pos_of_pos hN₀ δ)).mp (h.trans (by norm_num))
  have hflat : (par D).Rflat N = sc δ N * sc eW N := by
    unfold Sparse.Params.Rflat Sparse.Params.R1 par sc
    rw [← mul_assoc, ← Real.rpow_add hN₀]
    congr 2
    dsimp only [δ]
    ring
  have hsmall : 32 * U ≤ sc δ N * sc eW N := by
    calc
      _ ≤ 32 * (logScale N ^ 4 * sc eW N) := mul_le_mul_of_nonneg_left hs (by norm_num)
      _ = (32 * logScale N ^ 4) * sc eW N := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hscale hW.le
  have hunit : sc δ N * sc eW N ≤ 1 := by
    calc
      _ ≤ sc (-eW) N * sc eW N := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hN₁ hδW) hW.le
      _ = 1 := by unfold sc; rw [← Real.rpow_add hN₀, neg_add_cancel, Real.rpow_zero]
  refine ⟨by linarith [hsmall.trans hunit], ?_, by rw [hflat]; linarith, ?_⟩
  · exact hsmall.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hN₁ hδ) hW.le)
  · have h := h₂ N ((le_max_right _ _).trans hN)
    rw [div_eq_mul_inv, ← Real.rpow_neg hN₀.le] at h
    rw [mul_assoc, mul_assoc] at h
    change 2 * (A * (100*logScale N)^3) * (2048 * C₁^4 * (N:ℝ)^(-(6*eta))) ≤ 1/8
    rw [show 2 * (A * (100*logScale N)^3) * (2048 * C₁^4 * (N:ℝ)^(-(6*eta))) =
      K * logScale N ^ 3 * (N : ℝ) ^ (-(6*eta)) by unfold K; ring]
    linarith

end ChaosF.Proofs
