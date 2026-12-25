module

public import ChaosF.Section7.Proofs.PthInnerGain

/-! # The constant term in the hatted exterior error -/

@[expose] public section
namespace ChaosF.Proofs
open S6 S7 Set Finset

/-- The prefactor (Nτ^4R) has a strict polynomial margin over (p).
Only the translated weighted pair/row budget remains probabilistic. -/
theorem hat_tests_constant_scale (C : ℝ) (m : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ L : Restart N, 0 ≤ L.I.h →
      scTau N * (C * logScale N ^ m * (N * scTau N ^ 3)) * (L.I.h * scRf N) ≤
        tiny L (1000 * eta) := by
  obtain ⟨N₀, h⟩ := pth_log_small C (2010 * eta) m (by norm_num [eta])
  refine ⟨N₀, fun N hN hN₂ L hh => ?_⟩
  have hp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hb : C * logScale N ^ m ≤ (N : ℝ) ^ (2010 * eta) :=
    (div_le_one (Real.rpow_pos_of_pos hp _)).mp ((h N hN).trans (by norm_num))
  have hτ : 0 ≤ scTau N := (Real.rpow_pos_of_pos hp _).le
  have hR : 0 ≤ scRf N := (Real.rpow_pos_of_pos hp _).le
  calc
    _ = (C * logScale N ^ m) * ((N : ℝ) * scTau N ^ 4 * scRf N * L.I.h) := by ring
    _ ≤ (N : ℝ) ^ (2010 * eta) * ((N : ℝ) * scTau N ^ 4 * scRf N * L.I.h) :=
      mul_le_mul_of_nonneg_right hb (by positivity)
    _ = ((N : ℝ) ^ (2010 * eta) * ((N : ℝ) * scTau N ^ 4 * scRf N)) * L.I.h := by ring
    _ = tiny L (1000 * eta) := by
      have hx : (N : ℝ) * scTau N ^ 4 * scRf N = (N : ℝ) ^ (97305 * eta) := by
        unfold scTau scRf powScale
        rw [← Real.rpow_mul_natCast hp.le]
        conv_lhs => lhs; lhs; rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add hp, ← Real.rpow_add hp]
        congr 1
        norm_num [eta]
      rw [hx, ← Real.rpow_add hp]
      unfold tiny likelihoodScale
      rw [← mul_assoc, ← Real.rpow_add hp]
      congr 2
      ring

/-- Exact constant-error clause given the positive translated pair/row
budget. The factor `h * R` does not create a separate random event. -/
theorem hat_tests_constant_clause (C : ℝ) (m : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ (F : Pred) (L : Restart N), 0 ≤ L.I.h →
      ∀ (Z : Config N) (y : Fin N → Fin N → ℝ → Pos) (κ : ℝ) (S : Finset (Fin N)),
      (∀ z ∈ Icc (F.E.ε N) (scRho N),
        ∑ i ∈ S, ∑ j ∈ S.erase i, Ww F L false Z y κ z (Icc L.I.b L.T') i j *
          ∑ k ∈ (S.erase i).erase j, Tw F L false Z (Icc L.I.b L.T') i k ≤
            C * logScale N ^ m * (N * scTau N ^ 3)) →
      ∀ z ∈ Icc (F.E.ε N) (scRho N),
        scTau N * ∑ i ∈ S, ∑ j ∈ S.erase i, Ww F L false Z y κ z (Icc L.I.b L.T') i j *
          ∑ k ∈ (S.erase i).erase j, Tw F L false Z (Icc L.I.b L.T') i k * (L.I.h * scRf N)
          ≤ tiny L (1000 * eta) := by
  obtain ⟨N₀, h⟩ := hat_tests_constant_scale C m
  refine ⟨N₀, ?_⟩
  intro N hn hN F L hh Z y κ S hS z hz
  have hp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hτ : 0 ≤ scTau N := (Real.rpow_pos_of_pos hp _).le
  have hR : 0 ≤ scRf N := (Real.rpow_pos_of_pos hp _).le
  let W := Ww F L false Z y κ z (Icc L.I.b L.T')
  let T := Tw F L false Z (Icc L.I.b L.T')
  let d := L.I.h * scRf N
  change scTau N * (∑ i ∈ S, ∑ j ∈ S.erase i, W i j *
    ∑ k ∈ (S.erase i).erase j, T i k * d) ≤ _
  calc
    _ = scTau N * (∑ i ∈ S, ∑ j ∈ S.erase i, W i j *
        ∑ k ∈ (S.erase i).erase j, T i k) * d := by
      simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    _ ≤ scTau N * (C * logScale N ^ m * (N * scTau N ^ 3)) * d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hS z hz) hτ) (mul_nonneg hh hR)
    _ ≤ _ := h N hn hN L hh

end ChaosF.Proofs
