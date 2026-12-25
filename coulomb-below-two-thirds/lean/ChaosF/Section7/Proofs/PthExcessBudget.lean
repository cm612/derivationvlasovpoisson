module

public import ChaosF.Section7.Proofs.PthExcessTerms
public import ChaosF.Section7.Proofs.PthExcessRates
public import ChaosF.Section7.Proofs.PthExcessBase

/-! # Summing the marker excess bounds at either restart scale -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Classical

theorem pth_excess_budget {N : ℕ} (hN : 2 ≤ N) (L : Restart N)
    (hl : L.Outer ∨ L.InnerL) (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    let B := N * scTau N * scRho N * L.f'
    let J := pth_excess_J L
    let g := powScale (-2000) N * (likelihoodScale N * L.I.h)
    (L.h' ^ 3 / scTau N + J * pth_excess_floor L) * (Λ * B) +
      pth_excess_factor L * (Λ * (B * (charge N / scRf N))) +
      J * (Λ * (B * L.sq) + Λ * (Λ * (N * scRho N * charge N)) +
        Λ * (B * (charge N / scRf N * (L.h' / scTau N)))) ≤ 10 * (Λ + Λ ^ 2) * g := by
  intro B J g
  obtain ⟨hpairOut, hsq, hratio, hcount, hsize, hpairIn⟩ := pth_excess_rates hN L hl
  have hbase := pth_excess_base hN L hl
  have hfloor : J * (B * pth_excess_floor L) ≤ 4 * g := by
    unfold pth_excess_floor
    split_ifs with ho
    · exact hbase.2 ho
    · exact hbase.1 (hl.resolve_left ho)
  have hpair : pth_excess_factor L * (B * (charge N / scRf N)) ≤ g := by
    unfold pth_excess_factor
    split_ifs with ho
    · rwa [one_mul]
    · exact hpairIn (hl.resolve_left ho)
  have hh : 0 ≤ L.I.h := by
    rcases hl with ho | hi
    · rw [ho.1]
      exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    · rw [hi.1]
      exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hg : 0 ≤ g := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hh)
  change J * (B * L.sq) ≤ g at hsq
  change J * (B * (charge N / scRf N * (L.h' / scTau N))) ≤ g at hratio
  change J * (N * scRho N * charge N) ≤ g at hcount
  change B * (L.h' ^ 3 / scTau N) ≤ g at hsize
  linarith only [mul_le_mul_of_nonneg_left hsq hΛ, mul_le_mul_of_nonneg_left hratio hΛ,
    mul_le_mul_of_nonneg_left hpair hΛ, mul_le_mul_of_nonneg_left hfloor hΛ,
    mul_le_mul_of_nonneg_left hsize hΛ, mul_le_mul_of_nonneg_left hcount (sq_nonneg Λ),
    mul_nonneg hΛ hg, mul_nonneg (sq_nonneg Λ) hg]

end ChaosF.Proofs
