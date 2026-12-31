module

public import VPFPChaos.Tracking.X2.ZStarAssembly

/-!
# X2 `Z_*`: the interface moment theorem

This file assembles `trkX2_Zstar_lpNorm_sampleLaw_le` into the exact interface
statement `trkX2ZMoments` (bounded moments of `Z_*` for every finite real
order `r ≥ 1`, uniformly in `N, ν, fIn, W, E, γ`).  The shared scales
`trkX2Shared` (with `D_*`) are not claimed here; this proves the `Z_*` conjunct.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open CoulombCutoff MeasureTheory ProbabilityTheory Set Classical
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- **Bounded moments of `Z_*`** (the `trkX2ZMoments` conjunct of X2). -/
theorem trkX2_Zstar_moments_proved : trkX2ZMoments := by
  intro T C0 m κ hT hm hκ
  refine ⟨1, by norm_num, 1, by norm_num, ?_⟩
  intro r hr
  let n : ℕ := Nat.ceil r
  let lam : ℝ := 216 * C0 * trkX2_velInt κ * (1 : ℝ) ^ (3 / 2 : ℝ)
  let A : ℝ := (max 1 lam) ^ ((2 * n + 1) ^ 2)
  let B : ℝ := A * (trkX2_tupleCountConst n : ℝ)
  let C : ℝ := (B + 1) ^ (1 / r)
  have hmax1 : (1 : ℝ) ≤ max 1 lam := le_max_left _ _
  have hA0 : 0 ≤ A := pow_nonneg (le_trans zero_le_one hmax1) _
  have hB0 : 0 ≤ B := mul_nonneg hA0 (Nat.cast_nonneg _)
  have hCpos : 0 < C := by
    apply Real.rpow_pos_of_pos
    linarith
  refine ⟨C, hCpos, ?_⟩
  intro N ν hN hRange fIn W E γ hData
  haveI hWprob : IsProbabilityMeasure W := hData.wiener.isProbabilityMeasure
  have hC0 : 0 < C0 := trkX2_C0_pos hData.nonneg hData.mass hData.bound
  have hbound := trkX2_Zstar_lpNorm_sampleLaw_le (fIn := fIn) (C0 := C0)
    (m := m) (κ := κ) (c := 1) (N := N) (W := W)
    (by norm_num) hN hData.measurable hData.nonneg hData.mass hC0 hm hκ
    hData.bound hr
  simpa [C, B, A, lam, n] using hbound

end VPFPChaos.Tracking.X2
