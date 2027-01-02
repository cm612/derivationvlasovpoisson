module

public import VPFPChaos.Tracking.H4.H4Support

/-!
# Pointwise source bound for the integral barrier (item B, part 2)

For `k > 0` the source of `Y_k^q` is bounded by `q (k l' + j') Y_k^q` once `Y_{k+1}`, `Y_{k+2}`
are bounded by the descending hypothesis. This is the algebra used in `FExp.lean`.
Main declaration: `trkH4f_pos_bound`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open MeasureTheory Set Filter

/-- Pointwise bound of the `k > 0` source by the barrier rate, for `Y_k > 0`. -/
theorem trkH4f_pos_bound
    {C N ν α a B U g1 g2 lx lstar k Yk Y1 Y2 C1 C2 : ℝ} {q : ℕ}
    (hC1 : 1 ≤ C) (hq1 : 1 ≤ q) (hk : 0 ≤ k) (hN : 0 ≤ N) (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hU : 0 ≤ U) (hg1 : 0 ≤ g1) (hg2 : 0 ≤ g2) (hν : 0 < ν) (hYk : 0 < Yk)
    (hY1 : 0 ≤ Y1) (hY2 : 0 ≤ Y2) (hlstar : 0 ≤ lstar) (hl : lx ≤ lstar)
    (hY1le : Y1 ≤ Real.exp lx * Yk) (hY2le : Y2 ≤ Real.exp (2 * lx) * Yk)
    (hqB : (q : ℝ) * B ^ 2 / ν ≤ 1)
    (hsmall : (q : ℝ) * a ^ 2 * Real.exp (2 * lstar) / ν ≤ 1)
    (h3C : 3 * C < C1)
    (hC1cond : C * (1 + (q : ℝ) * B ^ 2 / ν) < C1)
    (hC2cond : 3 * C * Real.exp (2 * lstar) < C2) :
    (q : ℝ) * Yk ^ (q - 1) *
        (C * k * (1 + (q : ℝ) * B ^ 2 / ν + |α| * B * U) * Yk
          + C * k * ((q : ℝ) * a ^ 2 / ν) * (Y1 ^ 2 / Yk)
          + C * k * |α| * a * U * Y1
          + C * N * |α| * a * g1 * Y2
          + C * N * ν * α ^ 2 * g2 * Y1)
      ≤ (q : ℝ) * (k * (C1 + C2 * |α| * (B + a) * U)
          + C2 * N * (|α| * a * g1 + ν * α ^ 2 * g2)) * Yk ^ q := by
  have hsrc := VPFPChaos.Tracking.P4.trkH4_source_le (C := C) (q := (q : ℝ)) (a := a)
    (B := B) (U := U) (g1 := g1) (g2 := g2) (N := N) (ν := ν) (l := lx) (lstar := lstar)
    (α := α) (k := k) (Y := Yk) (Y1 := Y1) (Y2 := Y2) (C1 := C1) (C2 := C2)
    hC1 (Nat.cast_nonneg q) hk hN ha hB hU hg1 hg2 hν hYk hY1 hY2 hlstar hl hY1le hY2le
    hqB hsmall h3C hC1cond hC2cond
  have hfac : 0 ≤ (q : ℝ) * Yk ^ (q - 1) := mul_nonneg (Nat.cast_nonneg q) (pow_nonneg hYk.le _)
  have hpowY : Yk ^ (q - 1) * Yk = Yk ^ q := by
    rw [← pow_succ, Nat.sub_add_cancel hq1]
  calc (q : ℝ) * Yk ^ (q - 1) *
        (C * k * (1 + (q : ℝ) * B ^ 2 / ν + |α| * B * U) * Yk
          + C * k * ((q : ℝ) * a ^ 2 / ν) * (Y1 ^ 2 / Yk)
          + C * k * |α| * a * U * Y1
          + C * N * |α| * a * g1 * Y2
          + C * N * ν * α ^ 2 * g2 * Y1)
      ≤ (q : ℝ) * Yk ^ (q - 1) *
          ((k * (C1 + C2 * |α| * (B + a) * U)
            + C2 * N * (|α| * a * g1 + ν * α ^ 2 * g2)) * Yk) :=
        mul_le_mul_of_nonneg_left hsrc hfac
    _ = (q : ℝ) * (k * (C1 + C2 * |α| * (B + a) * U)
          + C2 * N * (|α| * a * g1 + ν * α ^ 2 * g2)) * (Yk ^ (q - 1) * Yk) := by ring
    _ = (q : ℝ) * (k * (C1 + C2 * |α| * (B + a) * U)
          + C2 * N * (|α| * a * g1 + ν * α ^ 2 * g2)) * Yk ^ q := by rw [hpowY]

end VPFPChaos.Tracking.H4.Close
