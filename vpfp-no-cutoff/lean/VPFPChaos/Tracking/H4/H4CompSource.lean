module

public import VPFPChaos.Tracking.H4.H4Support
public import VPFPChaos.Tracking.Interface.H4
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# H4 comparison source integrands

This file defines the abstract source term and integrand appearing in the integrated
`Y_k` inequality of the H4 interface, and proves the elementary arithmetic bound for
the `k = 0` branch on the superlevel region.

Main declarations: `trkH4_compSource`, `trkH4_compIntegrand`, `trkH4_k0_source_le`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

/-- The source term in the integrated `Y_k` inequality of the H4 interface, written
for an abstract family `Y : ℕ → ℝ → ℝ`. -/
noncomputable def trkH4_compSource
    (C N ν α a B : ℝ) (q : ℕ) (U g1 g2 : ℝ → ℝ) (Y : ℕ → ℝ → ℝ) (k : ℕ) (v : ℝ) : ℝ :=
  if k = 0 then
    C * N * |α| * a * g1 v * Y 2 v + C * N * ν * α ^ 2 * g2 v * Y 1 v
  else
    C * (k : ℝ) * (1 + (q : ℝ) * B ^ 2 / ν + |α| * B * U v) * Y k v
      + C * (k : ℝ) * ((q : ℝ) * a ^ 2 / ν) * ((Y (k + 1) v) ^ 2 / Y k v)
      + C * (k : ℝ) * |α| * a * U v * Y (k + 1) v
      + C * N * |α| * a * g1 v * Y (k + 2) v
      + C * N * ν * α ^ 2 * g2 v * Y (k + 1) v

/-- The integrand multiplied by `q Y_k^{q-1}` in `trkH4_Yineq`. -/
noncomputable def trkH4_compIntegrand
    (C N ν α a B : ℝ) (q : ℕ) (U g1 g2 : ℝ → ℝ) (Y : ℕ → ℝ → ℝ) (k : ℕ) (v : ℝ) : ℝ :=
  (q : ℝ) * (Y k v) ^ (q - 1) *
    trkH4_compSource C N ν α a B q U g1 g2 Y k v

/-- Arithmetic bound for the `k = 0` source branch at a single time. -/
theorem trkH4_k0_source_le
    {C N ν α a g1 g2 Y0 Y1 Y2 C2 eL e2L : ℝ} {q : ℕ}
    (hN : 0 ≤ N) (hν : 0 ≤ ν) (ha : 0 ≤ a) (hg1 : 0 ≤ g1) (hg2 : 0 ≤ g2)
    (hY0 : 0 ≤ Y0)
    (hC : 0 ≤ C) (hq : 0 ≤ (q : ℝ)) (hq1 : 1 ≤ q)
    (hY1le : Y1 ≤ eL * Y0) (hY2le : Y2 ≤ e2L * Y0)
    (hCeL : C * eL ≤ C2) (hCe2L : C * e2L ≤ C2) :
    (q : ℝ) * Y0 ^ (q - 1) *
        (C * N * |α| * a * g1 * Y2 + C * N * ν * α ^ 2 * g2 * Y1)
      ≤ (q : ℝ) * (C2 * N * (|α| * a * g1 + ν * α ^ 2 * g2)) * Y0 ^ q := by
  have h1 : C * N * |α| * a * g1 * Y2 ≤ C2 * N * |α| * a * g1 * Y0 := by
    have hcoef : 0 ≤ N * |α| * a * g1 := by positivity
    calc C * N * |α| * a * g1 * Y2
        = (N * |α| * a * g1) * (C * Y2) := by ring
      _ ≤ (N * |α| * a * g1) * (C * (e2L * Y0)) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY2le hC) hcoef
      _ = (C * e2L) * (N * |α| * a * g1 * Y0) := by ring
      _ ≤ C2 * (N * |α| * a * g1 * Y0) := by
          exact mul_le_mul_of_nonneg_right hCe2L (by positivity)
      _ = C2 * N * |α| * a * g1 * Y0 := by ring
  have h2 : C * N * ν * α ^ 2 * g2 * Y1 ≤ C2 * N * ν * α ^ 2 * g2 * Y0 := by
    have hcoef : 0 ≤ N * ν * α ^ 2 * g2 := by positivity
    calc C * N * ν * α ^ 2 * g2 * Y1
        = (N * ν * α ^ 2 * g2) * (C * Y1) := by ring
      _ ≤ (N * ν * α ^ 2 * g2) * (C * (eL * Y0)) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY1le hC) hcoef
      _ = (C * eL) * (N * ν * α ^ 2 * g2 * Y0) := by ring
      _ ≤ C2 * (N * ν * α ^ 2 * g2 * Y0) := by
          exact mul_le_mul_of_nonneg_right hCeL (by positivity)
      _ = C2 * N * ν * α ^ 2 * g2 * Y0 := by ring
  have hsum : C * N * |α| * a * g1 * Y2 + C * N * ν * α ^ 2 * g2 * Y1 ≤
      C2 * N * (|α| * a * g1 + ν * α ^ 2 * g2) * Y0 := by
    calc C * N * |α| * a * g1 * Y2 + C * N * ν * α ^ 2 * g2 * Y1
        ≤ C2 * N * |α| * a * g1 * Y0 + C2 * N * ν * α ^ 2 * g2 * Y0 :=
          add_le_add h1 h2
      _ = C2 * N * (|α| * a * g1 + ν * α ^ 2 * g2) * Y0 := by ring
  have hfac : 0 ≤ (q : ℝ) * Y0 ^ (q - 1) :=
    mul_nonneg hq (pow_nonneg hY0 _)
  have hmain := mul_le_mul_of_nonneg_left hsum hfac
  have hpow : Y0 ^ (q - 1) * Y0 = Y0 ^ q := by
    rw [← pow_succ, Nat.sub_add_cancel hq1]
  calc (q : ℝ) * Y0 ^ (q - 1) *
        (C * N * |α| * a * g1 * Y2 + C * N * ν * α ^ 2 * g2 * Y1)
      ≤ (q : ℝ) * Y0 ^ (q - 1) *
          (C2 * N * (|α| * a * g1 + ν * α ^ 2 * g2) * Y0) := hmain
    _ = (q : ℝ) * (C2 * N * (|α| * a * g1 + ν * α ^ 2 * g2)) * Y0 ^ q := by
        calc (q : ℝ) * Y0 ^ (q - 1) *
              (C2 * N * (|α| * a * g1 + ν * α ^ 2 * g2) * Y0)
            = (q : ℝ) * (C2 * N * (|α| * a * g1 + ν * α ^ 2 * g2)) *
                (Y0 ^ (q - 1) * Y0) := by ring
          _ = (q : ℝ) * (C2 * N * (|α| * a * g1 + ν * α ^ 2 * g2)) * Y0 ^ q := by
              rw [hpow]


end VPFPChaos.Tracking.H4
