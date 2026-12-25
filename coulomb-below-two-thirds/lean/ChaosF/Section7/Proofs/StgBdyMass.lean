module

public import ChaosF.Section7.Proofs.TclFibre

/-! # Point B2 (ii): the fibre mass of a boundary pair (Job STG, tripbrief part 3, point K2)

`stg_bdy_mass_fibre`: for a fixed pivot mark `w₀`, the marks `w` whose reference paths come within `2y` in position and
`4u` in velocity during a window `[t₁,t₂]` of length `≥ y/(2u)` have mass `≤ C (t₂-t₁) y² u⁴`. This is `tcl_fibre'`
with `U min(1,U³) ≤ U⁴`.
-/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory Classical S6 S7
open scoped ENNReal

/-- **Fibre mass** (point B2 (ii)): the mass of the marks that visit the pivot within `(2y, 4u)` in a window. -/
theorem stg_bdy_mass_fibre (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s t₁ t₂ y u : ℝ) (w₀ : Phase),
      N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → F.α ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ F.α + scTau N →
      0 < y → 0 < u → 2 * y ≤ (t₂ - t₁) * (4 * u) →
      RepulsiveChaos.markLaw F.E.f s
        {w : Phase | ∃ t ∈ Icc t₁ t₂, ‖(F.E.φ t s w₀).1 - (F.E.φ t s w).1‖ ≤ 2 * y ∧
          ‖(F.E.φ t s w₀).2 - (F.E.φ t s w).2‖ ≤ 4 * u} ≤
        ENNReal.ofReal (C * (t₂ - t₁) * y ^ 2 * u ^ 4) := by
  obtain ⟨C, hC, N₀, h⟩ := tcl_fibre' P hP Bs T pad Cf cf
  refine ⟨C * 4 * 256, by positivity, N₀, fun F N s t₁ t₂ y u w₀ hN hS h1 h2 h3 hy hu hr => ?_⟩
  refine (h F N s t₁ t₂ (2 * y) (4 * u) w₀ hN hS h1 h2 h3 (by positivity) (by positivity) hr).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hD : 0 ≤ t₂ - t₁ := sub_nonneg.2 h2
  have hmin : min 1 ((4 * u) ^ 3) ≤ (4 * u) ^ 3 := min_le_right _ _
  have hU : 0 ≤ 4 * u := by positivity
  have hprod : (4 * u) * min 1 ((4 * u) ^ 3) ≤ (4 * u) ^ 4 := by
    have := mul_le_mul_of_nonneg_left hmin hU
    nlinarith
  have hnn : 0 ≤ C * (t₂ - t₁) * (2 * y) ^ 2 := by positivity
  calc C * (t₂ - t₁) * (2 * y) ^ 2 * (4 * u * min 1 ((4 * u) ^ 3))
      ≤ C * (t₂ - t₁) * (2 * y) ^ 2 * (4 * u) ^ 4 := mul_le_mul_of_nonneg_left hprod hnn
    _ = C * 4 * 256 * (t₂ - t₁) * y ^ 2 * u ^ 4 := by ring

end ChaosF.Proofs
