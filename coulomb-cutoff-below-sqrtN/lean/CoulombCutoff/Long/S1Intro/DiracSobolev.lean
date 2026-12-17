module

public import CoulombCutoff.Infra.Fluct.Sobolev

/-!
# A Dirac mass lies in `H^{-r}(ℝ⁶)` only for `r > 3`

Realises the remark after Theorem 4 (rev3 L329: "The condition `r > 3` is necessary even for a
single Dirac mass"; node B.1.11, R3.1.5, claim without proof in the paper).

Lean form: `H^{-r}(ℝ⁶)` is the Fourier-side space `HNeg r = L²(ℂ; (1+|ξ|²)^{-r} dξ)` (B.I7.1). The
Fourier transform of `δ_{z₀}` is the character `ξ ↦ e^{-i⟨ξ, z₀⟩}` (`phaseChar ξ z₀`, of modulus
one), so `δ_{z₀} ∈ H^{-r}` iff `∫ (1+|ξ|²)^{-r} dξ < ∞` iff `r > 3` (`dirac_memLp_hneg_iff`):
`dirac_notMem_hneg_of_le_three` is the printed necessity, `dirac_mem_hneg_of_three_lt` the
sufficiency (which is why `fluctElement` is not a junk value for `r > 3`).

Differs from the paper: stated on the Fourier side, where `H^{-r}` is defined in this formalisation;
dimension `6` of the phase space is built into `Phase`.

Main declarations: `dirac_notMem_hneg_of_le_three`, `dirac_mem_hneg_of_three_lt`,
`dirac_memLp_hneg_iff`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **`r > 3` is necessary for a Dirac mass** (rev3 L329, R3.1.5; B.1.11): for `r ≤ 3` the Fourier
transform of `δ_{z₀}` is not in `L²((1+|ξ|²)^{-r} dξ)`. -/
theorem dirac_notMem_hneg_of_le_three {r : ℝ} (hr : r ≤ 3) (z₀ : Phase) :
    ¬ MemLp (fun ξ : Phase => phaseChar ξ z₀) 2 (hNegWeight r) := by
  sorry

/-- For `r > 3` the Fourier transform of `δ_{z₀}` is in `L²((1+|ξ|²)^{-r} dξ)` (B.1.11). -/
theorem dirac_mem_hneg_of_three_lt {r : ℝ} (hr : 3 < r) (z₀ : Phase) :
    MemLp (fun ξ : Phase => phaseChar ξ z₀) 2 (hNegWeight r) := by
  sorry

/-- `δ_{z₀} ∈ H^{-r}(ℝ⁶)` iff `r > 3` (B.1.11). -/
theorem dirac_memLp_hneg_iff {r : ℝ} (z₀ : Phase) :
    MemLp (fun ξ : Phase => phaseChar ξ z₀) 2 (hNegWeight r) ↔ 3 < r := by
  sorry

end CoulombCutoff
