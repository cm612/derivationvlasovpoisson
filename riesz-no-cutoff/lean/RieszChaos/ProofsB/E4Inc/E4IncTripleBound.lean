module

public import RieszChaos.ProofsB.E4Inc.E4IncForceRowL2
public import RieszChaos.ProofsB.E4Inc.E4IncPhysicalTriple

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.E4Inc

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

/-- **Physical centred triple bound.**  With the physical row/column `L²`
bounds discharged by `regularisedForceKernel_row_sq_le` and
`regularisedForceKernel_col_sq_le`, the normalized distinct-triple sum of
`beG Q` paired with the centred regularised force kernel at cutoff `a`
satisfies, for all `0 < a ≤ 1`,
`squared L² ≤ C a⁻¹ Rg`, equivalently `L² ≤ C' a⁻¹ᐟ² ‖∇Q‖₂`. -/
theorem physIncrement_triple_centred_sq_le_of_soft {N : ℕ} (hN : 2 ≤ N)
    (D : ExactCoulombSetup σ T0 χ f)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {T s t t' : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (ht : t ∈ Set.Icc s T) (ht' : t' ∈ Set.Icc t T)
    {Mg Rg : ℝ} (hMg0 : 0 ≤ Mg) (hRg0 : 0 ≤ Rg)
    (hQg_bd : ∀ z z', ‖beG (physIncrementKernel D N s t t') z z'‖ ≤ Mg)
    (hg_int : ∫ x : Phase, ∫ y : Phase,
        ‖beG (physIncrementKernel D N s t t') x y‖ ^ 2
          ∂(vlasovMeasure f s) ∂(vlasovMeasure f s) ≤ Rg) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 0 < a → a ≤ 1 →
      ∫ W : Fin N → Phase,
          (tripleDotSum (beG (physIncrementKernel D N s t t'))
            (fun x y : Phase => regularisedForceKernel 2 χ a f s x y) N W) ^ 2
          ∂(Measure.pi fun _ : Fin N => vlasovMeasure f s) ≤
        C * a ^ (-1 : ℝ) * Rg := by
  have hs0 : s ∈ softTimeInterval T0 := ⟨hs.1, le_trans hs.2 hT⟩
  obtain ⟨Crow, hCrow0, hrow⟩ :=
    regularisedForceKernel_row_sq_le D.base.limiting D.base.hT0 D.base.cutoff
  obtain ⟨Ccol, hCcol0, hcol⟩ :=
    regularisedForceKernel_col_sq_le D.base.limiting D.base.hT0 D.base.cutoff
  let C0 : ℝ := max Crow Ccol
  have hC00 : 0 ≤ C0 := le_trans hCrow0 (le_max_left _ _)
  refine ⟨(Real.sqrt 6 + Real.sqrt 2) ^ 2 * C0, by positivity, fun a ha ha1 => ?_⟩
  have hL_row : ∀ x : Phase, ∫ z : Phase,
      ‖regularisedForceKernel 2 χ a f s x z‖ ^ 2 ∂(vlasovMeasure f s) ≤
        C0 * a ^ (-1 : ℝ) := by
    intro x
    have h := hrow a ha ha1 s hs0 x
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left Crow Ccol)
      (Real.rpow_nonneg ha.le _))
  have hL_col : ∀ z : Phase, ∫ x : Phase,
      ‖regularisedForceKernel 2 χ a f s x z‖ ^ 2 ∂(vlasovMeasure f s) ≤
        C0 * a ^ (-1 : ℝ) := by
    intro z
    have h := hcol a ha ha1 s hs0 z
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right Crow Ccol)
      (Real.rpow_nonneg ha.le _))
  exact physIncrement_triple_centred_sq_le hN D hTpos hT hs ht ht' ha hC00 hRg0
    hQg_bd hg_int hL_row hL_col

end RieszChaos.ProofsB.E4Inc
