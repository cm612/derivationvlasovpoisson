module

public import RieszChaos.ProofsB.E3.RowProof
public import RieszChaos.ProofsB.ECKernelRep

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.E3

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.M6

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

/-- `Pkernel` form of the first row estimate of TeX 3146. -/
theorem eq_softgrad_row_Pkernel
    (D : ExactCoulombSetup σ T0 χ f)
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s T, ∀ t' ∈ Set.Icc t T,
        rowSupL2 (vlasovMeasure f 0) (qKernelD D N s t t') ≤
          C * min (Real.sqrt ((t' - t) * (1 + Real.log (1 / softCutoffScale σ N))))
            ((t' - t) / Real.sqrt (softCutoffScale σ N)) := by
  obtain ⟨C, hC0, hC⟩ := eq_softgrad_row D.base D.frame hTpos hT
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hC, Filter.eventually_ge_atTop 1] with N hCN hN
  intro s hs t ht Tau hTau
  have hs0 : 0 ≤ s := hs.1
  have hst : s ≤ t := ht.1
  have htTau : t ≤ Tau := hTau.1
  have hTauT : Tau ≤ T := hTau.2
  have hTT0 : T ≤ T0 := hT
  have hsS : s ∈ softTimeInterval T0 := ⟨hs0, le_trans (le_trans hst htTau) (le_trans hTauT hTT0)⟩
  have htS : t ∈ softTimeInterval T0 :=
    ⟨le_trans hs0 hst, le_trans htTau (le_trans hTauT hTT0)⟩
  have hTauS : Tau ∈ softTimeInterval T0 := ⟨le_trans (le_trans hs0 hst) htTau, le_trans hTauT hTT0⟩
  have heq : qKernelD D N s t Tau = qKernel D.base D.frame N s t Tau := by
    funext z z'
    simp only [qKernelD, qKernel]
    rw [exactCoulomb_Pkernel_eq_canon D hN hsS hTauS z z',
      exactCoulomb_Pkernel_eq_canon D hN hsS htS z z']
  rw [heq]
  exact hCN s hs t ht Tau hTau

end RieszChaos.ProofsB.E3
