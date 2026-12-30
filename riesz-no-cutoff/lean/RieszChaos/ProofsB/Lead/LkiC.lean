module

public import RieszChaos.ProofsB.Lead.LkiB

@[expose] public section
open MeasureTheory Set Filter Topology RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
  RieszChaos.ProofsB.M6 RieszChaos.ProofsB.SoftGrad
namespace RieszChaos.ProofsB

/-- Uniform increment of the exact-Coulomb kernel in the final time (L8). -/
theorem lead_Pkernel_increment {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ s t t' : ℝ, 0 ≤ s → s ≤ t → t ≤ t' → t' ≤ T0 →
      ∀ z z' : Phase,
        |D.ops.Pkernel N s t' z z' - D.ops.Pkernel N s t z z'|
          ≤ C * (t' - t) / softCutoffScale σ N ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := lki_canon_bound D.base D.frame
  refine ⟨C, hC0, fun N hN s t t' hs0 hst htt' ht' z z' => ?_⟩
  have hsS : s ∈ softTimeInterval T0 := ⟨hs0, by linarith⟩
  have htS : t ∈ softTimeInterval T0 := ⟨by linarith, by linarith⟩
  have ht'S : t' ∈ softTimeInterval T0 := ⟨by linarith, ht'⟩
  rw [exactCoulomb_Pkernel_eq_canon D hN hsS ht'S z z',
    exactCoulomb_Pkernel_eq_canon D hN hsS htS z z']
  exact hC N hN s t t' hs0 hst htt' ht' z z'

end RieszChaos.ProofsB
