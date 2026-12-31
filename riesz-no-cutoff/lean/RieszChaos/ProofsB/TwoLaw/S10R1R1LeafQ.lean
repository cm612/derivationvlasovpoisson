module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S10.R1.R1LeafQ
public import RieszChaos.ProofsB.TwoLaw.ProofsBeApplyCent

/-! Version for two laws of
`RieszChaos.ProofsB.S10.R1.R1LeafQ`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S10.R1

open RieszChaos RieszChaos.ProofsB

lemma Kforce_integrable_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : GPack α T f lawN lawD)
    (hα : IsRieszExponent α) {s : ℝ} (hs : s ∈ profileTimeInterval T) (z : Phase) :
    Integrable (fun z' : Phase => Kforce α z z') (vlasovMeasure lawD s) := by
  obtain ⟨Kr, hKr0, hKr⟩ := RieszChaos.Proofs.be_K_norm_bound_gen hbase hα
  have h := (hKr s hs (position z)).1
  refine h.congr (Eventually.of_forall fun z' => ?_)
  unfold Kforce
  exact (RieszChaos.Proofs.be_K_norm_comm α (position z) (position z')).symm

lemma Kforce_lintegral_le_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : GPack α T f lawN lawD)
    (hα : IsRieszExponent α) :
    ∃ Kr : ℝ, 0 ≤ Kr ∧ ∀ s ∈ profileTimeInterval T, ∀ z : Phase,
      ∫⁻ z' : Phase, ENNReal.ofReal (Kforce α z z') ∂(vlasovMeasure lawD s) ≤
        ENNReal.ofReal Kr := by
  obtain ⟨Kr, hKr0, hKr⟩ := RieszChaos.Proofs.be_K_norm_bound_gen hbase hα
  refine ⟨Kr, hKr0, ?_⟩
  intro s hs z
  have hInt := Kforce_integrable_gen hbase hα hs z
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _ => Kforce_nonneg α z _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := (hKr s hs (position z)).2
  have hEq : (∫ z' : Phase, Kforce α z z' ∂(vlasovMeasure lawD s)) =
      ∫ z' : Phase, ‖rieszKernel α (position z' - position z)‖ ∂(vlasovMeasure lawD s) := by
    refine integral_congr_ae (Eventually.of_forall fun z' => ?_)
    unfold Kforce
    exact RieszChaos.Proofs.be_K_norm_comm α (position z) (position z')
  rw [hEq]
  exact h

end RieszChaos.ProofsB.S10.R1
