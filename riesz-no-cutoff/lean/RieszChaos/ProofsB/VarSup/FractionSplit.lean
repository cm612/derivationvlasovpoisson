module

public import RieszChaos.Information.PosteriorMeasure

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace RieszChaos.ProofsB

/-- Splitting a product configuration into retained and discarded coordinates
gives the product of the two block laws. -/
theorem varSup_fraction_split {N k : ℕ} (hk : k ≤ N) (μ : Measure Phase)
    [IsProbabilityMeasure μ] :
    MeasurePreserving (configSplitEquiv hk) (productMeasure μ N)
      ((productMeasure μ k).prod (productMeasure μ (N - k))) := by
  let e : ((Fin k ⊕ Fin (N - k)) → Phase) ≃ᵐ Config N :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin N => Phase) (configSplitIndexEquiv hk)
  have he : MeasurePreserving e (Measure.pi (fun _ : Fin k ⊕ Fin (N - k) => μ))
      (productMeasure μ N) :=
    measurePreserving_piCongrLeft (fun _ : Fin N => μ) (configSplitIndexEquiv hk)
  have hsplit := measurePreserving_sumPiEquivProdPi
    (fun _ : Fin k ⊕ Fin (N - k) => μ)
  exact hsplit.comp (MeasurePreserving.symm e he)

/-- The total of a one-coordinate observable splits into the retained and
discarded block totals. -/
theorem varSup_fraction_sum {E : Type*} [AddCommMonoid E] {N k : ℕ}
    (hk : k ≤ N) (a : Phase → E) (z : Config N) :
    (∑ i, a (z i)) = (∑ i, a ((configSplitEquiv hk z).1 i)) +
      (∑ i, a ((configSplitEquiv hk z).2 i)) := by
  calc
    (∑ i, a (z i)) = ∑ j : Fin k ⊕ Fin (N - k), a (z (configSplitIndexEquiv hk j)) :=
      Fintype.sum_equiv (configSplitIndexEquiv hk).symm _ _ (fun i => by simp)
    _ = _ := by
      rw [Fintype.sum_sum_type]
      rfl

end RieszChaos.ProofsB
