module
public import ChaosF.Section7.Proofs.SignedNearCostsMeas

@[expose] public section
namespace ChaosF.S7
open MeasureTheory S6

/-- Measurability of the actual linear outside-placement cost after
fixing the list and the selected receiver cut. -/
theorem signed_linear_outside_meas {N m : ℕ}
    (w : (Fin (m+1) → Fin N) → (Fin (m+1) → Phase) → ℝ)
    (hw : ∀ t, Measurable (w t)) (X : Phase → Phase → Phase)
    (hX : Measurable (Function.uncurry X)) (μ : Measure Phase) [IsProbabilityMeasure μ] (p : ℝ) :
    open Classical in
    let I := Finset.univ.filter (fun t : Fin (m+1) → Fin N => Function.Injective t)
    Measurable (fun Z : Fin N → Phase => ∑ t∈I, w t (Z ∘ t)*
        ‖∑ j∈Finset.univ \ Finset.univ.image t,
          (rproj p (X (Z (t 0)) (Z j))-∫ u, rproj p (X (Z (t 0)) u) ∂μ)‖) := by
  classical
  dsimp only
  apply Finset.measurable_sum
  intro t _
  have hwt : Measurable (fun Z : Fin N → Phase => w t (Z ∘ t)) :=
    (hw t).comp (measurable_pi_lambda (fun j => measurable_pi_apply (t j)))
  have hM := signed_near_clipped_mean_measurable X hX μ p
  have hp : Measurable (rproj p) := by
    unfold rproj
    exact (measurable_const.min (measurable_const.div continuous_norm.measurable)).smul measurable_id
  refine hwt.mul (Measurable.norm (Finset.measurable_sum _ fun j _ => ?_))
  have hx : Measurable (fun Z : Fin N → Phase => rproj p (X (Z (t 0)) (Z j))) := by
    change Measurable (rproj p ∘ Function.uncurry X ∘ fun Z : Fin N → Phase => (Z (t 0), Z j))
    exact hp.comp (hX.comp ((measurable_pi_apply (t 0)).prodMk (measurable_pi_apply j)))
  have hm : Measurable (fun Z : Fin N → Phase => ∫ u, rproj p (X (Z (t 0)) u) ∂μ) :=
    hM.comp (measurable_pi_apply (t 0))
  exact (hx.sub hm)

end ChaosF.S7
