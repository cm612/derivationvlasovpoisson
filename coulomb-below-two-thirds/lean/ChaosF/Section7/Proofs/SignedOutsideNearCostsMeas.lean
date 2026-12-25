module
public import ChaosF.Section7.Proofs.SignedLinearOutsideMeas

@[expose] public section
namespace ChaosF.S7
open MeasureTheory S6

/-- Measurability of the two non-linear outside-source objectives
used together with the linear one. -/
theorem signed_outside_near_costs_meas {N m : ℕ}
    (w : (Fin (m+1) → Fin N) → (Fin (m+1) → Phase) → ℝ)
    (hw : ∀ t, Measurable (w t)) (X : Phase → Phase → Phase)
    (hX : Measurable (Function.uncurry X)) (μ : Measure Phase) [IsProbabilityMeasure μ] (p : ℝ) :
    open Classical in
    let I := Finset.univ.filter (fun t : Fin (m+1) → Fin N => Function.Injective t)
    let f := fun (Z : Fin N → Phase) i j => rproj p (X (Z i) (Z j))-∫ u, rproj p (X (Z i) u) ∂μ
    let g := fun (Z : Fin N → Phase) i j => if p < ‖X (Z i) (Z j)‖ then p else 0
    Measurable (fun Z => ∑ t∈I, w t (Z ∘ t)*
        signedHuber p ‖(2:ℝ) • (∑ j∈Finset.univ \ Finset.univ.image t, f Z (t 0) j)‖) ∧
    Measurable (fun Z => ∑ t∈I, w t (Z ∘ t)*
        (∑ j∈Finset.univ \ Finset.univ.image t, g Z (t 0) j)) := by
  classical
  dsimp only
  have hwt (t : Fin (m+1) → Fin N) : Measurable (fun Z : Fin N → Phase => w t (Z ∘ t)) :=
    (hw t).comp (measurable_pi_lambda (fun j => measurable_pi_apply (t j)))
  have hM := signed_near_clipped_mean_measurable X hX μ p
  have hp : Measurable (rproj p) := by
    unfold rproj
    exact (measurable_const.min (measurable_const.div continuous_norm.measurable)).smul measurable_id
  have hx (i j : Fin N) : Measurable (fun Z : Fin N → Phase => X (Z i) (Z j)) := by
    change Measurable (Function.uncurry X ∘ fun Z : Fin N → Phase => (Z i,Z j))
    exact hX.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  constructor
  · apply Finset.measurable_sum
    intro t _
    refine (hwt t).mul ((signed_huber_continuous p).measurable.comp ?_)
    change Measurable ((fun _ : Fin N → Phase => (2:ℝ)) • fun Z : Fin N → Phase =>
      ∑ j∈Finset.univ \ Finset.univ.image t,
        (rproj p (X (Z (t 0)) (Z j))-∫ u, rproj p (X (Z (t 0)) u) ∂μ))
    refine measurable_const.smul (Finset.measurable_sum _ (fun j _ => ?_))
    have hu : Measurable (fun Z : Fin N → Phase => rproj p (X (Z (t 0)) (Z j))) :=
      hp.comp (hx (t 0) j)
    exact hu.sub (hM.comp (measurable_pi_apply (t 0)))
  · apply Finset.measurable_sum
    intro t _
    exact (hwt t).mul (Finset.measurable_sum _ (fun j _ => Measurable.ite
      (measurableSet_lt measurable_const (hx (t 0) j).norm) measurable_const measurable_const))

end ChaosF.S7
