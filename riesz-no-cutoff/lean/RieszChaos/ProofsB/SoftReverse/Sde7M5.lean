module

public import RieszChaos.ProofsB.SoftReverse.Sde5Push
public import RieszChaos.ProofsB.SoftReverse.SdkDiff1

/-! # M5: change of variables on the product measure (prefix `sde7_`)

The law of `(Φ_{s,0}(ξ i))_i` under `Measure.pi (vlasovMeasure g 0)` is `Measure.pi (vlasovMeasure g s)`. -/

@[expose] public section

open MeasureTheory Set Filter Topology Finset

namespace RieszChaos.ProofsB

/-- Change of variables for the product of the flow maps `Φ_{s,0}`:
`∫ F(Φ_{s,0} ξ) dπ μ₀ = ∫ F dπ μ_s` for a measurable `F` on the `N`-fold product. -/
lemma sde7_M5 {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) (N : ℕ)
    (F : (Fin N → Phase) → ℝ) (hF : Measurable F) :
    ∫ ξ, F (fun i => Φ s 0 (ξ i)) ∂(Measure.pi fun _ : Fin N => vlasovMeasure g 0)
      = ∫ z, F z ∂(Measure.pi fun _ : Fin N => vlasovMeasure g s) := by
  have h0 : IsProbabilityMeasure (vlasovMeasure g 0) := hD.prob 0 ⟨le_rfl, hD.T_pos.le⟩
  have hs' : IsProbabilityMeasure (vlasovMeasure g s) := hD.prob s hs
  have hmp := hD.frame.pushes_measure s hs
  have hpi : MeasurePreserving (fun (a : Fin N → Phase) (i : Fin N) => Φ s 0 (a i))
      (Measure.pi fun _ : Fin N => vlasovMeasure g 0)
      (Measure.pi fun _ : Fin N => vlasovMeasure g s) :=
    measurePreserving_pi _ _ (fun _ => hmp)
  rw [← hpi.map_eq, integral_map hpi.measurable.aemeasurable hF.aestronglyMeasurable]

end RieszChaos.ProofsB
