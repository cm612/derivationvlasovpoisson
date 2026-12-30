module

public import RieszChaos.ProofsB.SoftReverse.Sdsa1Change

/-! # Item (2), second part: the law of the flowed coordinates (prefix `sdsa_`)

Under `productLaw g s N`, the coordinates `Φ_{0,s}(Y_i)` are i.i.d. with law `vlasovMeasure g 0 = μ`, i.e. the image
of `productLaw g s N` under `Y ↦ (Φ_{0,s}(Y_i))_i` is `Measure.pi μ`.  Uses the frame field `pushes_measure_backward`. -/

@[expose] public section

open MeasureTheory Set

namespace RieszChaos.ProofsB

open RieszChaos

/-- **Item (2), law part.** `(Φ_{0,s}(Y_i))_i` has law `μ^{⊗N}` under `productLaw g s N`, `μ = vlasovMeasure g 0`. -/
theorem sdsa_law_flow {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) (N : ℕ) :
    Measure.map (fun Y : Config N => fun i => Φ 0 s (Y i)) (productLaw g s N)
      = Measure.pi fun _ : Fin N => vlasovMeasure g 0 := by
  have hmp := hD.frame.pushes_measure_backward s hs
  have hP : productLaw g s N = Measure.pi (fun _ : Fin N => vlasovMeasure g s) := rfl
  have hsf : ∀ _ : Fin N, SigmaFinite ((vlasovMeasure g s).map (Φ 0 s)) := fun _ => by
    rw [hmp.map_eq]
    exact sigmaFinite_vlasovMeasure g 0
  rw [hP, Measure.pi_map_pi (hμ := hsf) (f := fun _ : Fin N => Φ 0 s) (fun _ => hmp.measurable.aemeasurable)]
  congr 1
  funext i
  exact hmp.map_eq

end RieszChaos.ProofsB
