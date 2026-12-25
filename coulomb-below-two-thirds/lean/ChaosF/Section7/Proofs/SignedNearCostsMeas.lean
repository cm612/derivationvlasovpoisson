module
public import ChaosF.Section7.Proofs.SignedHuberConvex
public import ChaosF.Section7.Proofs.SignedPrescribedColour

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6
open scoped ENNReal

/-- Joint measurability of the boxed source kernel gives
measurability of its clipped mean as the receiver mark varies. -/
theorem signed_near_clipped_mean_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → Phase → Phase) (hX : Measurable (Function.uncurry X))
    (μ : Measure Phase) [IsProbabilityMeasure μ] (p : ℝ) :
    Measurable (fun z => ∫ u, rproj p (X z u) ∂μ) := by
  have hR : Measurable (rproj p) := by
    unfold rproj
    exact (measurable_const.min (measurable_const.div continuous_norm.measurable)).smul measurable_id
  exact (hR.comp hX).stronglyMeasurable.integral_prod_right'.measurable

/-- The three conditional cost maps are jointly measurable in the
configuration and colour. The only kernel input is measurability of
the actual near source variable and its one-mark clipped mean. -/
theorem signed_near_costs_measurable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (X : Ω → Fin N → Fin N → Phase) (mean : Ω → Fin N → Phase)
    (π : Ω → (Fin N → Bool) → Fin N → ℝ) (p : ℝ)
    (hX : ∀ i j, Measurable (fun Z => X Z i j))
    (hm : ∀ i, Measurable (fun Z => mean Z i))
    (hπ : ∀ c i, Measurable (fun Z => π Z c i)) :
    let Y := fun Z (c : Fin N → Bool) i =>
      ∑ j, if c j=false then rproj p (X Z i j)-mean Z i else 0
    let G := fun Z (c : Fin N → Bool) i =>
      ∑ j, if c j=false ∧ p < ‖X Z i j‖ then p else 0
    Measurable (Function.uncurry (fun Z c => ENNReal.ofReal (∑ i, π Z c i*‖Y Z c i‖))) ∧
      Measurable (Function.uncurry (fun Z c =>
        ENNReal.ofReal (∑ i, π Z c i*signedHuber p ‖Y Z c i‖))) ∧
      Measurable (Function.uncurry (fun Z c => ENNReal.ofReal (∑ i, π Z c i*G Z c i))) := by
  classical
  let Y := fun Z (c : Fin N → Bool) i =>
      ∑ j, if c j=false then rproj p (X Z i j)-mean Z i else 0
  let G := fun Z (c : Fin N → Bool) i =>
      ∑ j, if c j=false ∧ p < ‖X Z i j‖ then p else 0
  have hR : Measurable (rproj p) := by
    unfold rproj
    exact (measurable_const.min (measurable_const.div continuous_norm.measurable)).smul measurable_id
  have hY (c i) : Measurable (fun Z => Y Z c i) := by
    apply Finset.measurable_sum
    intro j _
    by_cases hc : c j=false
    · simp only [if_pos hc]
      change Measurable ((rproj p ∘ fun Z => X Z i j) - fun Z => mean Z i)
      exact (hR.comp (hX i j)).sub (hm i)
    · simp only [if_neg hc]
      exact measurable_const
  have hG (c i) : Measurable (fun Z => G Z c i) := by
    apply Finset.measurable_sum
    intro j _
    by_cases hc : c j=false
    · simp only [hc,true_and]
      exact Measurable.ite (measurableSet_lt measurable_const (hX i j).norm) measurable_const measurable_const
    · simp only [hc,false_and,if_false]
      exact measurable_const
  dsimp only
  refine ⟨measurable_from_prod_countable_left (fun c => ENNReal.measurable_ofReal.comp ?_),
    measurable_from_prod_countable_left (fun c => ENNReal.measurable_ofReal.comp ?_),
    measurable_from_prod_countable_left (fun c => ENNReal.measurable_ofReal.comp ?_)⟩
  · exact Finset.measurable_sum _ (fun i _ => (hπ c i).mul (hY c i).norm)
  · exact Finset.measurable_sum _ (fun i _ => (hπ c i).mul ((signed_huber_continuous p).measurable.comp (hY c i)))
  · exact Finset.measurable_sum _ (fun i _ => (hπ c i).mul (hG c i))

end ChaosF.S7
