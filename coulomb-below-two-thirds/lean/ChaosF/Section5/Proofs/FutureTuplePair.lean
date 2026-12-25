module
public import ChaosF.Section5.Proofs.FutureTupleCondition

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Filter

/-- The expectation of a single edge on independent labels. -/
theorem future_tuple_pair {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N : ℕ} (i j : Fin N) (hij : i≠j) (U : α→α→ℝ) (M m : ℝ)
    (hM : 0≤M) (hm : 0≤m) (hUm : Measurable (Function.uncurry U))
    (hUb : ∀ x y,0≤U x y ∧ U x y≤M) (hmean : ∀ x,∫ y,U x y ∂μ≤m) :
    (∫ Z,U (Z i) (Z j) ∂Measure.pi (fun _ : Fin N=>μ))≤m := by
  have h := future_tuple_leaf μ i j hij U M m hM hm hUm hUb hmean (fun _=>1) 1 zero_le_one measurable_const (by simp) (by simp)
  simpa only [mul_one,integral_const,probReal_univ,one_smul] using h

/-- Two-edge tree with a common centre. This is also used for repeated
matrix edges after multiplying their kernels pointwise. -/
theorem future_tuple_two {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N : ℕ} (i j k : Fin N) (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (U V : α→α→ℝ) (M R m n : ℝ)
    (hM : 0≤M) (hR : 0≤R) (hm : 0≤m) (hn : 0≤n)
    (hUm : Measurable (Function.uncurry U)) (hVm : Measurable (Function.uncurry V))
    (hUb : ∀ x y,0≤U x y ∧ U x y≤M) (hVb : ∀ x y,0≤V x y ∧ V x y≤R)
    (hmean : ∀ x,∫ y,U x y ∂μ≤m) (hmean' : ∀ x,∫ y,V x y ∂μ≤n) :
    (∫ Z,U (Z i) (Z j)*V (Z i) (Z k) ∂Measure.pi (fun _ : Fin N=>μ))≤m*n := by
  have hV : Measurable (fun Z : Fin N→α=>V (Z i) (Z k)) := hVm.comp
    (show Measurable (fun Z : Fin N→α=>(Z i,Z k)) from (measurable_pi_apply i).prodMk (measurable_pi_apply k))
  have h := future_tuple_leaf μ i j hij U M m hM hm hUm hUb hmean (fun Z=>V (Z i) (Z k)) R hR hV
    (fun Z=>hVb _ _) (fun Z z=>by rw [Function.update_of_ne hij,Function.update_of_ne hjk.symm])
  exact h.trans (mul_le_mul_of_nonneg_left (future_tuple_pair μ i k hik V R n hR hn hVm hVb hmean') hm)

end ChaosF.Proofs
