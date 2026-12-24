module

public import RepulsiveChaos.Final.Example.Assembly
public import RepulsiveChaos.Final.Example.Regularity

/-! # The example of Part D (lines 122–127 of the paper)

The solution with datum proportional to `exp(-√(1+|x|²+|v|²))` satisfies the assumptions on `[0,1]` and is not stationary.
The proof is `FinalProofs.repulsive_example_assembly` with the regularity `ExampleSplit.example_data_class_plan`. -/

@[expose] public section

namespace RepulsiveChaos

open MeasureTheory Set

/-- S4: non-vacuity and nonstationarity; high regularity not assumed. -/
theorem repulsive_example :
    ∃ T pad C c : ℝ, ∃ f : ℝ → Phase → ℝ,
      RepulsiveData T pad C c f ∧ f 0 = exampleDensity ∧
      (∃ t ∈ Ioc 0 T, ∃ z, f t z ≠ f 0 z) :=
  FinalProofs.repulsive_example_assembly fun hf h0 => ExampleSplit.example_data_class_plan hf h0

end RepulsiveChaos
