module

public import ChaosF.Final.Proofs.TheSetup
public import ChaosF.Final.Proofs.ThpGlo1
public import ChaosF.Final.Proofs.ThpTail
public import ChaosF.Final.Proofs.ThpReg

/-! # End results of Job T (T2, T3) for the tail class `CoulombCutoff.Thp.TheTail`

* `thp_global_solution` (T2): global existence of a classical solution for a tail datum (replaces
  `exists_vpSolution_of_isShortDatum`, NonVacuity/GlobalExistence with `TheTail`); proved from
  `CoulombCutoff.Thp.thp_exists_vpSolution`.
* `thp_regularity` (T3, proved in `ChaosF.Proofs.ThpReg`, imported here): for such a solution, the
  characteristics and `MS f φ 2`, and the mass. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set RepulsiveChaos RepulsiveChaos.ExampleSplit
open scoped ContDiff

/-- T2 end result: a tail datum is the time-zero value of a classical solution on `ℝ`, `ω = 1`. -/
theorem thp_global_solution {c A G : ℝ} {fin : Phase → ℝ}
    (hfin : CoulombCutoff.Thp.TheTail c A G fin) :
    ∃ f : ℝ → Phase → ℝ, CoulombCutoff.IsClassicalVPSolution 1 f ∧ f 0 = fin :=
  CoulombCutoff.Thp.thp_exists_vpSolution (Or.inl rfl) hfin

end ChaosF.Proofs
