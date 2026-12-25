module

public import ChaosF.Final.Proofs.TrjTransfer

/-! # Part F, `main_core_work`: the mass of the product law (prefix `crw`).

The product law of a datum `f` with `ChaosData` is a probability measure (`RepulsiveChaos.markLaw_facts`), so its
mass is at most one, uniformly in `f`, `N`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set

/-- The product law of a datum with `ChaosData` has mass at most one. -/
theorem crw_mass {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) (N : ℕ) :
    productLaw f 0 N Set.univ ≤ 1 := by
  have h0 : (0 : ℝ) ∈ paddedWindow T pad :=
    RepulsiveChaos.stop_padded hf.toRepulsive ⟨le_rfl, hf.T_pos.le⟩
  obtain ⟨hprob, hpi⟩ := RepulsiveChaos.markLaw_facts hf.toRepulsive 0 h0
  have := hprob
  rw [hpi N, measure_univ]

end ChaosF.Proofs
