module

public import ChaosF.Final.Proofs.ThdE

/-! # Part F, thermal data: the potential class `PotData` for thermal data (D4)

Moved from ThdB.lean: `thd_pot_thermal` needs `thd_pot_free` (ThdE.lean). -/

@[expose] public section

namespace ChaosF.Thd

open MeasureTheory Set Filter Topology
open scoped ContDiff

/-- D4: `h = -log f - (gamma/2)|v|^2` and `s = score f - gamma v` form a `PotData` class with constant `C'`
depending on `(gamma,T,pad,C,c)`. -/
theorem thd_pot_thermal {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) :
    ∃ C' : ℝ, PotData T pad C' (thdH γ f) (fun t z => score f t z - γ • z.2) := by
  obtain ⟨K, hK⟩ := thd_pot_free hf
  refine ⟨max C K, ?_⟩
  exact
    { toVelData := (thd_vel_thermal hf).mono (le_max_left C K)
      grad := fun t ht z => thd_H_grad hf ht z
      smooth := fun t ht => thd_H_smooth hf ht
      time := thd_pot_time hf
      free := fun t ht x v => (hK t ht x v).trans (le_max_right C K) }


end ChaosF.Thd
