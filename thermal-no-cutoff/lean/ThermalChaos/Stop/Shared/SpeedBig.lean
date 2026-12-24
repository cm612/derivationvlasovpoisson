module
public import ThermalChaos.Stop.Defs

/-! Plan definition `speedOnBigR` (harness/blueprint/lean/StopProofs.lean): the summed particle speeds, counted only
on the event `R > 50`.  Defined once here; used by `R_exit_det` and `R_exit_pointwise`. -/

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos
open scoped ENNReal

noncomputable def speedOnBigR (g : Geometry) (a : ℝ) (ρ : Position g → ℝ) {N : ℕ}
    (Y : Config g N) : ℝ≥0∞ :=
  if 50 < Rval g a (configPos Y) then ∑ i, ENNReal.ofReal ‖(Y i).2‖ else 0

end ThermalChaos.StopProofs
