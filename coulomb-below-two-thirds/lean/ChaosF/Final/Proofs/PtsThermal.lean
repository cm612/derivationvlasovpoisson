module

public import ChaosF.Gen.PotScoreC
public import ChaosF.Final.Proofs.ThcA

/-! # Potential data of thermal data (prefix `pts_`): the velocity field `thc_A gamma f` of the thermal programme. -/

@[expose] public section

namespace ChaosF

/-- Potential data of thermal data: `h = -log f - gamma/2 |v|^2`, `s = thc_A gamma f = score f - gamma v`. -/
theorem pts_pot_of_thermal {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (h : ThermalData γ T pad C c f) :
    PotData T pad (pts_C (C + |γ|) C) (fun t z => -Real.log (f t z) - γ / 2 * ‖z.2‖ ^ 2) (thc_A γ f) :=
  pts_pot_of_base (C₁ := C) h.toBaseData (VelData.of_thermal h)

end ChaosF
