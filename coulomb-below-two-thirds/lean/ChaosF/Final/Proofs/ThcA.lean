module

public import ChaosF.Gen.Defs

/-! # Thermal part, velocity field `A^b = score f - gamma v` (item (1) of the thermal programme).

`thc_A gamma f` is the velocity field `A^b_t(z) = -grad_v log f_t(z) - gamma v`.  Its bounds (`VelData`) are those of
`ThermalData`; the statement `thc_vel` is `VelData.of_thermal` under the name of the programme. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set RepulsiveChaos

/-- The thermal velocity field `A^b_t(x,v) = score f_t(x,v) - gamma v`. -/
noncomputable def thc_A (γ : ℝ) (f : ℝ → Phase → ℝ) : ℝ → Phase → Pos :=
  fun t z => score f t z - γ • z.2

theorem thc_A_eq_sub (γ : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) :
    thc_A γ f t z = score f t z - γ • z.2 := rfl

/-- Item (1): the thermal velocity field satisfies the velocity-field bounds with the constant of `ThermalData`. -/
theorem thc_vel {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (h : ThermalData γ T pad C c f) :
    VelData T pad C (thc_A γ f) :=
  VelData.of_thermal h

end ChaosF
