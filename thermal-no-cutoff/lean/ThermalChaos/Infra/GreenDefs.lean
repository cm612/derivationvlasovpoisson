module
public import ThermalChaos.Setting.Law
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section
namespace ThermalChaos
open MeasureTheory Set
open scoped ENNReal

noncomputable def bump (x : Pos) : ℝ :=
   if ‖x‖ < 1 then Real.exp (-(1-‖x‖^2)⁻¹) else 0

noncomputable def eta (a : ℝ) (x : Pos) : ℝ :=
  bump (a⁻¹ • x) / (a^3 * (∫ y, bump y))

noncomputable def nu (a : ℝ) (x : Pos) : ℝ :=
  ∫ y, eta a (x-y) * eta a y

noncomputable def smoothGreen (g : Geometry) (a : ℝ) (x : Pos) : ℝ :=
  ∫ y, green g (x-y) * nu a y

noncomputable def euclidH (a : ℝ) (x : Pos) : ℝ :=
  if x = 0 then 0 else invRadius x - smoothGreen (.trap 1) a x

noncomputable def intVec (k : Fin 3 → ℤ) : Pos :=
  WithLp.toLp 2 (fun i : Fin 3 => (k i : ℝ))

noncomputable def shortGreen (g : Geometry) (a : ℝ) (x : Pos) : ℝ :=
  match g with
  | .trap _ => euclidH a x
  | .torus => ∑' k : Fin 3 → ℤ, euclidH a (x+intVec k)

end ThermalChaos
