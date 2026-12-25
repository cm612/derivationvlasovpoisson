module

public import ChaosF.Gen.Defs

/-! # Part F, thermal data: auxiliary definitions shared by `ThdA` and the `ThdF*` files.

`rho_t(x) = int f_t(x,v) dv`, `U_t = |.|^(-1) * rho_t` (`pot`), `dtPot` is `partial_t U` (TeX L11735), and
`thdU` is the transported quantity `u_t`. -/

@[expose] public section

namespace ChaosF.Thd

open MeasureTheory Set Filter Topology
open scoped ContDiff

/-- The spatial density `rho_t(x) = int f_t(x,v) dv`. -/
noncomputable def rho (f : ℝ → Phase → ℝ) (t : ℝ) (x : Pos) : ℝ := ∫ v : Pos, f t (x, v)

/-- The Newtonian potential `U_t(x) = int |x-y|^(-1) rho_t(y) dy`; `grad U_t = -E_t` (`thd_pot_grad`). -/
noncomputable def pot (f : ℝ → Phase → ℝ) (t : ℝ) (x : Pos) : ℝ := ∫ y : Pos, ‖x - y‖⁻¹ * rho f t y

/-- `partial_t U_t(x) = int K(x-y) . w f_t(y,w) dy dw` (TeX L11735), with `K(z) = z/|z|^3`. -/
noncomputable def dtPot (f : ℝ → Phase → ℝ) (t : ℝ) (x : Pos) : ℝ :=
  ∫ p : Phase, inner ℝ (CoulombCutoff.coulombKernel 1 (x - p.1)) p.2 * f t p

/-- `u_t(z) = log f_t(z) + gamma (|v|^2/2 + U_t(x))` for `z = (x,v)` (TeX L11735). -/
noncomputable def thdU (γ : ℝ) (f : ℝ → Phase → ℝ) (r : ℝ) (w : Phase) : ℝ :=
  Real.log (f r w) + γ * (‖w.2‖ ^ 2 / 2 + pot f r w.1)

end ChaosF.Thd
