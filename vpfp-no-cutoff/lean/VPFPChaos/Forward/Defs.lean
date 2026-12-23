module

public import VPFPChaos.Infra.ODE.Measurability
public import VPFPChaos.Infra.Dynkin.Taylor
public import VPFPChaos.Setting.Forward

/-!
# Definitions for the regularised forward equation

The fixed-noise flow, reversed noise, killed semigroup, and the two generators,
with the closed and open exhaustion sets. Blueprint FORWARD, F0.
-/

@[expose] public section

namespace VPFPChaos

open MeasureTheory ProbabilityTheory CoulombCutoff Filter Topology Set
open scoped NNReal ENNReal

section defs

variable (I : Interaction) (N : ℕ) (ρ : ℝ)

/-- The regularised flow for the noise path `w`: `r ↦ regSol (√(2σ)) (forceReg ρ) w z r` (library: `Infra/ODE/RegFlow`; defined for all `z`, all times, globally Lipschitz in `z`). -/
noncomputable def Phi (w : Fin N → C(ℝ≥0, Pos)) (r : ℝ≥0) (z : Config N) : Config N :=
  VPFPChaos.regSol (Real.sqrt (2 * I.σ)) (VPFPChaos.forceReg I N ρ) w z r

/-- The velocity flip `R(x,v) = (x,-v)`. -/
def flipV {N : ℕ} (z : Config N) : Config N := fun i => ((z i).1, -(z i).2)

/-- The time reversed noise on `[0,r]`, continued by the original increments after `r`: `w̃_i(s) = w_i(max r s) - w_i(r - s)` (truncated subtraction), i.e. `w_i(r) - w_i(r-s)` for `s ≤ r` and `w_i(s) - w_i(0)` for `s ≥ r`. A Brownian motion again (`wiener_rev`); the version constant after `r` is not. -/
noncomputable def revNoise (r : ℝ≥0) (w : Fin N → C(ℝ≥0, Pos)) : Fin N → C(ℝ≥0, Pos) :=
  fun i => ⟨fun s => w i (max r s) - w i (r - s),
    ((w i).continuous.comp (continuous_const.max continuous_id)).sub
      ((w i).continuous.comp (continuous_const.sub continuous_id))⟩

/-- The killed semigroup of the regularised process: `P_r ψ (z) = E[ψ(Z_r(z)) exp(-j ∫_0^r η(Z_a(z)) da)]` (noise `W^{⊗N}`). -/
noncomputable def Pk (W : Measure C(ℝ≥0, Pos)) (j : ℝ) (η ψ : Config N → ℝ) (r : ℝ≥0) (z : Config N) : ℝ :=
  ∫ w, ψ (Phi I N ρ w r z) * Real.exp (-(j * ∫ a in (0 : ℝ)..(r : ℝ), η (Phi I N ρ w a.toNNReal z)))
    ∂(Measure.pi fun _ : Fin N => W)

/-- The generator of the regularised process, `𝓛̃ψ = ∑_i [v_i·∇_{x_i}ψ + F̃_i(x)·∇_{v_i}ψ + σΔ_{v_i}ψ]` (`genK` of DYNKIN with the drift `forceReg`). It equals `configGen` where all pair distances exceed `ρ` (`forceReg_eq_force`). -/
noncomputable def genReg (ψ : Config N → ℝ) (z : Config N) : ℝ :=
  VPFPChaos.Dynkin.genK I.σ ψ z (VPFPChaos.forceReg I N ρ z)

/-- The formal adjoint `𝓛̃*χ = ∑_i [-v_i·∇_{x_i}χ - F̃_i(x)·∇_{v_i}χ + σΔ_{v_i}χ]` (`F̃` does not depend on `v`: no divergence term). -/
noncomputable def genAdj (χ : Config N → ℝ) (z : Config N) : ℝ :=
  ∑ i : Fin N, (-inner ℝ (z i).2 (gradient (fun x => χ (Function.update z i (x, (z i).2))) (z i).1)
    - inner ℝ (VPFPChaos.forceReg I N ρ z i) (gradient (fun v => χ (Function.update z i ((z i).1, v))) (z i).2)
    + I.σ * Laplacian.laplacian (fun v => χ (Function.update z i ((z i).1, v))) (z i).2)

/-- The set `K(δ, R)`: pairwise distances `≥ δ` (modulo the lattice), velocities `≤ R`, and positions `≤ R` for `geom = whole`. Closed; periodic. The exhaustion of `𝒪` is `K(1/n, n)`. -/
def Kcl (δ R : ℝ) : Set (Config N) :=
  {z | (∀ i j, i ≠ j → ∀ y ∈ I.geom.periods, δ ≤ ‖(z i).1 - (z j).1 - y‖) ∧ (∀ i, ‖(z i).2‖ ≤ R) ∧
    (I.geom = Geometry.whole → ∀ i, ‖(z i).1‖ ≤ R)}

/-- The open version (strict inequalities). -/
def Kop (δ R : ℝ) : Set (Config N) :=
  {z | (∀ i j, i ≠ j → ∀ y ∈ I.geom.periods, δ < ‖(z i).1 - (z j).1 - y‖) ∧ (∀ i, ‖(z i).2‖ < R) ∧
    (I.geom = Geometry.whole → ∀ i, ‖(z i).1‖ < R)}

end defs

end VPFPChaos
