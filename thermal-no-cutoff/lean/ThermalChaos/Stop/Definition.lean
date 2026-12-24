module
public import ThermalChaos.Stop.Time.Assembly
public import ThermalChaos.Stop.Rows
public import ThermalChaos.Stop.Defs

/-! Gate E2b, block A.  The stopping time `τ_M` (TeX L505-535) and its structural properties
(first part of A3).  Everything here is a definition or a statement about definitions. -/

@[expose] public section
namespace ThermalChaos
open MeasureTheory Set
open scoped ENNReal

/-- A3a (structural part of TeX L524-533): the properties of `τ_M` used throughout, for either
sign and `N ≥ 2`, `A ≥ 0`:
 1. `τ_M ≤ ζ_N` always (a finite lifetime forces a distance below `q²`, condition (iv);
    `finite_lifetime_close`);
 2. `InitGood → 0 < τ_M` for `M > 0` (conditions (i)-(iv) are strictly violated at `t = 0`, closed);
 3. `M ↦ τ_M` is nondecreasing for `0 ≤ M` (the sets `𝒢_m = {τ_m > T}` increase, TeX L715);
 4. `τ_M` is measurable and symmetric under relabelling (TeX L715-716);
 5. if `InitGood` and `τ_M < ⊤` the first time is attained: alive, stop event true.
Proof route: `lifetime_facts`, `finite_lifetime_close`, `local_particle_flow` (continuity along the
live lift), `flow_measurable`, continuity of `Lval`, `Rval`, `distance` (`geometry_facts`),
continuity of `smoothGreen` (`green_split`) and of `hKernel` (`split_kernel`), closedness of the
four conditions.
Hypotheses `0 < a < 1/16` and `probabilityDensity g Cρ ρ` are needed for continuity of `Lval`, `Rval`
(`Bkernel` integrates against `mu g ρ`).  Difference from the paper: "first time at which one of the events occurs" is made precise as
`sInf` over alive times. -/
theorem stopTime_facts (g : Geometry) (hg : ValidGeometry g) (s : Sign) (Cρ a : ℝ)
    (hCρ : 0 < Cρ) (ha : 0 < a) (ha' : a < 1/16) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g Cρ ρ) (N : ℕ) (hN : 2 ≤ N) (A : ℝ) (hA : 0 ≤ A) :
    (∀ (M : ℝ) (Z : Config g N), stopTime g s a ρ M A Z ≤ lifetime g s Z) ∧
    (∀ (M : ℝ), 0 < M → ∀ Z : Config g N, InitGood g a ρ M Z → 0 < stopTime g s a ρ M A Z) ∧
    (∀ (M M' : ℝ), 0 ≤ M → M ≤ M' → ∀ Z : Config g N,
      stopTime g s a ρ M A Z ≤ stopTime g s a ρ M' A Z) ∧
    (∀ M : ℝ, Measurable (stopTime g s a ρ M A (N := N))) ∧
    (∀ (M : ℝ) (π : Equiv.Perm (Fin N)) (Z : Config g N),
      stopTime g s a ρ M A (fun i => Z (π i)) = stopTime g s a ρ M A Z) ∧
    (∀ (M : ℝ) (Z : Config g N), InitGood g a ρ M Z → stopTime g s a ρ M A Z ≠ ⊤ →
      ∃ t : ℝ, 0 ≤ t ∧ stopTime g s a ρ M A Z = ENNReal.ofReal t ∧ survives g s t Z ∧
        StopEvent g s a ρ M A t (liveFlow g s t Z)) :=
  StopProofs.stopTime_facts_proof g hg s Cρ a hCρ ha ha' ρ hρ N hN A hA

end ThermalChaos
