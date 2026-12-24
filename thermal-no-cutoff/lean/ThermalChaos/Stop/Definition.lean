module
public import ThermalChaos.Stop.Rows

/-! Gate E2b, block A.  The stopping time `τ_M` (TeX L505-535) and its structural properties
(first part of A3).  Everything here is a definition or a statement about definitions. -/

@[expose] public section
namespace ThermalChaos
open MeasureTheory Set
open scoped ENNReal

/-- Periodic (torus) / Euclidean (trap) distance of two particles of a position array. -/
noncomputable def pairDist (g : Geometry) {N : ℕ} (X : Fin N → Position g) (i j : Fin N) : ℝ :=
  distance g (X i).val (X j).val

/-- `K(t) = 2 M e^{At}` (TeX L507). -/
noncomputable def Kfun (M A t : ℝ) : ℝ := 2 * M * Real.exp (A * t)

/-- The explicit time weight `C (1+T) exp(C M e^{AT})` of TeX L752-753 (`rem:time`): all exit and
work bounds below carry it, with `C` independent of `T`, `M`, `N`, `ρ` (so that `C_T e^{C_T M}` of
TeX L535 is obtained by enlarging `C`, and the long-time remark A14 needs no new estimate). -/
noncomputable def timeWeight (C M A T : ℝ) : ℝ := C * (1 + T) * Real.exp (C * M * Real.exp (A * T))

/-- Relative energy `e_ij = |w_ij|²/4 - σ q / r_ij` of a live state (TeX L510).  With `r_ij = 0`
Lean gives `q/0 = 0`; live states have positive distances. -/
noncomputable def relEnergy (g : Geometry) (s : Sign) {N : ℕ} (Y : Config g N) (i j : Fin N) : ℝ :=
  ‖(Y i).2 - (Y j).2‖^2 / 4 - s.val * q N / pairDist g (configPos Y) i j

/-- Two distinct unordered pairs have distance `≤ 2q` simultaneously, possibly sharing a
particle (TeX L519-520, condition (ii)). -/
def TwoClosePairs (g : Geometry) {N : ℕ} (X : Fin N → Position g) : Prop :=
  ∃ i j k l : Fin N, i < j ∧ k < l ∧ (i ≠ k ∨ j ≠ l) ∧
    pairDist g X i j ≤ 2 * q N ∧ pairDist g X k l ≤ 2 * q N

/-- Condition (iii): some pair has relative energy `≤ -1`. -/
def LowEnergy (g : Geometry) (s : Sign) {N : ℕ} (Y : Config g N) : Prop :=
  ∃ i j : Fin N, i ≠ j ∧ relEnergy g s Y i j ≤ -1

/-- Condition (iv): some distance reaches `q²`. -/
def CloseReach (g : Geometry) {N : ℕ} (X : Fin N → Position g) : Prop :=
  ∃ i j : Fin N, i ≠ j ∧ pairDist g X i j ≤ (q N)^2

/-- The instantaneous restrictions `𝒰` of TeX L539: at most one pair within `2q`, all `e_ij > -1`. -/
def InstRestr (g : Geometry) (s : Sign) {N : ℕ} (Y : Config g N) : Prop :=
  ¬ TwoClosePairs g (configPos Y) ∧ ∀ i j : Fin N, i ≠ j → -1 < relEnergy g s Y i j

/-- The four closed stopping conditions (i)-(iv) at time `t` on a live state `Y` (TeX L516-523). -/
def StopEvent (g : Geometry) (s : Sign) (a : ℝ) (ρ : Position g → ℝ) (M A t : ℝ)
    {N : ℕ} (Y : Config g N) : Prop :=
  Kfun M A t ≤ |Lval g a ρ (configPos Y)| ∨ 100 ≤ Rval g a (configPos Y) ∨
    TwoClosePairs g (configPos Y) ∨ LowEnergy g s Y ∨ CloseReach g (configPos Y)

/-- The initial requirements (TeX L509-512). -/
def InitGood (g : Geometry) (a : ℝ) (ρ : Position g → ℝ) (M : ℝ) {N : ℕ} (Z : Config g N) : Prop :=
  |B g ρ (configPos Z)| ≤ M ∧ |Lval g a ρ (configPos Z)| ≤ M ∧ Rval g a (configPos Z) ≤ 50 ∧
    ∀ i j : Fin N, i ≠ j → 4 * q N < pairDist g (configPos Z) i j

/-- `τ_M`: `0` if the initial requirements fail, otherwise the first time (in `ℝ≥0∞`,
`inf ∅ = ⊤`) at which the trajectory is alive and one of (i)-(iv) holds (TeX L513-523). -/
noncomputable def stopTime (g : Geometry) (s : Sign) (a : ℝ) (ρ : Position g → ℝ) (M A : ℝ)
    {N : ℕ} (Z : Config g N) : ℝ≥0∞ := by
  classical
  exact if InitGood g a ρ M Z then
    sInf {r | ∃ t : ℝ, 0 ≤ t ∧ r = ENNReal.ofReal t ∧ survives g s t Z ∧
      StopEvent g s a ρ M A t (liveFlow g s t Z)}
  else 0

/-- `E_{M,t} Y := E[1_{t<τ_M} Y(Z(t))]` for `Y ≥ 0` (TeX L537-538), under the initial product law. -/
noncomputable def stoppedExpect (g : Geometry) (s : Sign) (β a : ℝ) (ρ : Position g → ℝ)
    (M A : ℝ) (N : ℕ) (t : ℝ) (Φ : Config g N → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ Z, Set.indicator {Z | ENNReal.ofReal t < stopTime g s a ρ M A Z}
    (fun Z => Φ (liveFlow g s t Z)) Z ∂initialLaw g β ρ N

/-- The event "`τ_M ≤ T` by exit through a condition `c`": the stop is attained at some `t ≤ T`,
the trajectory is alive there, `c t Z(t)` holds, and the initial requirements held (so the exit
is a genuine stop, not an initial failure).  Simultaneous exits are counted under each condition
(TeX L748, "all estimates include a possible equality"). -/
def exitEvent (g : Geometry) (s : Sign) (a : ℝ) (ρ : Position g → ℝ) (M A T : ℝ) (N : ℕ)
    (c : ℝ → Config g N → Prop) : Set (Config g N) :=
  {Z | InitGood g a ρ M Z ∧ ∃ t : ℝ, 0 ≤ t ∧ t ≤ T ∧ stopTime g s a ρ M A Z = ENNReal.ofReal t ∧
    survives g s t Z ∧ c t (liveFlow g s t Z)}

/-- `S := max(1, max_{i<j} q/r_ij)` (TeX L541).  At coinciding positions Lean's `q/0 = 0`
differs from the paper's `∞`; such arrays are null for every law below (and `PosDistinct` is
assumed whenever `S` is evaluated at prescribed positions). -/
noncomputable def Sfun (g : Geometry) {N : ℕ} (X : Fin N → Position g) : ℝ :=
  max 1 (⨆ i : Fin N, ⨆ j : Fin N, if i < j then q N / pairDist g X i j else 0)

/-- `P := 1_{R ≤ 100} e^{σ β D}` (TeX L540). -/
noncomputable def Pfun (g : Geometry) (s : Sign) (β a : ℝ) (ρ : Position g → ℝ) {N : ℕ}
    (X : Fin N → Position g) : ℝ :=
  if Rval g a X ≤ 100 then Real.exp (s.val * β * Dval g a ρ X) else 0

/-- The quantity `J` of a live state. -/
noncomputable def Jlive (g : Geometry) {N : ℕ} (Y : Config g N) : ℝ := Jval g (configPos Y)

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
        StopEvent g s a ρ M A t (liveFlow g s t Z)) := by
  sorry

end ThermalChaos
