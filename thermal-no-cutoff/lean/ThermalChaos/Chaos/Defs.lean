module
public import ThermalChaos.Stop.Defs

/-! Definitions of the directory `Chaos`, moved verbatim from the statement files, so that the proof files can use
them without importing open statements. -/

@[expose] public section
namespace ThermalChaos
open MeasureTheory InformationTheory Set ProbabilityTheory
open scoped ENNReal

/-- `M_* = ⌊κ log N⌋` (TeX L712), as a real number. -/
noncomputable def Mstar (κ : ℝ) (N : ℕ) : ℝ := (⌊κ * Real.log N⌋₊ : ℝ)

/-- `𝒢_M = {τ_M > T}` (TeX L715); symmetric, increasing in `M` (`stopTime_facts`). -/
def commonLevel (g : Geometry) (s : Sign) (a : ℝ) (ρ : Position g → ℝ) (A T : ℝ) (N : ℕ)
    (M : ℝ) : Set (Config g N) :=
  {Z | ENNReal.ofReal T < stopTime g s a ρ M A Z}

/-- `m`: least positive integer with `Z ∈ 𝒢_m` (TeX L717-718); `0` if there is none. -/
noncomputable def leastLevel (g : Geometry) (s : Sign) (a : ℝ) (ρ : Position g → ℝ) (A T : ℝ)
    {N : ℕ} (Z : Config g N) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ ENNReal.ofReal T < stopTime g s a ρ (m : ℝ) A Z}

/-- The good-event conclusion of `AttractionConclusion` without the marginal clause: measurable,
symmetric, inside `{T < ζ_N}`, positive and almost full mass, and the entropy of the conditional
law at every `t ∈ [0,T]` bounded by `C` (all in `ℝ≥0∞`). -/
def CommonSet (g : Geometry) (s : Sign) (β T C α : ℝ) (ρ : Position g → ℝ) (N : ℕ)
    (G : Set (Config g N)) : Prop :=
  MeasurableSet G ∧ SymmetricEvent g G ∧
    (∀ Z ∈ G, ENNReal.ofReal T < lifetime g s Z) ∧
    0 < initialLaw g β ρ N G ∧
    initialLaw g β ρ N Gᶜ ≤ ENNReal.ofReal (C * (N:ℝ)^(-α)) ∧
    ∀ t ∈ Icc 0 T, klDiv (conditionalF g s β ρ G t) (Q g β ρ N) ≤ ENNReal.ofReal C

/-- `T_N = (2A)^{-1} log log N` (TeX L754), so that `e^{A T_N} = √(log N)` for `N ≥ 3`. -/
noncomputable def Tlong (A : ℝ) (N : ℕ) : ℝ := (2 * A)⁻¹ * Real.log (Real.log N)

/-- `M_N = ⌊κ √(log N)⌋` (TeX L757), as a real number. -/
noncomputable def MstarSqrt (κ : ℝ) (N : ℕ) : ℝ := (⌊κ * Real.sqrt (Real.log N)⌋₊ : ℝ)

end ThermalChaos
