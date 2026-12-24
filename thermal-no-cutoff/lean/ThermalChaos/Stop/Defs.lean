module
public import ThermalChaos.Partition.Defs

/-! Definitions of the directory `Stop`, moved verbatim from the statement files, so that the proof files can use
them without importing open statements. -/

@[expose] public section
namespace ThermalChaos
open MeasureTheory InformationTheory Set ProbabilityTheory
open scoped ENNReal

/-- The three estimates of `eq:row` (TeX L485-504) for a given `a`, written as a predicate so that
every later statement can take "a fixed as in the paper" as a hypothesis `RowEstimate g β Cρ a`
and so that all constants stay uniform in `ρ`: constants may depend on `(g, β, Cρ, a, k)`, never on
`ρ`, `N` (beyond the threshold), the prescribed positions or the parameter `λ`.
 (1) prescribed first `k` positions, `|λ| ≤ 8β`: `∫ 1_{R ≤ 100} e^{λ D} ≤ C_k` uniformly in the marks
     (arbitrary marks, `h` is bounded so coinciding marks are harmless);
 (2) `μ^{⊗N}(R > 50) ≤ C N^{-30}`;
 (3) `E exp(c|L|) ≤ C`.
All integrals in `ℝ≥0∞`. -/
def RowEstimate (g : Geometry) (β Cρ a : ℝ) : Prop :=
  0 < a ∧ a < 1/16 ∧
  (∀ k : ℕ, ∃ Ck : ℝ, 0 < Ck ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ,
      probabilityDensity g Cρ ρ → ∀ N : ℕ, N₀ ≤ N → k ≤ N →
      ∀ x : Fin N → Position g, ∀ lam : ℝ, |lam| ≤ 8 * β →
        ∫⁻ X, (if Rval g a X ≤ 100 then ENNReal.ofReal (Real.exp (lam * Dval g a ρ X)) else 0)
          ∂markedLaw g ρ k x ≤ ENNReal.ofReal Ck) ∧
  (∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
        (Measure.pi fun _ : Fin N => mu g ρ) {X | 50 < Rval g a X} ≤
          ENNReal.ofReal (C * (N:ℝ)^(-30 : ℝ))) ∧
  (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
        ∫⁻ X, ENNReal.ofReal (Real.exp (c * |Lval g a ρ X|)) ∂(Measure.pi fun _ : Fin N => mu g ρ)
          ≤ ENNReal.ofReal C)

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

/-- The vector `x` of the paper (`|x| = r`): `X_i - X_j` itself in the trap, its nearest lattice
representative on the torus.  Satisfies `‖relVec g x‖ = distance g x 0`. -/
noncomputable def relVec (g : Geometry) (x : Pos) : Pos :=
  match g with
  | .torus => nearRepresentative x
  | .trap _ => x

/-- Relative energy of a lifted state `e = |w|²/4 - σ q / r`, `r` the periodic distance. -/
noncomputable def liftEnergy (g : Geometry) (s : Sign) {N : ℕ} (Y : LiftConfig N)
    (i j : Fin N) : ℝ :=
  ‖(Y i).2 - (Y j).2‖^2 / 4 - s.val * q N / distance g (Y i).1 (Y j).1

/-- `F_ij := (a_i - a_j) + 2σ q r^{-3} x` so that `ẇ_ij = -2σ q x/r³ + F_ij` (TeX L604-607),
`w_ij = V_i - V_j`, `a_i` the acceleration of particle `i`. -/
noncomputable def relForce (g : Geometry) (s : Sign) {N : ℕ} (Y : LiftConfig N)
    (i j : Fin N) : Pos :=
  particleAcceleration g s Y i - particleAcceleration g s Y j +
    ((2 * s.val * q N) / (distance g (Y i).1 (Y j).1)^3) • relVec g ((Y i).1 - (Y j).1)

/-- The work density `Σ_{i<j} 1_{r_ij ≤ 2q} |w_ij| |F_ij|` of a live state (TeX L611-612). -/
noncomputable def workDensity (g : Geometry) (s : Sign) {N : ℕ} (Y : Config g N) : ℝ≥0∞ :=
  ∑ i, ∑ j ∈ Finset.Ioi i,
    if pairDist g (configPos Y) i j ≤ 2 * q N then
      ENNReal.ofReal (‖(Y i).2 - (Y j).2‖ * ‖relForce g s (fun l => lift g (Y l)) i j‖)
    else 0

/-- "Some pair reaches `≤ b` by `T ∧ τ_M` on `{τ_M > 0}`" (TeX L640-642): the stopping time is
positive (so the initial requirements held, all distances `> 4q`), and at some alive time
`t ≤ T`, `t ≤ τ_M`, some pair has distance `≤ b`. -/
def closeEncounter (g : Geometry) (s : Sign) (a : ℝ) (ρ : Position g → ℝ) (M A T : ℝ) (N : ℕ)
    (b : ℝ) : Set (Config g N) :=
  {Z | 0 < stopTime g s a ρ M A Z ∧ ∃ t : ℝ, 0 ≤ t ∧ t ≤ T ∧
    ENNReal.ofReal t ≤ stopTime g s a ρ M A Z ∧ survives g s t Z ∧
    ∃ i j : Fin N, i < j ∧ pairDist g (configPos (liveFlow g s t Z)) i j ≤ b}

/-- The potential of the smooth part, `U_s(x) = ∫ smoothGreen(x - y) dμ(y)`, as a function on `Pos`. -/
noncomputable def smoothRowPotential (g : Geometry) (a : ℝ) (ρ : Position g → ℝ) (x : Pos) : ℝ :=
  ∫ y, smoothGreen g a (x - y.val) ∂mu g ρ

/-- `d_i := q Σ_{j≠i} ∇_1 g°(X_i, X_j)` with `g° = (smoothGreen)°`, i.e. the gradient of
`smoothGreen(x-y)` minus the gradient of `U_s` at `x = X_i` (TeX L664-665). -/
noncomputable def dLvec (g : Geometry) (a : ℝ) (ρ : Position g → ℝ) {N : ℕ}
    (X : Fin N → Position g) (i : Fin N) : Pos :=
  q N • ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
    (gradient (smoothGreen g a) ((X i).val - (X j).val) -
      gradient (smoothRowPotential g a ρ) (X i).val)

/-- `L̇ = d · V` on a live state. -/
noncomputable def Ldot (g : Geometry) (a : ℝ) (ρ : Position g → ℝ) {N : ℕ} (Y : Config g N) : ℝ :=
  ∑ i, inner ℝ (dLvec g a ρ (configPos Y) i) (Y i).2

/-- `L` evaluated on a lifted configuration (positions wrapped to the cell; `L` is periodic). -/
noncomputable def LvalLift (g : Geometry) (a : ℝ) (ρ : Position g → ℝ) {N : ℕ}
    (Y : LiftConfig N) : ℝ :=
  Lval g a ρ (fun i => wrap g (Y i).1)

/-- The loss estimate with explicit time dependence (TeX L752-753): `P(τ_M ≤ T) ≤ C e^{-cM} +
C(1+T) e^{C M e^{AT}}/N` for all `T ≥ 0`, with `c, C, N₀` independent of `T`, `M`, `ρ`. -/
def LongLossEstimate (g : Geometry) (s : Sign) (β Cρ a A : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ T : ℝ, 0 ≤ T → ∀ ρ : Position g → ℝ,
    Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M : ℝ, 1 ≤ M →
      initialLaw g β ρ N {Z | stopTime g s a ρ M A Z ≤ ENNReal.ofReal T} ≤
        ENNReal.ofReal (C * Real.exp (-c * M) + timeWeight C M A T / N)

/-- The loss estimate `eq:loss` (TeX L524-535) in the paper's form: `c` independent of `T`,
`C_T, N₀` depend on `T`, not on `ρ`, `M`, `N`. -/
def LossEstimate (g : Geometry) (s : Sign) (β Cρ a A : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ T : ℝ, 0 < T → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ,
    Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M : ℝ, 1 ≤ M →
      initialLaw g β ρ N {Z | stopTime g s a ρ M A Z ≤ ENNReal.ofReal T} ≤
        ENNReal.ofReal (C * Real.exp (-c * M) + C * Real.exp (C * M) / N)

end ThermalChaos
