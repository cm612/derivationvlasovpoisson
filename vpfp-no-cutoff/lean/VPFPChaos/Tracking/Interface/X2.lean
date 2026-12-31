module

public import VPFPChaos.Tracking.Statements
public import VPFPChaos.Infra.Dynkin.Taylor
public import Mathlib.Logic.Relation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Interface X2: initial components, `Z_*`, `D_*` (TeX lines 754--782)

This file states the targets of block X2 of `PLAN.md` (frozen TeX lines 754--782)
as `trkX2All : Prop`:

* the union bound `P(omega > w) <= C N^{-1} w^{-3}` for `w > 1`, with
  `omega = 1 max max_{i<j} (N a_ij)^{-1}` and `a_ij = |X_i(0)-X_j(0)|`;
* the bounded moments of `Z_* = sum_{i<j, a_ij <= R} min(1,(N a_ij)^{-3/2})`,
  where `R = c ell`, `ell = N^{-1/3}`;
* the moment bound `||D_*||_{L^r(P)} <= C_r L` (`r >= 1`) for the random variable
  `D_*` built from `1+Z_*`, the largest initial component size, the largest row
  `N^{-1} sum_{j:a_ij>R} a_ij^{-2}`, the maximal reference speed, and the maximal
  absolute values of the martingales of `sqrt(H_J)` up to the stop when a particle
  has moved `R/4` and of `sqrt(1+E)` up to `T`.

The martingale part of a function `f` along a solution path is represented
pathwise by `sqrt(f)(Z_t) - sqrt(f)(Z_0) - int_0^t L sqrt(f)(Z_s) ds`, using the
generator `genK` of Part C (`VPFPChaos.Infra.Dynkin.Taylor`); this is exactly the
martingale part given by the Ito/Dynkin decomposition, with no stochastic integral
in the statement.  All declarations carry the `trkX2_`/`trkX2` prefix.

The file only defines the target as `def ... : Prop`; there are no proofs.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Interface

open CoulombCutoff MeasureTheory Set Classical
open scoped NNReal ENNReal

/-- `ell = N^{-1/3}`. -/
noncomputable def trkX2_ell (N : ℕ) : ℝ :=
  (N : ℝ) ^ (-(1 / 3 : ℝ))

/-- `L = log(e + N)`. -/
noncomputable def trkX2_L (N : ℕ) : ℝ :=
  Real.log (Real.exp 1 + (N : ℝ))

/-- `R = c ell`. -/
noncomputable def trkX2_R (c : ℝ) (N : ℕ) : ℝ :=
  c * trkX2_ell N

/-- The initial distance `a_ij = |X_i - X_j|` of a configuration `X`. -/
noncomputable def trkX2_dist {N : ℕ} (X : Fin N → Pos) (i j : Fin N) : ℝ :=
  ‖X i - X j‖

/-- The initial positions `X_i(0)` of a canonical sample. -/
noncomputable def trkX2_initX {N : ℕ} (ω : Config N × Noise N) : Fin N → Pos :=
  fun i => (ω.1 i).1

/-- `omega = 1 max max_{i<j} (N a_ij)^{-1}`, as a value in `[0,infinity]`
(`top` on an initial collision). -/
noncomputable def trkX2_omega {N : ℕ} (X : Fin N → Pos) : ℝ≥0∞ := by
  classical
  exact max (1 : ℝ≥0∞)
    (⨆ i : Fin N, ⨆ j : Fin N, if i < j then
      if trkX2_dist X i j = 0 then ⊤
      else ENNReal.ofReal ((N : ℝ) * trkX2_dist X i j)⁻¹ else 0)

/-- `Z_* = sum_{i<j : a_ij <= R} min(1, (N a_ij)^{-3/2})`. -/
noncomputable def trkX2_Zstar (c : ℝ) (N : ℕ) (X : Fin N → Pos) : ℝ≥0∞ := by
  classical
  exact ∑ i : Fin N, ∑ j : Fin N,
    if i < j ∧ trkX2_dist X i j ≤ trkX2_R c N then
      (if trkX2_dist X i j = 0 then 1
        else min 1 (((N : ℝ≥0∞) * ENNReal.ofReal (trkX2_dist X i j))
          ^ (-(3 / 2 : ℝ))))
    else 0

/-- An edge of the initial graph: two distinct particles with `a_ij <= R`. -/
def trkX2_edge (R : ℝ) {N : ℕ} (X : Fin N → Pos) (a b : Fin N) : Prop :=
  a ≠ b ∧ trkX2_dist X a b ≤ R

/-- Reachability in the initial graph (reflexive-transitive closure). -/
def trkX2_reach (R : ℝ) {N : ℕ} (X : Fin N → Pos) (i j : Fin N) : Prop :=
  Relation.ReflTransGen (trkX2_edge R X) i j

/-- The initial component `J` of particle `i`. -/
noncomputable def trkX2_component (R : ℝ) {N : ℕ} (X : Fin N → Pos) (i : Fin N) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun j => trkX2_reach R X i j)

/-- The largest initial component size. -/
noncomputable def trkX2_maxCompSize (R : ℝ) {N : ℕ} (X : Fin N → Pos) : ℝ≥0∞ :=
  ⨆ i : Fin N, ((trkX2_component R X i).card : ℝ≥0∞)

/-- The row `N^{-1} sum_{j : a_ij > R} a_ij^{-2}` of particle `i`. -/
noncomputable def trkX2_row (R : ℝ) (N : ℕ) (X : Fin N → Pos) (i : Fin N) : ℝ≥0∞ := by
  classical
  exact (N : ℝ≥0∞)⁻¹ * ∑ j : Fin N,
    if R < trkX2_dist X i j then
      (ENNReal.ofReal (trkX2_dist X i j) ^ 2)⁻¹
    else 0

/-- The largest row `N^{-1} sum_{j : a_ij > R} a_ij^{-2}`. -/
noncomputable def trkX2_maxRow (R : ℝ) (N : ℕ) (X : Fin N → Pos) : ℝ≥0∞ :=
  ⨆ i : Fin N, trkX2_row R N X i

/-- The maximal reference speed `sup_{i, t <= T} |bar V_i(t)|`. -/
noncomputable def trkX2_refSpeed {N : ℕ} (T : ℝ)
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase) (ω : Config N × Noise N) : ℝ≥0∞ :=
  ⨆ i : Fin N, ⨆ t ∈ Icc (0 : ℝ) T,
    ENNReal.ofReal ‖(γ (ω.1 i, ω.2 i) t).2‖

/-- `H_J = 1 + sum_{i in J} |V_i|^2 + (2/N) sum_{i<j in J} |X_i-X_j|^{-1}`. -/
noncomputable def trkX2_H (N : ℕ) (J : Finset (Fin N)) (z : Config N) : ℝ := by
  classical
  exact 1 + ∑ i ∈ J, ‖(z i).2‖ ^ 2
    + (2 / (N : ℝ)) * ∑ i ∈ J, ∑ j ∈ J.filter (fun j => i < j),
        (‖(z i).1 - (z j).1‖)⁻¹

/-- The energy `E = N^{-1} sum |V_i|^2 + 2 N^{-2} sum_{i<j} |X_i-X_j|^{-1}`, as a real. -/
noncomputable def trkX2_energyR (N : ℕ) (z : Config N) : ℝ := by
  classical
  exact (N : ℝ)⁻¹ * ∑ i : Fin N, ‖(z i).2‖ ^ 2
    + 2 * ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N,
        ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
          (‖(z i).1 - (z j).1‖)⁻¹

/-- The auxiliary stop when a particle has moved `R/4` (equal to `T` if it does not occur
on `[0,T]`). -/
noncomputable def trkX2_stop (c T : ℝ) (N : ℕ)
    (Z : Config N × Noise N → ℝ → Config N) (ω : Config N × Noise N) : ℝ := by
  classical
  exact if h : {t : ℝ | 0 ≤ t ∧ t ≤ T ∧
      ∃ i : Fin N, trkX2_R c N / 4 ≤ ‖(Z ω t i).1 - (Z ω 0 i).1‖}.Nonempty then
    sInf {t : ℝ | 0 ≤ t ∧ t ≤ T ∧
      ∃ i : Fin N, trkX2_R c N / 4 ≤ ‖(Z ω t i).1 - (Z ω 0 i).1‖}
  else T

/-- The pathwise martingale part of `f` along a path `Z` with generator `genK`:
`f(Z_t) - f(Z_0) - int_0^t L f(Z_s) ds`. -/
noncomputable def trkX2_mart (ν : ℝ) {N : ℕ} (f : Config N → ℝ)
    (Z : ℝ → Config N) (t : ℝ) : ℝ :=
  f (Z t) - f (Z 0) - ∫ s in (0 : ℝ)..t,
    VPFPChaos.Dynkin.genK ν f (Z s) (forceC N (Z s))

/-- `D_*`: the sum of `1+Z_*`, the largest component size, the largest row, the maximal
reference speed, the maximal absolute value of the martingales of `sqrt(H_J)` up to the
`R/4` stop, and the maximal absolute value of the martingale of `sqrt(1+E)` up to `T`. -/
noncomputable def trkX2_D (c T : ℝ) (N : ℕ) (ν : ℝ)
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase)
    (Z : Config N × Noise N → ℝ → Config N) (ω : Config N × Noise N) : ℝ≥0∞ := by
  classical
  let X : Fin N → Pos := trkX2_initX ω
  let R : ℝ := trkX2_R c N
  let Js : Fin N → Finset (Fin N) := fun i => trkX2_component R X i
  let stopT : ℝ := trkX2_stop c T N Z ω
  exact (1 + trkX2_Zstar c N X)
    + trkX2_maxCompSize R X
    + trkX2_maxRow R N X
    + trkX2_refSpeed T γ ω
    + (⨆ i : Fin N, ⨆ t ∈ Icc (0 : ℝ) stopT,
        ENNReal.ofReal
          |trkX2_mart ν (fun z : Config N => Real.sqrt (trkX2_H N (Js i) z)) (Z ω) t|)
    + (⨆ t ∈ Icc (0 : ℝ) T,
        ENNReal.ofReal
          |trkX2_mart ν (fun z : Config N => Real.sqrt (1 + trkX2_energyR N z)) (Z ω) t|)

/-- **Union bound** (TeX line 761): `P(omega > w) <= C N^{-1} w^{-3}` for `w > 1`. -/
def trkX2OmegaTail : Prop :=
  ∀ (T C0 m κ : ℝ), 0 < T → 3 < m → 0 < κ →
    ∃ c : ℝ, 0 < c ∧ ∃ L0 : ℝ, 0 < L0 ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
        ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
          (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
          IsData T C0 m κ ν fIn W E γ →
          ∀ w : ℝ, 1 < w →
            (sampleLaw N fIn W)
                {ω : Config N × Noise N | ENNReal.ofReal w < trkX2_omega (trkX2_initX ω)}
              ≤ ENNReal.ofReal (C * (N : ℝ)⁻¹ * (w ^ 3)⁻¹)

/-- **Bounded moments of `Z_*`** (TeX lines 761--765): for every finite `r >= 1`,
`||Z_*||_{L^r} <= C_r`, uniformly in `N, nu, fIn, W, E, gamma`. -/
def trkX2ZMoments : Prop :=
  ∀ (T C0 m κ : ℝ), 0 < T → 3 < m → 0 < κ →
    ∃ c : ℝ, 0 < c ∧ ∃ L0 : ℝ, 0 < L0 ∧
      ∀ r : ℝ, 1 ≤ r → ∃ C : ℝ, 0 < C ∧
        ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
          ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
            (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
            IsData T C0 m κ ν fIn W E γ →
            lpNorm (sampleLaw N fIn W) r
                (fun ω => trkX2_Zstar c N (trkX2_initX ω))
              ≤ ENNReal.ofReal C

/-- **Moment bound for `D_*`** (TeX line 774): for every finite `r >= 1`,
`||D_*||_{L^r(P)} <= C_r L`. -/
def trkX2Dstar : Prop :=
  ∀ (T C0 m κ : ℝ), 0 < T → 3 < m → 0 < κ →
    ∃ c : ℝ, 0 < c ∧ ∃ L0 : ℝ, 0 < L0 ∧
      ∀ r : ℝ, 1 ≤ r → ∃ C : ℝ, 0 < C ∧
        ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
          ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
            (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
            IsData T C0 m κ ν fIn W E γ →
            ∀ Z : Config N × Noise N → ℝ → Config N, Solves T ν fIn W Z →
              lpNorm (sampleLaw N fIn W) r (trkX2_D c T N ν γ Z)
                ≤ ENNReal.ofReal (C * trkX2_L N)

/-- **Block X2, with shared scales.** One `c` and one `L0` work simultaneously for the
omega tail, all moments of `Z_*`, and all moments of `D_*`.  Sharing `c` is essential:
X3 uses the same `R = cℓ` in the component decomposition and in `D_*`. -/
def trkX2Shared : Prop :=
  ∀ (T C0 m κ : ℝ), 0 < T → 3 < m → 0 < κ →
    ∃ c : ℝ, 0 < c ∧ ∃ L0 : ℝ, 0 < L0 ∧
      (∃ C : ℝ, 0 < C ∧
        ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
          ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
            (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
            IsData T C0 m κ ν fIn W E γ →
            ∀ w : ℝ, 1 < w →
              (sampleLaw N fIn W)
                  {ω : Config N × Noise N | ENNReal.ofReal w < trkX2_omega (trkX2_initX ω)}
                ≤ ENNReal.ofReal (C * (N : ℝ)⁻¹ * (w ^ 3)⁻¹)) ∧
      (∀ r : ℝ, 1 ≤ r → ∃ C : ℝ, 0 < C ∧
        ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
          ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
            (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
            IsData T C0 m κ ν fIn W E γ →
            lpNorm (sampleLaw N fIn W) r
                (fun ω => trkX2_Zstar c N (trkX2_initX ω))
              ≤ ENNReal.ofReal C) ∧
      (∀ r : ℝ, 1 ≤ r → ∃ C : ℝ, 0 < C ∧
        ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
          ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
            (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
            IsData T C0 m κ ν fIn W E γ →
            ∀ Z : Config N × Noise N → ℝ → Config N, Solves T ν fIn W Z →
              lpNorm (sampleLaw N fIn W) r (trkX2_D c T N ν γ Z)
                ≤ ENNReal.ofReal (C * trkX2_L N))

/-- **Block X2.** The initial-component estimates of TeX lines 754--782, exported with
common `c` and `L0` so that they can be used together in X3. -/
def trkX2All : Prop := trkX2Shared

end VPFPChaos.Tracking.Interface
