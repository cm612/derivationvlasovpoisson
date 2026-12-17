module

public import CoulombCutoff.Long.S1Intro.Defs
public import CoulombCutoff.Setting.Data
public import CoulombCutoff.Setting.Densities
public import CoulombCutoff.Setting.CutoffKernel
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

/-!
# Statement layer: Theorem 1 of rev3

The headline statement `LongMainStatement` of the long paper rev3 (Theorem 1, `theo:main`,
"Trajectories and marginals", L184-217; node B.1.1), clause by clause. The theorem `long_main_holds` is in
`CoulombCutoff/MainTheoremLong.lean` (the top module of Stage B, which imports the assemblies).

For every sign `ω ∈ {1, -1}`, `T > 0`, `β ∈ [1/2, 14/25]`, dispersion constant `c > 0`, kernel
constant `C₀`, `D > 0`, `ν > 0` and datum `(W, n, f_in)` of `eq:data` (`IsLongDatum`) there is
`C` such that for every classical solution `f` with `f 0 = f_in` satisfying
`β ≤ 67/120 ∨ eq:disp(T, c)`, every family `φ` of its characteristics, every `N ≥ 2`, every
cutoff kernel `K_ε` of the class `eq:core` with `ε = N^{-β}` and constant `C₀`, and every flow
`Φ` of the particle system `eq:newton` with kernel `K_ε`:
* `Φ t` pushes `(f_in dz)^{⊗N}` to `F_N(t, Z) dZ`, `F_N = jointDensity` (the paper's "`F_N(t)`
  the joint probability density", L169; a clause because `F_N` is defined explicitly);
* `eq:max` and `eq:likelihood` hold together with probability `≥ 1 - C N^{-D}`: the
  `initialLaw`-measure of the configurations `Z₀` where
  `max_i sup_{t ≤ T} d(Z_i(t), Z̄_i(t)) ≤ C η` (`Z̄_i(t) = φ_{t,0}(Z_i(0))`, `η = (Nε)^{-1/2}`)
  or `sup_{t ≤ T} |log(F_N(t,Z(t))/f_t^{⊗N}(Z(t)))| ≤ C N^{α_β + ν}` fails is `≤ C N^{-D}`;
* `eq:tv`: for `1 ≤ k ≤ N` and `t ∈ [0, T]`,
  `‖F_N^{(k)}(t) - f_t^{⊗k}‖_TV ≤ C √k N^{-b_β + ν}`.

Reading of the printed statement:
* the extended range (L190-199): one statement for `β ∈ [1/2, 14/25]` with the hypothesis
  `β ≤ 67/120 ∨ DispersionHyp ω f T c` and `C` chosen after `c` (D17); for `β ≤ 67/120` this is
  the paper's `c`-free statement (take `c = 1`), so `C` depends on `c` only in the extended range;
* constants (L200-202): `C` depends on `ω, T, β, C₀, D, ν, c` and the datum `(W, n, f_in)` of
  `eq:data` ("the data in `eq:data`"; `IsLongDatum` packages its constants existentially, so the
  datum itself is the parameter), and is chosen before `f`, `N`, `K_ε`, `Φ`. Uniformity over all
  data with the same `eq:data` constants is not claimed: by Remark 2(iii) (L240-242) the paper's
  constants also depend on bounds on the classical solution on `[-1, T+1]`, which are functions
  of the datum not controlled by the `eq:data` constants in the paper (G1); the same `C` serves
  as probability constant and as constant in `eq:max`, `eq:likelihood`, `eq:tv`, as printed;
* `eq:tv` is deterministic, with the same `C` (D5, Q2);
* "`|log …| = +∞` when the denominator vanishes" (L181-182): the good event requires
  `0 < F_N(t, Z(t))` and `0 < f_t^{⊗N}(Z(t))` at every `t ∈ [0, T]` (D15, Q3).
Differs from the paper: D1 (`f` on all `t ∈ ℝ`), D2 (`tvDist`), D3 (outer measure, no
measurability claimed), D4 (`f` any classical solution with `f 0 = f_in`), D6 (`N ≥ 2`), D19
(all flows `Φ`), `φ` any characteristic family (unique, A.I4.1).

Main declarations: `LongMainStatement`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **Theorem 1 of rev3** (`theo:main`, L184-217; B.1.1): the joint density, `eq:max` and
`eq:likelihood` with probability `≥ 1 - C N^{-D}`, and `eq:tv` (see the module docstring for the
reading of the quantifiers). -/
def LongMainStatement : Prop :=
  ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25), ∀ c : ℝ, 0 < c →
  ∀ C₀ D ν : ℝ, 0 < D → 0 < ν →
  ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin → ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      (β ≤ 67 / 120 ∨ DispersionHyp ω f T c) →
      ∀ φ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristic ω f φ →
      ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
      ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
        (∀ t : ℝ, (initialLaw fin N).map (Φ t) =
          volume.withDensity (fun Z => ENNReal.ofReal (jointDensity Φ fin t Z))) ∧
        initialLaw fin N {Z₀ | ¬ ((∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T,
              phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤ C * etaScale β N) ∧
            ∀ t ∈ Set.Icc (0 : ℝ) T, 0 < jointDensity Φ fin t (Φ t Z₀) ∧
              0 < ∏ i, f t (Φ t Z₀ i) ∧
              |logRatio Φ f fin t Z₀| ≤ C * (N : ℝ) ^ (alphaBeta β + ν))} ≤
          ENNReal.ofReal (C * (N : ℝ) ^ (-D)) ∧
        ∀ k : ℕ, ∀ hk : k ≤ N, 1 ≤ k → ∀ t ∈ Set.Icc (0 : ℝ) T,
          tvDist (marginalLaw Φ fin t k hk) (productLaw f t k) ≤
            C * Real.sqrt k * (N : ℝ) ^ (-bBeta β + ν)

end CoulombCutoff
