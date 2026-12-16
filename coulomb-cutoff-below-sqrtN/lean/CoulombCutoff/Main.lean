module

public import CoulombCutoff.Short.S1Intro.LogBound
public import CoulombCutoff.Short.S1Intro.TVBound

/-!
# Statement layer: Theorem 1 of rev4

The headline statement `ShortMainStatement` (rev4 Theorem 1, `theo:main`, node A.S1.1), spelled
out clause by clause, and the non-vacuity statement `ShortMainNonVacuity` (infrastructure I1, I5).

For every sign `ω ∈ {1, -1}`, `T > 0`, `c > 0` and datum bounds `M, B` there is `C` such that
for every `D > 0` there is `C_D` such that for every short datum `fin`, every classical solution
`f` of Vlasov--Poisson with `f 0 = fin`, every `N ≥ 2` and every flow `Φ` of the particle system
with cutoff `K_ε`, `ε = N^{-51/100}`:
* (a) `Φ t` pushes `(f_in dz)^{⊗N}` to `F_N(t, Z) dZ`, `F_N = jointDensity` (the paper's
  "`F_N(t)` is the joint density", Q(ii); a clause here because `F_N` is defined explicitly);
* (b) `eq:log`: the `initialLaw`-measure of `{Z₀ | ∃ t ∈ [0,T], C N^{7/50} < |λ(t)|}` is at most
  `C_D N^{-D}`;
* (c) `eq:tv`: for `1 ≤ k ≤ N` and `t ∈ [0,T]`,
  `tvDist (F_N^{(k)}(t)) (f_t^{⊗k}) ≤ C √k N^{-43/100}`.

Differs from the paper: D1 (`f` on all `t ∈ ℝ`), D2 (`tvDist`, Mathlib's full `L¹` mass `|μ - ν|(univ)`, the paper's "total variation"), D3 (outer measure), D4 (`f` is
any classical solution, `eq:bounds` derived), D5 (`(c)` deterministic, same `C` as `(b)`, `C`
independent of `D`), D6 (`N ≥ 2`).
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **Theorem 1 of rev4** (`theo:main`; A.S1.1): the density, `eq:log` and `eq:tv`. -/
def ShortMainStatement : Prop :=
  ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B : ℝ, ∃ C : ℝ, ∀ D : ℝ, 0 < D → ∃ C_D : ℝ,
    ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
      IsClassicalVPSolution ω f → f 0 = fin →
      ∀ N : ℕ, 2 ≤ N → ∀ Φ : ℝ → Config N → Config N,
        IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ →
        (∀ t : ℝ, (initialLaw fin N).map (Φ t) =
          volume.withDensity (fun Z => ENNReal.ofReal (jointDensity Φ fin t Z))) ∧
        initialLaw fin N {Z₀ | ∃ t ∈ Set.Icc (0 : ℝ) T,
            C * (N : ℝ) ^ (7 / 50 : ℝ) < |logRatio Φ f fin t Z₀|} ≤
          ENNReal.ofReal (C_D * (N : ℝ) ^ (-D)) ∧
        ∀ k : ℕ, ∀ hk : k ≤ N, 1 ≤ k → ∀ t ∈ Set.Icc (0 : ℝ) T,
          tvDist (marginalLaw Φ fin t k hk) (productLaw f t k) ≤
            C * Real.sqrt k * (N : ℝ) ^ (-(43 / 100 : ℝ))

/-- Non-vacuity of Theorem 1 (I1, I5): short data exist; every short datum has a classical
solution on `ℝ` (D1); the particle system has a flow for every `N ≥ 2`. -/
def ShortMainNonVacuity : Prop :=
  (∃ c M B : ℝ, ∃ fin : Phase → ℝ, IsShortDatum c M B fin) ∧
  (∀ ω ∈ ({1, -1} : Set ℝ), ∀ c M B : ℝ, ∀ fin : Phase → ℝ, IsShortDatum c M B fin →
    ∃ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f ∧ f 0 = fin) ∧
  (∀ ω ∈ ({1, -1} : Set ℝ), ∀ N : ℕ, 2 ≤ N →
    ∃ Φ : ℝ → Config N → Config N, IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ)

end CoulombCutoff
