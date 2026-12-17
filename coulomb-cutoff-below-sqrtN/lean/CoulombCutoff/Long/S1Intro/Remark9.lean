module

public import CoulombCutoff.MainTheoremLong
public import CoulombCutoff.Infra.Fluct.FournierGuillin

/-!
# Remark 9 of rev3: `W₁` rate `N^{-1/6}` on path space

Realises Remark 9 of rev3 (L789-800; node B.1.15): "For independent initial data with a phase moment
of order `q > 6/5`, the expected `W₁` distance on paths with the uniform metric between the empirical
law and the law of a Vlasov characteristic is of order `N^{-1/6}`. Indeed use Fournier and Guillin
[FG, Theorem 1] at time zero, Lipschitz continuity of the map into path space and `eq:max`, with the
deterministic bound `ℰ_N ≲_T 1 + ε^{-2}` on the exception. Conversely `N` balls of radius `c N^{-1/6}` at
time zero cover at most half the mass for `c` small. A first moment suffices for convergence by the
law of large numbers."

Lean form (the Wasserstein distance and the empirical measure are `wasserstein1`, `empiricalMeasure`,
B.I7.7; the path space is `C([0,T], Phase)` with the uniform metric and Borel `σ`-algebra
(`pathMeasurableSpace`)):
* `particlePath`, `pathEmpirical`: the paths `t ↦ Z_i(t)` of the particles and their empirical law
  `N⁻¹ ∑_i δ_{Z_i(·)}`; `refPath`, `vlasovPathLaw`: the law of the Vlasov characteristic
  `t ↦ φ_{t,0}(Z)`, `Z ∼ f_in dz`;
* `remark9_upper`: `E W₁(empirical law, law of a Vlasov characteristic) ≤ C N^{-1/6}` for a datum with a
  moment of order `q > 6/5`;
* `remark9_lower`: for every datum (no moment) there is `c > 0` such that for every `N` and every
  initial configuration `c N^{-1/6} ≤ W₁(…)` (the time-zero marginal already forces it);
* `remark9_lln`: with a first moment only, `E W₁ → 0`.
"Of order" is the pair of bounds `remark9_upper`/`remark9_lower`.

Differs from the paper: the paths are continuous maps `[0,T] → Phase` with the sup-product
(max) metric on `Phase` (equivalent to the paper's, constants change); `E` is a lower integral in
`ℝ≥0∞`; the hypotheses of Theorem 1 as in `LongMainStatement` (extended range, D17), `C` chosen before
`f, N, K_ε, Φ`; `particlePath`, `refPath` have the junk value `0` off the event that the path is
continuous (it always is for a flow and for characteristics).

Main declarations: `pathMeasurableSpace`, `particlePath`, `pathEmpirical`, `refPath`,
`vlasovPathLaw`, `remark9_upper`, `remark9_lower`, `remark9_lln`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Filter Topology

/-- The Borel `σ`-algebra of path space `C([0,T], Phase)` (Mathlib has no instance; B.1.15). -/
noncomputable instance pathMeasurableSpace (T : ℝ) : MeasurableSpace C(Set.Icc (0 : ℝ) T, Phase) :=
  borel _

/-- The path `t ↦ Z_i(t)` of particle `i` (junk value `0` if not continuous; B.1.15). -/
noncomputable def particlePath (T : ℝ) {N : ℕ} (Φ : ℝ → Config N → Config N) (Z₀ : Config N)
    (i : Fin N) : C(Set.Icc (0 : ℝ) T, Phase) :=
  open scoped Classical in
  if h : Continuous (fun t : Set.Icc (0 : ℝ) T => Φ (t : ℝ) Z₀ i) then ⟨_, h⟩ else 0

/-- The empirical law `N⁻¹ ∑_i δ_{Z_i(·)}` of the particle paths on `C([0,T], Phase)` (B.1.15). -/
noncomputable def pathEmpirical (T : ℝ) {N : ℕ} (Φ : ℝ → Config N → Config N) (Z₀ : Config N) :
    Measure C(Set.Icc (0 : ℝ) T, Phase) :=
  empiricalMeasure (fun i => particlePath T Φ Z₀ i)

/-- The reference path `t ↦ φ_{t,0}(z)` (junk value `0` if not continuous; B.1.15). -/
noncomputable def refPath (T : ℝ) (φ : ℝ → ℝ → Phase → Phase) (z : Phase) :
    C(Set.Icc (0 : ℝ) T, Phase) :=
  open scoped Classical in
  if h : Continuous (fun t : Set.Icc (0 : ℝ) T => φ (t : ℝ) 0 z) then ⟨_, h⟩ else 0

/-- The law of a Vlasov characteristic with `f_in dz`-distributed initial point (B.1.15). -/
noncomputable def vlasovPathLaw (T : ℝ) (φ : ℝ → ℝ → Phase → Phase) (fin : Phase → ℝ) :
    Measure C(Set.Icc (0 : ℝ) T, Phase) :=
  (initialMeasure fin).map (refPath T φ)

/-- **Remark 9, upper bound** (rev3 L789-797; B.1.15): with a moment of order `q > 6/5`,
`E W₁(μ_N, Law(φ_{·,0}(Z))) ≤ C N^{-1/6}` on path space. -/
theorem remark9_upper :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25), ∀ c : ℝ, 0 < c →
    ∀ C₀ q : ℝ, 6 / 5 < q →
    ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin →
      Integrable (fun z : Phase => ‖z‖ ^ q) (initialMeasure fin) → ∃ C : ℝ,
      ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      (β ≤ 67 / 120 ∨ DispersionHyp ω f T c) →
      ∀ φ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristic ω f φ →
      ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
      ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
        ∫⁻ Z₀, wasserstein1 (pathEmpirical T Φ Z₀) (vlasovPathLaw T φ fin) ∂(initialLaw fin N) ≤
          ENNReal.ofReal (C * (N : ℝ) ^ (-(1 / 6 : ℝ))) := by
  sorry

/-- **Remark 9, lower bound** (rev3 L797-798; B.1.15): `N` balls of radius `c N^{-1/6}` at time zero
cover at most half the mass for `c` small, so `W₁ ≥ c' N^{-1/6}` for every configuration. -/
theorem remark9_lower :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T →
    ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin → ∃ c' : ℝ, 0 < c' ∧
      ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      ∀ φ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristic ω f φ →
      ∀ N : ℕ, 1 ≤ N → ∀ Kε : Pos → Pos, ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
      ∀ Z₀ : Config N,
        ENNReal.ofReal (c' * (N : ℝ) ^ (-(1 / 6 : ℝ))) ≤
          wasserstein1 (pathEmpirical T Φ Z₀) (vlasovPathLaw T φ fin) := by
  sorry

/-- **Remark 9, first moment** (rev3 L798-799; B.1.15): with only a first moment, `E W₁ → 0`. -/
theorem remark9_lln :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25), ∀ c : ℝ, 0 < c →
    ∀ C₀ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin →
      Integrable (fun z : Phase => ‖z‖) (initialMeasure fin) →
      ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      (β ≤ 67 / 120 ∨ DispersionHyp ω f T c) →
      ∀ φ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristic ω f φ →
      ∀ Kε : ℕ → Pos → Pos, (∀ N : ℕ, 2 ≤ N → IsCutoffKernel ω (cutoffScale β N) C₀ (Kε N)) →
      ∀ Φ : (N : ℕ) → ℝ → Config N → Config N, (∀ N : ℕ, 2 ≤ N → IsParticleFlow (Kε N) (Φ N)) →
        Tendsto (fun N : ℕ => ∫⁻ Z₀, wasserstein1 (pathEmpirical T (Φ N) Z₀)
          (vlasovPathLaw T φ fin) ∂(initialLaw fin N)) atTop (𝓝 0) := by
  sorry

end CoulombCutoff
