module

public import CoulombCutoff.Long.S2Law.PropLog
public import CoulombCutoff.Long.S2Law.Conventions
public import CoulombCutoff.Long.S2Law.Bounds

/-!
# The logarithmic ratio and its canonical decomposition (rev3 `eq:log`, `eq:U`, `eq:canonical`)

Realises the displays of rev3 §2.1 after `eq:score` (L570-594; node B.2.10, R3.2.3-R3.2.4): with
`G_t = g_t^{⊗N}` and `λ(t) = log(F_N(t, Z(t)) / G_t(Z(t)))` along a particle path,
`λ(0) ≤ C`, `λ̇ = 𝓡(t, Z) = -∑_i ψ_t(z_i)·ΔF_i`, `ΔF_i = F_i - E_t(x_i)` (`eq:log`; `𝓡` is
defined on the whole space and bounded by `N^{1+o(1)} ε^{-2}`); and for an odd kernel `Q`,
`E^Q = Q * ρ_{g_t}`, `U^Q_t(z, z') = (ψ_t(z) - ψ_t(z')) · Q(x - x') - ψ_t(z)·E^Q(x) -
ψ_t(z')·E^Q(x')` (`eq:U`), `𝓡 = -N⁻¹ ∑_{i<j} U^{K_ε}_t(z_i, z_j) + ∑_i ψ_t(z_i) ·
(E_t - (1 - 1/N) E^{K_ε})(x_i)` (`eq:canonical`); `U^Q_t` has mean zero in either argument, the
field difference is `O(N⁻¹ + ε²)` and the whole last sum costs `N^{o(1)}`. This generalises
rev4 `logRatio_deriv` (A.S2.2) and `eq:centred` (A.S2.6) from `f_t` to `g_t`.

Lean form:
* `kernelField Q g t x = ∫ ρ_{g_t}(y) Q(x - y) dy`, the paper's `E^Q = Q * ρ_{g_t}`;
  `selfField ω f t = kernelField (coulombKernel ω) f t`;
* the data are `LongData`, `LongSolution` (B.2.14), `g = referenceDensity ϕ Cg W fin φ N`
  (B.2.8), `K_ε` of the class `eq:core` with constant `C₀` and `ε = cutoffScale β N`, `Φ` a flow
  of `K_ε`; constants depend on the data and `C₀` and are chosen before `f, N, K_ε, Φ`;
* `logRatio_deriv_long`: `λ(0) ≤ C` for `initialLaw`-a.e. `Z₀` (the paper's "wherever `F_N > 0`":
  on the null set `{F_N = 0}` the junk value `log 0 = 0` makes `λ(0)` meaningless, D15), the
  derivative of `λ` at every `Z₀` and every `t ∈ [0, T]` is `longRcal` (`𝓡` of `PropLog`), and
  `|𝓡| ≤ C_σ N^{1+σ} ε^{-2}` for every `σ > 0` on all of `Config N` (`N^{o(1)}`: D16);
* `UQ_eq_explicit`: the doubly centred kernel `UQ` of Stage A (`UQ (g_t dz) ψ_t Q`) equals the
  explicit `eq:U` for `ψ_t = score g_t`, bounded odd measurable `Q` (reconciliation of the two
  forms: the paper's `U^Q` is not centred by hand);
* `canonical_decomposition`: `eq:canonical` for all `Z` and `t ∈ [0, T]` (an algebraic identity),
  mean zero in each argument, the field difference bound `C (N⁻¹ + ε²)` and the cost `C_σ N^σ`.
Differs from the paper: "`N^{o(1)}`" is `∀ σ > 0, ≤ C_σ N^σ` (D16); `E^Q` is only considered for
bounded measurable odd `Q` (`Q = K_ε`); the `O(·)` bound of the field difference needs `N ≥ 2`,
`t ∈ [0, T]` (the paper's range `[-1, T+1]` is not needed here).

Main declarations: `kernelField`, `logRatio_deriv_long`, `UQ_eq_explicit`,
`canonical_decomposition`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- `E^Q(x) = (Q * ρ_{g_t})(x) = ∫ ρ_{g_t}(y) Q(x - y) dy` (rev3 `eq:U`, L583-584; B.2.10). -/
noncomputable def kernelField (Q : Pos → Pos) (g : ℝ → Phase → ℝ) (t : ℝ) (x : Pos) : Pos :=
  ∫ y, spatialDensity g t y • Q (x - y)

/-- `selfField ω f t = kernelField (coulombKernel ω) f t` (definitional; B.2.10). -/
theorem selfField_eq_kernelField (ω : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) :
    selfField ω f t = kernelField (coulombKernel ω) f t := rfl

/-- **`eq:log`** (rev3 L570-579, R3.2.3; B.2.10): `λ(0) ≤ C` a.e., `λ̇ = 𝓡` along every particle
path on `[0, T]`, and `|𝓡| ≲ N^{1+σ} ε^{-2}` everywhere. -/
theorem logRatio_deriv_long :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₀ : ℝ, ∃ C : ℝ, ∃ Cσ : ℝ → ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
      (∀ᵐ Z₀ ∂(initialLaw fin N),
        logRatio Φ (referenceDensity ϕ Cg W fin φ N) fin 0 Z₀ ≤ C) ∧
      (∀ Z₀ : Config N, ∀ t ∈ Set.Icc (0 : ℝ) T,
        HasDerivAt (fun s => logRatio Φ (referenceDensity ϕ Cg W fin φ N) fin s Z₀)
          (longRcal ω f (referenceDensity ϕ Cg W fin φ N) Kε t (Φ t Z₀)) t) ∧
      (∀ σ : ℝ, 0 < σ → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ Z : Config N,
        |longRcal ω f (referenceDensity ϕ Cg W fin φ N) Kε t Z| ≤
          Cσ σ * (N : ℝ) ^ (1 + σ) * (cutoffScale β N)⁻¹ ^ 2) := by
  sorry

/-- **`eq:U`** (rev3 L583-587; B.2.10): for the score `ψ_t = ∇_v log g_t`, `μ_t = g_t dz` and a
bounded measurable odd kernel `Q`, the doubly centred kernel `UQ` of Stage A is
`(ψ(z) - ψ(z'))·Q(x - x') - ψ(z)·E^Q(x) - ψ(z')·E^Q(x')`. -/
theorem UQ_eq_explicit :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg →
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ Q : Pos → Pos, Measurable Q → (∃ B : ℝ, ∀ x, ‖Q x‖ ≤ B) →
    (∀ x, Q (-x) = -Q x) → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z z' : Phase,
      UQ (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
          (score (referenceDensity ϕ Cg W fin φ N) t) Q z z' =
        inner ℝ (score (referenceDensity ϕ Cg W fin φ N) t z -
            score (referenceDensity ϕ Cg W fin φ N) t z') (Q (z.1 - z'.1)) -
          inner ℝ (score (referenceDensity ϕ Cg W fin φ N) t z)
            (kernelField Q (referenceDensity ϕ Cg W fin φ N) t z.1) -
          inner ℝ (score (referenceDensity ϕ Cg W fin φ N) t z')
            (kernelField Q (referenceDensity ϕ Cg W fin φ N) t z'.1) := by
  sorry

/-- **`eq:canonical`** (rev3 L588-594, R3.2.4; B.2.10): with `U = UQ (g_t dz) ψ_t K_ε`,
`𝓡 = -N⁻¹ ∑_{i<j} U(z_i, z_j) + ∑_i ψ_t(z_i)·(E_t - (1 - 1/N) E^{K_ε})(x_i)` for every `Z` and
`t ∈ [0, T]`; `U` has mean zero in each argument; `|E_t - (1 - 1/N) E^{K_ε}| ≤ C (N⁻¹ + ε²)`;
and `|∑_i ψ_t(z_i)·(E_t - (1 - 1/N) E^{K_ε})(x_i)| ≤ C_σ N^σ` for every `σ > 0`. -/
theorem canonical_decomposition :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₀ : ℝ, ∃ C : ℝ, ∃ Cσ : ℝ → ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      (∀ Z : Config N,
        longRcal ω f (referenceDensity ϕ Cg W fin φ N) Kε t Z =
          -(N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i,
              UQ (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
                (score (referenceDensity ϕ Cg W fin φ N) t) Kε (Z i) (Z j) +
            ∑ i, inner ℝ (score (referenceDensity ϕ Cg W fin φ N) t (Z i))
              (selfField ω f t (Z i).1 -
                (1 - (N : ℝ)⁻¹) • kernelField Kε (referenceDensity ϕ Cg W fin φ N) t (Z i).1)) ∧
      (∀ z : Phase,
        ∫ z', UQ (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
            (score (referenceDensity ϕ Cg W fin φ N) t) Kε z z'
            ∂(vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) = 0 ∧
        ∫ z', UQ (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
            (score (referenceDensity ϕ Cg W fin φ N) t) Kε z' z
            ∂(vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) = 0) ∧
      (∀ x : Pos, ‖selfField ω f t x -
          (1 - (N : ℝ)⁻¹) • kernelField Kε (referenceDensity ϕ Cg W fin φ N) t x‖ ≤
        C * ((N : ℝ)⁻¹ + cutoffScale β N ^ 2)) ∧
      (∀ σ : ℝ, 0 < σ → ∀ Z : Config N,
        |∑ i, inner ℝ (score (referenceDensity ϕ Cg W fin φ N) t (Z i))
          (selfField ω f t (Z i).1 -
            (1 - (N : ℝ)⁻¹) • kernelField Kε (referenceDensity ϕ Cg W fin φ N) t (Z i).1)| ≤
          Cσ σ * (N : ℝ) ^ σ) := by
  sorry

end CoulombCutoff
