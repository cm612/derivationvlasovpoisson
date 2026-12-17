module

public import CoulombCutoff.Long.S1Intro.FluctDefs

/-!
# Theorem 4 of rev3: fluctuations (`theo:fluct`)

Realises Theorem 4 of rev3 ("Fluctuations", L304-327; node B.1.5): under the assumptions of
Theorem 1, with `𝒵_N(t) = N^{-1/2} ∑_i (δ_{Z_i(t)} - f_t dz)` and
`⟨𝒴_N(t), φ⟩ = ⟨𝒵_N(0), b_0^{t,φ}⟩`, for any `r > 3` and `ν > 0`,
`(E sup_{0 ≤ t ≤ T} ‖𝒵_N(t) - 𝒴_N(t)‖²_{H^{-r}(ℝ⁶)})^{1/2} ≲_{r,ν}
N^{-(1/2 - α_β) min(1, (r-3)/2) + ν}`; moreover `𝒵_N` converges in law in
`C([0,T], H^{-r}(ℝ⁶))` to the centred Gaussian process `𝒵` with covariance on smooth compactly
supported tests `E⟨𝒵(t), φ⟩⟨𝒵(t'), φ'⟩ = Cov_{f_in}(b_0^{t,φ}, b_0^{t',φ'})`.

Lean form (`FluctStatement = FluctRegularityStatement ∧ FluctRateStatement ∧
FluctLimitStatement`):
* regularity (G4, G5): for every sample, `𝒵_N(t)` and `𝒴_N(t)`, `t ∈ [0, T]`, are genuine
  elements of `H^{-r}` (their Fourier transforms lie in `L²((1 + |ξ|²)^{-r} dξ)`, so the junk
  value `0` of `fluctElement`, `linFluctElement` is never taken), `t ↦ 𝒵_N(t)` is continuous
  (the paper's `𝒵_N ∈ C([0,T], H^{-r})`, L319-320, so `fluctPath` is the path of `𝒵_N`), the path
  map `Z₀ ↦ 𝒵_N(·)` is Borel measurable (so the integrals `∫ g(path)` below are not junk), and
  the supremum `sup_{t ≤ T} ‖𝒵_N(t) - 𝒴_N(t)‖²` is a.e.-measurable (so the `lintegral` of the
  rate is the expectation `E sup` and not a lower integral); for every kernel of the class
  `eq:core` (any `ε > 0`, `C₀`) and every `N`;
* `H^{-r}(ℝ⁶)` is `HNeg r` (Fourier side, B.I7.1); `𝒵_N(t)` is `fluctElement r f t (Φ t Z₀)`,
  `𝒴_N(t)` is `linFluctElement r f b t Z₀` (B.1.13), `b` any solution family of `eq:adjoint`
  with `C²_b` bounds (`IsAdjointFamily`; unique);
* rate: `E sup` is the `lintegral` over `initialLaw` of `⨆_{t ∈ [0,T]} ‖𝒵_N(t) - 𝒴_N(t)‖²`, and
  the square root bound is stated squared; `C` ("`≲_{r,ν}`") depends on `r, ν` and the
  dependencies of Theorem 1 (`ω, T, β, C₀, c`, the datum), chosen before `f, b, N, K_ε, Φ`;
* limit: there is a probability measure `μ𝒵` on `C([0,T], HNeg r)` (Borel, A.S5.11) which is
  Gaussian (`IsGaussian`), centred, with `∫ ⟨x(t), φ⟩⟨x(t'), φ'⟩ dμ𝒵 = Cov_{f_in}(b_0^{t,φ},
  b_0^{t',φ'})` for smooth compactly supported real `φ, φ'` (`hNegPairing`, B.I7.1), and for
  every sequence of kernels `K_ε` of the class (`ε = N^{-β}`) and flows `Φ N`, the laws of the
  paths `t ↦ 𝒵_N(t)` (`fluctPath`, A.S5.11) converge weakly to `μ𝒵`: `∫ g(path) d initialLaw →
  ∫ g dμ𝒵` for every bounded continuous `g` (as in `FluctuationPathLimit`). `μ𝒵` is chosen
  before the kernels and flows (it is determined by its covariance).
The assumptions of Theorem 1 and the extended range are read as in `LongMainStatement` (D6, D17,
D19). Differs from the paper: the test functions of the adjoint equation are `C²_b` (as printed,
L291); the `H^{-r}` norm omits the factor `(2π)^{-6}`.

Main declarations: `FluctRegularityStatement`, `FluctRateStatement`, `FluctLimitStatement`,
`FluctStatement` (the theorem `fluct_holds` is in `CoulombCutoff/MainTheoremLong.lean`, from
`fluct_of_pieces`).
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory ProbabilityTheory Filter Topology

/-- **Theorem 4 of rev3, regularity of the fields** (`theo:fluct`, L304-320; B.1.5, G4, G5): for
`r > 3`, every sample `Z₀`, every `t ∈ [0, T]`: the Fourier transforms of `𝒵_N(t)` and `𝒴_N(t)` are
in `L²((1 + |ξ|²)^{-r} dξ)` (no junk value); `t ↦ 𝒵_N(t)` is continuous on `[0, T]`
(`𝒵_N ∈ C([0,T], H^{-r})`); `Z₀ ↦ 𝒵_N(·)` is Borel measurable into `C([0,T], H^{-r})`; and
`Z₀ ↦ sup_{t ≤ T} ‖𝒵_N(t) - 𝒴_N(t)‖²` is a.e.-measurable for `(f_in dz)^{⊗N}`. Any cutoff kernel of
the class `eq:core` and any `N` (the paper asserts these for its kernels; they hold for every
Lipschitz kernel). -/
def FluctRegularityStatement : Prop :=
  ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ r : ℝ, 3 < r →
  ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin →
    ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      ∀ b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ, IsAdjointFamily ω f T b →
      ∀ N : ℕ, ∀ ε C₀ : ℝ, 0 < ε → ∀ Kε : Pos → Pos, IsCutoffKernel ω ε C₀ Kε →
      ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
        (∀ Z₀ : Config N, ∀ t ∈ Set.Icc (0 : ℝ) T,
          MemLp (fluctFourier f t (Φ t Z₀)) 2 (hNegWeight r) ∧
            MemLp (linFluctFourier f b t Z₀) 2 (hNegWeight r)) ∧
        (∀ Z₀ : Config N,
          Continuous (fun t : Set.Icc (0 : ℝ) T => fluctElement r f (t : ℝ) (Φ t Z₀))) ∧
        Measurable (fluctPath r T f Φ) ∧
        AEMeasurable (fun Z₀ : Config N => ⨆ t ∈ Set.Icc (0 : ℝ) T,
            ENNReal.ofReal (‖fluctElement r f t (Φ t Z₀) - linFluctElement r f b t Z₀‖ ^ 2))
          (initialLaw fin N)

/-- **Theorem 4 of rev3, rate** (`theo:fluct`, L312-318; B.1.5):
`E sup_{t ≤ T} ‖𝒵_N(t) - 𝒴_N(t)‖²_{H^{-r}} ≤ (C N^{-(1/2 - α_β) min(1, (r-3)/2) + ν})²`. -/
def FluctRateStatement : Prop :=
  ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25), ∀ c : ℝ, 0 < c →
  ∀ C₀ r ν : ℝ, 3 < r → 0 < ν →
  ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin → ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      (β ≤ 67 / 120 ∨ DispersionHyp ω f T c) →
      ∀ b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ, IsAdjointFamily ω f T b →
      ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
      ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
        ∫⁻ Z₀, ⨆ t ∈ Set.Icc (0 : ℝ) T,
            ENNReal.ofReal (‖fluctElement r f t (Φ t Z₀) - linFluctElement r f b t Z₀‖ ^ 2)
            ∂(initialLaw fin N) ≤
          ENNReal.ofReal
            ((C * (N : ℝ) ^ (-((1 / 2 - alphaBeta β) * min 1 ((r - 3) / 2)) + ν)) ^ 2)

/-- **Theorem 4 of rev3, convergence in law** (`theo:fluct`, L319-326; B.1.5): `𝒵_N` converges
in law in `C([0,T], H^{-r}(ℝ⁶))` to the centred Gaussian process with covariance
`E⟨𝒵(t), φ⟩⟨𝒵(t'), φ'⟩ = Cov_{f_in}(b_0^{t,φ}, b_0^{t',φ'})` on smooth compactly supported tests. -/
def FluctLimitStatement : Prop :=
  ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25), ∀ c : ℝ, 0 < c →
  ∀ C₀ r : ℝ, 3 < r →
  ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin →
    ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      (β ≤ 67 / 120 ∨ DispersionHyp ω f T c) →
      ∀ b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ, IsAdjointFamily ω f T b →
      ∃ μ𝒵 : Measure C(Set.Icc (0 : ℝ) T, HNeg r), IsProbabilityMeasure μ𝒵 ∧ IsGaussian μ𝒵 ∧
        (∫ x, x ∂μ𝒵 = 0) ∧
        (∀ t (ht : t ∈ Set.Icc (0 : ℝ) T) t' (ht' : t' ∈ Set.Icc (0 : ℝ) T),
          ∀ φ φ' : Phase → ℝ,
            ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
            ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ' → HasCompactSupport φ' →
            ∫ x, hNegPairing r (x ⟨t, ht⟩) φ * hNegPairing r (x ⟨t', ht'⟩) φ' ∂μ𝒵 =
              cov[b t φ 0, b t' φ' 0; initialMeasure fin]) ∧
        ∀ Kε : ℕ → Pos → Pos, (∀ N : ℕ, 2 ≤ N → IsCutoffKernel ω (cutoffScale β N) C₀ (Kε N)) →
        ∀ Φ : (N : ℕ) → ℝ → Config N → Config N, (∀ N : ℕ, 2 ≤ N → IsParticleFlow (Kε N) (Φ N)) →
        ∀ g : BoundedContinuousFunction C(Set.Icc (0 : ℝ) T, HNeg r) ℝ,
          Tendsto (fun N : ℕ => ∫ Z₀, g (fluctPath r T f (Φ N) Z₀) ∂(initialLaw fin N))
            atTop (𝓝 (∫ x, g x ∂μ𝒵))

/-- **Theorem 4 of rev3** (`theo:fluct`, L304-327; B.1.5): regularity of the fields, rate and
convergence in law. -/
def FluctStatement : Prop :=
  FluctRegularityStatement ∧ FluctRateStatement ∧ FluctLimitStatement

end CoulombCutoff
