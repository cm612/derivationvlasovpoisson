module

public import CoulombCutoff.Long.S1Intro.Fluct
public import CoulombCutoff.Long.S7Fluct.HighFreq
public import CoulombCutoff.Infra.Fluct.HilbertCLT
public import CoulombCutoff.Infra.Fluct.Tightness
public import CoulombCutoff.Infra.Fluct.GaussianProcess

/-!
# Central limit theorem and tightness (rev3 §7)

Realises the last paragraph of the proof of Theorem 4 (rev3 L2307-2315; node B.7.7, R3.7.7): "At
finitely many times the independent summands defining `Y^♯` satisfy the Hilbert space central limit
theorem by the uniform Fourier bound. For `0 < θ < min(1, r-3)` their increments before
normalisation are `O(|t-s|^θ)` in `H^{-r}` by the Lipschitz estimate. Expanding the `2m`-th moment of
the norm of the normalised increment, only `O_m(N^m)` terms without singleton indices survive, giving
`O_m(|t-s|^{2mθ})`. Take `2mθ > 1`. Kolmogorov's criterion gives tightness and undoing the shear proves
the convergence with the announced covariance."

Lean form (`𝒴_N(t)` is `linFluctElement r f b t Z₀`, B.1.13, a function of the initial sample only):
* `fluct_increment_moments`: `E ‖𝒴_N(t) - 𝒴_N(s)‖^{2m}_{H^{-r}} ≤ C_m |t - s|^{2mθ}` for all `N ≥ 1`;
* `fluct_clt_fidi`: for every finite set of times `I ⊆ [0,T]`, the vectors `(𝒴_N(t))_{t ∈ I}` in
  `I → HNeg r` converge weakly (against bounded continuous functions, as in `FluctLimitStatement`)
  to a centred Gaussian probability measure `ν_I` with covariance
  `∫ ⟨x(t), φ⟩⟨x(t'), φ'⟩ dν_I = Cov_{f_in}(b_0^{t,φ}, b_0^{t',φ'})` for smooth compactly supported
  tests (the paper's "Hilbert space CLT"; `hilbert_clt`, B.I7.2);
* `fluct_Y_path_limit`: the laws of the paths `t ↦ 𝒴_N(t)` (`linFluctPath`) converge weakly in
  `C([0,T], H^{-r})` to a centred Gaussian measure `μ𝒵` with this covariance (tightness from
  `fluct_increment_moments` and `kolmogorov_tightness`, finite-dimensional laws from
  `fluct_clt_fidi`, `convergence_in_law_C`; B.I7.3, B.I7.4);
* `fluct_limit_of_rate`: the rate statement (`FluctRateStatement`, B.1.5) and `fluct_Y_path_limit`
  imply the convergence in law of `𝒵_N` (`FluctLimitStatement`): "undoing the shear" and passing from
  `𝒴_N` to `𝒵_N`, which differ by `o(1)` in `L²(H^{-r})` uniformly in time.

Differs from the paper: the paper does not write the identification of the limit (Q27); the
statements make explicit the covariance and the `HNeg r` structure. The probability measures `ν_I`,
`μ𝒵` are produced (existence), not given. `linFluctPath` carries the junk value `0` off the event
that `t ↦ 𝒴_N(t)` is continuous (it is, by the Lipschitz estimate, for `r > 3`).

Main declarations: `linFluctPath`, `FluctYPathLimit`, `fluct_increment_moments`, `fluct_clt_fidi`,
`fluct_Y_path_limit`, `fluct_limit_of_rate`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory ProbabilityTheory Filter Topology

/-- The path `t ↦ 𝒴_N(t)` in `C([0,T], H^{-r})` (junk value `0` if it is not continuous; B.7.7). -/
noncomputable def linFluctPath (r T : ℝ) (f : ℝ → Phase → ℝ)
    (b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ) {N : ℕ} (Z₀ : Config N) :
    C(Set.Icc (0 : ℝ) T, HNeg r) :=
  open scoped Classical in
  if h : Continuous (fun t : Set.Icc (0 : ℝ) T => linFluctElement r f b (t : ℝ) Z₀) then
    ⟨_, h⟩ else 0

/-- **Increments of `𝒴_N`** (rev3 L2309-2313, R3.7.7; B.7.7): for `r > 3`, `0 < θ < min(1, r-3)`
and `m ≥ 1`, `E ‖𝒴_N(t) - 𝒴_N(s)‖^{2m}_{H^{-r}} ≤ C |t - s|^{2mθ}`, uniformly in `N ≥ 1`. -/
theorem fluct_increment_moments :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
      IsLongDatum W n fin → ∀ r θ : ℝ, 3 < r → 0 < θ → θ < min 1 (r - 3) → ∀ m : ℕ, 1 ≤ m →
      ∃ C : ℝ, ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      ∀ b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ, IsAdjointFamily ω f T b →
      ∀ N : ℕ, 1 ≤ N → ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc (0 : ℝ) T,
        ∫⁻ Z₀, ENNReal.ofReal (‖linFluctElement r f b t Z₀ - linFluctElement r f b s Z₀‖ ^ (2 * m))
            ∂(initialLaw fin N) ≤
          ENNReal.ofReal (C * |t - s| ^ (2 * (m : ℝ) * θ)) := by
  sorry

/-- **Finite-dimensional CLT for `𝒴_N`** (rev3 L2307-2308, R3.7.7; B.7.7): for every finite set `I`
of times in `[0,T]` the vectors `(𝒴_N(t))_{t∈I}` converge weakly to a centred Gaussian probability
measure `ν_I` on `I → H^{-r}` with the covariance `Cov_{f_in}(b_0^{t,φ}, b_0^{t',φ'})`. -/
theorem fluct_clt_fidi :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
      IsLongDatum W n fin → ∀ r : ℝ, 3 < r →
      ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      ∀ b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ, IsAdjointFamily ω f T b →
      ∀ I : Finset (Set.Icc (0 : ℝ) T), ∃ ν : Measure (I → HNeg r),
        IsProbabilityMeasure ν ∧ IsGaussian ν ∧ (∫ x, x ∂ν = 0) ∧
        (∀ t t' : I, ∀ φ φ' : Phase → ℝ,
          ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
          ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ' → HasCompactSupport φ' →
          ∫ x, hNegPairing r (x t) φ * hNegPairing r (x t') φ' ∂ν =
            cov[b ((t : Set.Icc (0 : ℝ) T) : ℝ) φ 0, b ((t' : Set.Icc (0 : ℝ) T) : ℝ) φ' 0;
              initialMeasure fin]) ∧
        ∀ g : BoundedContinuousFunction (I → HNeg r) ℝ,
          Tendsto (fun N : ℕ => ∫ Z₀, g (fun t : I => linFluctElement r f b (t : Set.Icc (0 : ℝ) T) Z₀)
              ∂(initialLaw fin N)) atTop (𝓝 (∫ x, g x ∂ν)) := by
  sorry

/-- **Convergence in law of `𝒴_N` in `C([0,T], H^{-r})`** (the linearised half of rev3 Theorem 4,
L319-326; B.7.7): the same statement as `FluctLimitStatement` for the paths of `𝒴_N`. -/
def FluctYPathLimit : Prop :=
  ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ r : ℝ, 3 < r →
  ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin →
    ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      ∀ b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ, IsAdjointFamily ω f T b →
      ∃ μ𝒵 : Measure C(Set.Icc (0 : ℝ) T, HNeg r), IsProbabilityMeasure μ𝒵 ∧ IsGaussian μ𝒵 ∧
        (∫ x, x ∂μ𝒵 = 0) ∧
        (∀ t (ht : t ∈ Set.Icc (0 : ℝ) T) t' (ht' : t' ∈ Set.Icc (0 : ℝ) T),
          ∀ φ φ' : Phase → ℝ,
            ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
            ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ' → HasCompactSupport φ' →
            ∫ x, hNegPairing r (x ⟨t, ht⟩) φ * hNegPairing r (x ⟨t', ht'⟩) φ' ∂μ𝒵 =
              cov[b t φ 0, b t' φ' 0; initialMeasure fin]) ∧
        ∀ g : BoundedContinuousFunction C(Set.Icc (0 : ℝ) T, HNeg r) ℝ,
          Tendsto (fun N : ℕ => ∫ Z₀, g (linFluctPath r T f b Z₀) ∂(initialLaw fin N))
            atTop (𝓝 (∫ x, g x ∂μ𝒵))

/-- **Tightness and convergence of `𝒴_N`** (rev3 L2310-2315, R3.7.7; B.7.7): from the moment bound,
Kolmogorov's criterion (B.I7.3) and the finite-dimensional CLT (B.I7.2). -/
theorem fluct_Y_path_limit : FluctYPathLimit := by
  sorry

/-- **Convergence in law of `𝒵_N`** (rev3 Theorem 4, second assertion, L319-326, via L2314-2315;
B.7.7): the rate (`FluctRateStatement`) and the convergence of `𝒴_N` give that of `𝒵_N`. -/
theorem fluct_limit_of_rate (hrate : FluctRateStatement) (hY : FluctYPathLimit) :
    FluctLimitStatement := by
  sorry

end CoulombCutoff
