module

public import CoulombCutoff.Long.S1Intro.Fluct
public import CoulombCutoff.Long.S7Fluct.Regularity
public import CoulombCutoff.Long.S7Fluct.HighFreq
public import CoulombCutoff.Infra.Fluct.HilbertCLT
public import CoulombCutoff.Infra.Fluct.Tightness
public import CoulombCutoff.Infra.Fluct.GaussianProcess
public import CoulombCutoff.Long.S7Fluct.Shear
public import CoulombCutoff.Long.S2Law.Deduction

/-!
# Central limit theorem and tightness (rev3 §7)

Realises the last paragraph of the proof of Theorem 4 (rev3 L2307-2315; node B.7.7, R3.7.7): "At
finitely many times the independent summands defining `Y^♯` satisfy the Hilbert space central limit
theorem by the uniform Fourier bound. For `0 < θ < min(1, r-3)` their increments before
normalisation are `O(|t-s|^θ)` in `H^{-r}` by the Lipschitz estimate. Expanding the `2m`-th moment of
the norm of the normalised increment, only `O_m(N^m)` terms without singleton indices survive, giving
`O_m(|t-s|^{2mθ})`. Take `2mθ > 1`. Kolmogorov's criterion gives tightness and undoing the shear proves
the convergence with the announced covariance."

Lean form (`𝒴_N(t)` is `linFluctElement r f b t Z₀`, B.1.13, a function of the initial sample only;
the sheared field `𝒴^♯_N(t) = (S_t)_# 𝒴_N(t)` is `shearLinFluctElement`, `Shear.lean`):
* `shear_fluct_increment_moments` (G46): `E ‖𝒴^♯_N(t) - 𝒴^♯_N(s)‖^{2m}_{H^{-r}} ≤ C_m |t - s|^{2mθ}`
  for all `N ≥ 1`, in the sheared coordinates as printed (L2309-2313: `φ_{t,ξ}` solves free
  transport, so the increments of the summands are `O(|t - s|^θ)` with no moment assumption). The
  same bound for the unsheared `𝒴_N` is false for `3 < n ≲ 4` (the increments of the summands
  are of size `min(1, |t - s| |ξ| |v|)`, whose `2m`-th moment is `≈ |t-s|^{n-3}`), so it is not
  stated;
* `linFluctPath_eq_unshearPath` (G46): for every sample the sheared path is continuous and the
  path of `𝒴_N` is the image of the sheared path under `unshearPath`, a continuous linear map
  (`exists_unshear_clm`);
* `fluct_clt_fidi`: for every finite set of times `I ⊆ [0,T]`, the vectors `(𝒴_N(t))_{t ∈ I}` in
  `I → HNeg r` (sup norm) converge weakly (against bounded continuous functions, as in
  `FluctLimitStatement`) to a centred Gaussian probability measure `ν_I` with covariance
  `∫ ⟨x(t), φ⟩⟨x(t'), φ'⟩ dν_I = Cov_{f_in}(b_0^{t,φ}, b_0^{t',φ'})` for smooth compactly supported
  tests (the paper's "Hilbert space CLT": `hilbert_clt_pi`, B.I7.2, on the sup-norm product, G50;
  the summands are bounded in `H^{-r}` by the uniform Fourier bound);
* `fluct_Y_path_limit`: the laws of the paths `t ↦ 𝒴_N(t)` (`linFluctPath`) converge weakly in
  `C([0,T], H^{-r})` to a centred Gaussian measure `μ𝒵` with this covariance. Route (L2307-2315):
  the sheared finite-dimensional laws converge (image of `fluct_clt_fidi` under
  `(u_t)_t ↦ (hNegVShear r (-t) u_t)_t`, `linFluctElement_eq_hNegVShear`, continuous mapping);
  hence the one-time sheared laws are tight (`isTightMeasureSet_of_tendstoInDistribution`, B.I7.3);
  with `shear_fluct_increment_moments` (`2mθ > 1`) `kolmogorov_tightness` gives tightness of the
  sheared paths (measurable by `measurable_shearLinFluctPath`), and `convergence_in_law_C` (B.I7.4)
  a limit `μ^♯`; undoing the shear (`exists_unshear_clm`, `linFluctPath_eq_unshearPath`, continuous
  mapping) gives the limit `μ𝒵 = U_# μ^♯` of the paths of `𝒴_N`, whose finite-dimensional laws are
  the `ν_I` (uniqueness of limits), hence Gaussian, centred and with the stated covariance
  (`isGaussian_map` or `isGaussian_of_isGaussianProcessLaw`, `integral_eq_zero_of_forall_eval`);
  the formulations are matched by `tendstoInDistribution_iff_tendsto_integral` (G47);
* `fluct_limit_of_rate`: the rate statement (`FluctRateStatement`, B.1.5) and `fluct_Y_path_limit`
  imply the convergence in law of `𝒵_N` (`FluctLimitStatement`): "undoing the shear" and passing from
  `𝒴_N` to `𝒵_N`, which differ by `o(1)` in `L²(H^{-r})` uniformly in time.

Differs from the paper: the paper does not write the identification of the limit (Q27); the
statements make explicit the covariance and the `HNeg r` structure. The probability measures `ν_I`,
`μ𝒵` are produced (existence), not given. `linFluctPath` carries the junk value `0` off the event
that `t ↦ 𝒴_N(t)` is continuous (it is, by the Lipschitz estimate, for `r > 3`).

Assembly of Theorem 4 (proved from the sorry'd pieces): `fluct_rate_of_pieces` (the rate, from
`fluct_rate_mean_square` and `rate_exponent_inequality`, B.7.6, with `a = a₀`,
`κ := min(κ₀/2, 1/200000)`, a mollifier, `C_g` and the characteristics chosen inside) and
`fluct_of_pieces` (`FluctStatement`, with `fluct_regularity`, `fluct_Y_path_limit` and
`fluct_limit_of_rate`).

Main declarations: `linFluctPath`, `FluctYPathLimit`, `shear_fluct_increment_moments`,
`linFluctPath_eq_unshearPath`, `fluct_clt_fidi`, `fluct_Y_path_limit`, `fluct_limit_of_rate`,
`fluct_rate_of_pieces`, `fluct_of_pieces`.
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

/-- **Increments of the sheared field `𝒴^♯_N`** (rev3 L2309-2313, R3.7.7; B.7.7, G46): for `r > 3`,
`0 < θ < min(1, r-3)` and `m ≥ 1`, `E ‖𝒴^♯_N(t) - 𝒴^♯_N(s)‖^{2m}_{H^{-r}} ≤ C |t - s|^{2mθ}`,
uniformly in `N ≥ 1` (the summands' increments are `O(|t - s|^θ)` in `H^{-r}` by the Lipschitz
estimate; only `O_m(N^m)` terms without singleton indices survive). -/
theorem shear_fluct_increment_moments :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
      IsLongDatum W n fin → ∀ r θ : ℝ, 3 < r → 0 < θ → θ < min 1 (r - 3) → ∀ m : ℕ, 1 ≤ m →
      ∃ C : ℝ, ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      ∀ b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ, IsAdjointFamily ω f T b →
      ∀ N : ℕ, 1 ≤ N → ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc (0 : ℝ) T,
        ∫⁻ Z₀, ENNReal.ofReal
            (‖shearLinFluctElement r f b t Z₀ - shearLinFluctElement r f b s Z₀‖ ^ (2 * m))
            ∂(initialLaw fin N) ≤
          ENNReal.ofReal (C * |t - s| ^ (2 * (m : ℝ) * θ)) := by
  sorry

/-- rev3 L2266-2271 and L2314-2315 (B.7.7, G46): for every sample the sheared path is continuous
(Lipschitz estimate `‖b_0^{t,φ_{t,ξ}} - b_0^{s,φ_{s,ξ}}‖_∞ ≲ |t - s| ⟨ξ⟩`), and the path of
`𝒴_N` is obtained from it by undoing the shear, `r > 3`. -/
theorem linFluctPath_eq_unshearPath {r : ℝ} (hr : 3 < r) {ω : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ} (hT : 0 < T) {W : Phase → ℝ} {n : ℝ}
    {fin : Phase → ℝ} (hfin : IsLongDatum W n fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin) {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ}
    (hb : IsAdjointFamily ω f T b) {N : ℕ} (Z₀ : Config N) :
    (∀ t : Set.Icc (0 : ℝ) T, shearLinFluctPath r T f b Z₀ t = shearLinFluctElement r f b t Z₀) ∧
      linFluctPath r T f b Z₀ = unshearPath r T (shearLinFluctPath r T f b Z₀) := by
  sorry

/-- **Finite-dimensional CLT for `𝒴_N`** (rev3 L2307-2308, R3.7.7; B.7.7): for every finite set `I`
of times in `[0,T]` the vectors `(𝒴_N(t))_{t∈I}` converge weakly to a centred Gaussian probability
measure `ν_I` on `I → H^{-r}` with the covariance `Cov_{f_in}(b_0^{t,φ}, b_0^{t',φ'})`. The target
carries the sup norm; the Hilbert space CLT applies through `hilbert_clt_pi` (B.I7.2, G50). -/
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

/-- **Tightness and convergence of `𝒴_N`** (rev3 L2307-2315, R3.7.7; B.7.7): tightness of the sheared
paths from `shear_fluct_increment_moments`, Kolmogorov's criterion (B.I7.3) and the
finite-dimensional CLT (B.I7.2), then undoing the shear (G46, G47; route in the module docstring). -/
theorem fluct_Y_path_limit : FluctYPathLimit := by
  sorry

/-- **Convergence in law of `𝒵_N`** (rev3 Theorem 4, second assertion, L319-326, via L2314-2315;
B.7.7): the rate (`FluctRateStatement`) and the convergence of `𝒴_N` give that of `𝒵_N`. -/
theorem fluct_limit_of_rate (hrate : FluctRateStatement) (hY : FluctYPathLimit) :
    FluctLimitStatement := by
  sorry

/-- **Theorem 4, rate, from the pieces of §7** (rev3 L2302-2305; B.1.5, B.7.6): `fluct_rate_mean_square`
with `a = a₀` and `κ < κ₀` from `rate_exponent_inequality`; `κ`, `ϕ`, `C_g` and the characteristics
are chosen inside. -/
theorem fluct_rate_of_pieces : FluctRateStatement := by
  intro ω hω T hT β hβ c hc C₀ r ν hr hν W n fin hfin
  obtain ⟨a₀, κ₀, ha₀, hκ₀, hineq⟩ := rate_exponent_inequality hβ hr hν
  set κ : ℝ := min (κ₀ / 2) (1 / 200000) with hκ
  have hκpos : 0 < κ := lt_min (by linarith) (by norm_num)
  have hκlt : κ < 1 / 100000 := (min_le_right _ _).trans_lt (by norm_num)
  have hκκ₀ : κ < κ₀ := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨ϕ, hϕ⟩ := exists_isMollifier
  obtain ⟨Cg, hCg⟩ := exists_mollifierConstant hfin hϕ
  have hdata : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hω, hT, hβ, hc, ⟨hκpos, hκlt⟩, hfin, hϕ, hCg⟩
  obtain ⟨C1, hC1⟩ := fluct_rate_mean_square ω T β c κ W n fin ϕ Cg hdata C₀ r a₀ hr ha₀
  obtain ⟨C2, hC2⟩ := hineq a₀ le_rfl κ ⟨hκpos, hκκ₀⟩
  refine ⟨Real.sqrt (max C1 0 * max C2 0), ?_⟩
  intro f hf hf0 hdisp b hb N hN Kε hK Φ hΦ
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hω
  obtain ⟨φ, hφ⟩ := exists_vlasovCharacteristic hω' hf
  have hsol : LongSolution ω T β c fin f φ := ⟨hf, hf0, hdisp, hφ⟩
  refine (hC1 f φ hsol b hb N hN Kε hK Φ hΦ).trans (ENNReal.ofReal_le_ofReal ?_)
  have hR : 0 ≤ rStar β κ N := by unfold rStar; positivity
  have hX0 : 0 ≤ Real.log N * rStar β κ N ^ (-(min 4 (2 * r - 6))) +
      (N : ℝ) ^ (1 - a₀ * (2 * r - 6)) := by positivity
  have hX := hC2 N hN
  have hN0 : (0 : ℝ) ≤ N := by positivity
  rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hN0]
  have hexp : (-((1 / 2 - alphaBeta β) * min 1 ((r - 3) / 2)) + ν) * ((2 : ℕ) : ℝ) =
      -((1 - 2 * alphaBeta β) * min 1 ((r - 3) / 2)) + 2 * ν := by push_cast; ring
  rw [hexp]
  calc C1 * (Real.log N * rStar β κ N ^ (-(min 4 (2 * r - 6))) +
        (N : ℝ) ^ (1 - a₀ * (2 * r - 6)))
      ≤ max C1 0 * (Real.log N * rStar β κ N ^ (-(min 4 (2 * r - 6))) +
        (N : ℝ) ^ (1 - a₀ * (2 * r - 6))) := mul_le_mul_of_nonneg_right (le_max_left _ _) hX0
    _ ≤ max C1 0 * (C2 * (N : ℝ) ^ (-((1 - 2 * alphaBeta β) * min 1 ((r - 3) / 2)) + 2 * ν)) :=
        mul_le_mul_of_nonneg_left hX (le_max_right _ _)
    _ ≤ max C1 0 * (max C2 0 *
          (N : ℝ) ^ (-((1 - 2 * alphaBeta β) * min 1 ((r - 3) / 2)) + 2 * ν)) := by
        gcongr
        exact le_max_left _ _
    _ = _ := by ring

/-- **Theorem 4 from the pieces of §7** (rev3 L304-327; B.1.5): `fluct_regularity`,
`fluct_rate_of_pieces`, `fluct_Y_path_limit` and `fluct_limit_of_rate`. -/
theorem fluct_of_pieces : FluctStatement :=
  ⟨fluct_regularity, fluct_rate_of_pieces,
    fluct_limit_of_rate fluct_rate_of_pieces fluct_Y_path_limit⟩

end CoulombCutoff
