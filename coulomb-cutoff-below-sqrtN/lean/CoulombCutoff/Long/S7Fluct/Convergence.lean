module

public import CoulombCutoff.Long.S1Intro.Fluct
public import CoulombCutoff.Long.S7Fluct.Regularity
public import CoulombCutoff.Long.S7Fluct.HighFreq
public import CoulombCutoff.Infra.Fluct.HilbertCLT
public import CoulombCutoff.Infra.Fluct.Tightness
public import CoulombCutoff.Infra.Fluct.GaussianProcess
public import CoulombCutoff.Long.S7Fluct.Shear
public import CoulombCutoff.Long.S2Law.Deduction
public import CoulombCutoff.Long.S7Fluct.ConvergenceAux
public import CoulombCutoff.Long.S7Fluct.OneParticle
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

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

Proof structure (B.7.7). `linFluctPath_eq_unshearPath` is proved from the continuity in time of
the sheared field (`continuous_shearLinFluctElement_time`, `ConvergenceAux.lean`, the Lipschitz
estimate) and joint continuity of the shear. `fluct_Y_path_limit` is proved from
`shear_fidi_limit` (proved from `fluct_clt_fidi`), `shear_path_tight` (proved from
`shear_fluct_increment_moments`, `kolmogorov_tightness`, Le Cam), `shear_path_limit` (proved from
`convergence_in_law_C`, `isGaussian_of_isGaussianProcessLaw`); the fidis of `μ𝒵 = U_# μ^♯` are the
`ν_I` by `tendstoInDistribution_unique`, which gives the mean (`integral_eq_zero_of_forall_eval`) and
the covariance (with `continuous_hNegPairing`). `fluct_limit_of_rate` is proved: take
`ν = (1/2 - α_β) min(1, (r-3)/2) / 2` in the rate (`α_β < 1/2` on `[1/2, 14/25]`), so
`E ‖𝒵_N - 𝒴_N‖²_{C([0,T],H^{-r})} ≤ E sup_t ‖𝒵_N(t) - 𝒴_N(t)‖² ≤ C² N^{-2ν} → 0`
(`edist_sq_le_iSup`), and apply the Slutsky-type `tendsto_integral_of_lintegral_edist_sq`.

`fluct_clt_fidi` is proved from the one-particle summands `ξ_t(z) = linFluctOne` (`OneParticle.lean`:
`𝒴_N(t) = N^{-1/2} ∑_i ξ_t(Z_i)`, centred, bounded) and `iid_pi_clt` (`hilbert_clt_pi` on
`(ℕ → ℝ⁶, f_in^{⊗ℕ})`); the covariance is identified on the dual through `exists_hNegPairing_clm`
and `hNegPairing_linFluctOne`. `shear_fluct_increment_moments` is proved from
`norm_shearLinFluctOne_sub_le` (Lipschitz estimate interpolated with the sup bound) and the moment
bound `lintegral_norm_sum_pow_le` (`IidMoments.lean`; induction on `m` and `N` instead of the
paper's count of index tuples without singletons).

Main declarations: `linFluctPath`, `FluctYPathLimit`, `shear_fluct_increment_moments`,
`linFluctPath_eq_unshearPath`, `linFluctPath_apply`, `measurable_linFluctPath`, `fluct_clt_fidi`,
`shear_fidi_limit`, `shear_path_tight`, `shear_path_limit`, `fluct_Y_path_limit`,
`fluct_limit_of_rate`, `fluct_rate_of_pieces`, `fluct_of_pieces`.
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
  intro ω hω T hT W n fin hfin r θ hr hθ0 hθ m _hm
  obtain ⟨M₀, hM₀, hinc⟩ := norm_shearLinFluctOne_sub_le hω hT hfin hr hθ0 hθ
  refine ⟨iidMomentConst m * M₀ ^ (2 * m), ?_⟩
  intro f hf hf0 b hb N hN s hs t ht
  have hprob0 := isProbabilityMeasure_vlasovMeasure_long hω hfin hf hf0 0
  have hprob : IsProbabilityMeasure (initialMeasure fin) := vlasovMeasure_zero_eq hf0 ▸ hprob0
  set Y : Phase → HNeg r := fun z => shearLinFluctOne r f b t z - shearLinFluctOne r f b s z
    with hYdef
  have hY : Measurable Y := ((continuous_shearLinFluctOne hr hω hT hfin hf hf0 hb ht).sub
    (continuous_shearLinFluctOne hr hω hT hfin hf hf0 hb hs)).measurable
  have hM : 0 ≤ M₀ * |t - s| ^ θ := by positivity
  have hYM : ∀ z, ‖Y z‖ ≤ M₀ * |t - s| ^ θ := fun z => hinc f hf hf0 b hb t ht s hs z
  obtain ⟨B, -, hB⟩ := norm_shearLinFluctOne_le hr hω hT hfin hf hf0 hb
  have hint : ∀ τ ∈ Set.Icc (0 : ℝ) T,
      Integrable (shearLinFluctOne r f b τ) (initialMeasure fin) := fun τ hτ =>
    Integrable.mono' (integrable_const B)
      (continuous_shearLinFluctOne hr hω hT hfin hf hf0 hb hτ).aestronglyMeasurable
      (ae_of_all _ fun z => hB τ hτ z)
  have hYi : Integrable Y (initialMeasure fin) := (hint t ht).sub (hint s hs)
  have hY0 : ∫ z, Y z ∂(initialMeasure fin) = 0 := by
    rw [hYdef, integral_sub (hint t ht) (hint s hs),
      integral_shearLinFluctOne_eq_zero hr hω hT hfin hf hf0 hb ht,
      integral_shearLinFluctOne_eq_zero hr hω hT hfin hf hf0 hb hs, sub_zero]
  have hmean : ∀ x : HNeg r, ∫ z, RCLike.re (inner ℂ x (Y z)) ∂(initialMeasure fin) = 0 := by
    intro x
    rw [integral_re (hYi.const_inner x), integral_inner hYi x, hY0, inner_zero_right]
    simp
  have hdec : ∀ Z₀ : Config N, shearLinFluctElement r f b t Z₀ - shearLinFluctElement r f b s Z₀ =
      ((N : ℝ) ^ (-(1 / 2 : ℝ))) • ∑ i, Y (Z₀ i) := by
    intro Z₀
    rw [shearLinFluctElement_eq_smul_sum hr hω hT hfin hf hf0 hb ht Z₀,
      shearLinFluctElement_eq_smul_sum hr hω hT hfin hf hf0 hb hs Z₀, ← smul_sub,
      ← Finset.sum_sub_distrib]
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hpow : ((N : ℝ) ^ (-(1 / 2 : ℝ))) ^ (2 * m) = ((N : ℝ) ^ m)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, ← Real.rpow_natCast, ← Real.rpow_neg hN0.le]
    congr 1; push_cast; ring
  have hnorm : ∀ Z₀ : Config N,
      ‖shearLinFluctElement r f b t Z₀ - shearLinFluctElement r f b s Z₀‖ ^ (2 * m) =
        ((N : ℝ) ^ m)⁻¹ * ‖∑ i, Y (Z₀ i)‖ ^ (2 * m) := by
    intro Z₀
    rw [hdec, norm_smul, mul_pow, Real.norm_eq_abs, abs_of_nonneg (by positivity), hpow]
  have hmom := lintegral_norm_sum_pow_le (initialMeasure fin) hY hM hYM hmean m N
  calc ∫⁻ Z₀, ENNReal.ofReal
          (‖shearLinFluctElement r f b t Z₀ - shearLinFluctElement r f b s Z₀‖ ^ (2 * m))
          ∂(initialLaw fin N)
      = ∫⁻ Z₀, ENNReal.ofReal (((N : ℝ) ^ m)⁻¹) * ENNReal.ofReal (‖∑ i, Y (Z₀ i)‖ ^ (2 * m))
          ∂(Measure.pi fun _ : Fin N => initialMeasure fin) := by
        refine lintegral_congr fun Z₀ => ?_
        rw [hnorm, ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal (((N : ℝ) ^ m)⁻¹) * ∫⁻ Z₀, ENNReal.ofReal (‖∑ i, Y (Z₀ i)‖ ^ (2 * m))
          ∂(Measure.pi fun _ : Fin N => initialMeasure fin) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (((N : ℝ) ^ m)⁻¹) *
          ENNReal.ofReal (iidMomentConst m * (N : ℝ) ^ m * (M₀ * |t - s| ^ θ) ^ (2 * m)) := by
        gcongr
    _ = ENNReal.ofReal (iidMomentConst m * M₀ ^ (2 * m) * |t - s| ^ (2 * (m : ℝ) * θ)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hNm : ((N : ℝ) ^ m) ≠ 0 := pow_ne_zero _ hN0.ne'
        have hts : (|t - s| ^ θ) ^ (2 * m) = |t - s| ^ (2 * (m : ℝ) * θ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
          congr 1; push_cast; ring
        rw [mul_pow, hts]
        field_simp

open scoped Classical in
/-- Evaluation of a path defined with the junk value `0` off continuity (B.7.7 helper). -/
theorem dite_continuousMap_apply {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] [Zero E]
    {F : X → E} (hF : Continuous F) (x : X) :
    (if h : Continuous F then (⟨F, h⟩ : C(X, E)) else 0) x = F x := by
  rw [dite_eq_left hF]
  rfl

/-- Undoing the shear evaluates pointwise, `(U x)(t) = hNegVShear r t (x t)`, `r ≥ 0` (B.7.7). -/
theorem unshearPath_apply {r T : ℝ} (hr0 : 0 ≤ r) (x : C(Set.Icc (0 : ℝ) T, HNeg r))
    (t : Set.Icc (0 : ℝ) T) : unshearPath r T x t = hNegVShear r (t : ℝ) (x t) := by
  have hcU' := (continuous_hNegVShear_uncurry hr0).comp (continuous_subtypeVal.prodMk x.continuous)
  have hcU : Continuous (fun t : Set.Icc (0 : ℝ) T => hNegVShear r (t : ℝ) (x t)) := hcU'
  unfold unshearPath
  exact dite_continuousMap_apply hcU t

/-- The path `linFluctPath` evaluates to `𝒴_N(t)` (no junk value, `r > 3`; B.7.7), by
`continuous_linFluctElement_time`. -/
theorem linFluctPath_apply {r : ℝ} (hr : 3 < r) {ω : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ} (hT : 0 < T) {W : Phase → ℝ} {n : ℝ}
    {fin : Phase → ℝ} (hfin : IsLongDatum W n fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin) {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ}
    (hb : IsAdjointFamily ω f T b) {N : ℕ} (Z₀ : Config N) (t : Set.Icc (0 : ℝ) T) :
    linFluctPath r T f b Z₀ t = linFluctElement r f b t Z₀ := by
  unfold linFluctPath
  exact dite_continuousMap_apply (continuous_linFluctElement_time hr hω hT hfin hf hf0 hb Z₀) t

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
  have hr0 : (0 : ℝ) ≤ r := by linarith
  have hcY := continuous_linFluctElement_time hr hω hT hfin hf hf0 hb Z₀
  have hS : (fun t : Set.Icc (0 : ℝ) T => shearLinFluctElement r f b (t : ℝ) Z₀) =
      fun t : Set.Icc (0 : ℝ) T => hNegVShear r (-(t : ℝ)) (linFluctElement r f b (t : ℝ) Z₀) :=
    funext fun t => (linFluctElement_eq_hNegVShear hr hω hT hfin hf hf0 hb t.2 Z₀).2
  have hcS : Continuous (fun t : Set.Icc (0 : ℝ) T => shearLinFluctElement r f b (t : ℝ) Z₀) := by
    rw [hS]
    have h := (continuous_hNegVShear_uncurry hr0).comp (continuous_subtypeVal.neg.prodMk hcY)
    exact h
  have h1 : ∀ t : Set.Icc (0 : ℝ) T,
      shearLinFluctPath r T f b Z₀ t = shearLinFluctElement r f b t Z₀ := by
    intro t
    unfold shearLinFluctPath
    exact dite_continuousMap_apply hcS t
  refine ⟨h1, ContinuousMap.ext fun t => ?_⟩
  rw [unshearPath_apply hr0, h1, linFluctPath_apply hr hω hT hfin hf hf0 hb Z₀ t]
  exact (linFluctElement_eq_hNegVShear hr hω hT hfin hf hf0 hb t.2 Z₀).1

/-- The path map `Z₀ ↦ 𝒴_N(·)` is Borel measurable into `C([0,T], H^{-r})` (B.7.7): it is the image
of the sheared path (`measurable_shearLinFluctPath`) under the continuous linear map undoing the
shear (`exists_unshear_clm`, `linFluctPath_eq_unshearPath`). -/
theorem measurable_linFluctPath {r : ℝ} (hr : 3 < r) {ω : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ} (hT : 0 < T) {W : Phase → ℝ} {n : ℝ}
    {fin : Phase → ℝ} (hfin : IsLongDatum W n fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin) {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ}
    (hb : IsAdjointFamily ω f T b) (N : ℕ) :
    Measurable (fun Z₀ : Config N => linFluctPath r T f b Z₀) := by
  obtain ⟨U, hU⟩ := exists_unshear_clm (by linarith : (0 : ℝ) ≤ r) T
  have e : (fun Z₀ : Config N => linFluctPath r T f b Z₀) =
      fun Z₀ => U (shearLinFluctPath r T f b Z₀) := by
    funext Z₀; rw [hU]; exact (linFluctPath_eq_unshearPath hr hω hT hfin hf hf0 hb Z₀).2
  rw [e]
  exact U.continuous.measurable.comp (measurable_shearLinFluctPath hr hω hT hfin hf hf0 hb N)

/-- `fluctPath` evaluates to `𝒵_N(t)` when `t ↦ 𝒵_N(t)` is continuous (B.7.7). -/
theorem fluctPath_apply_of_continuous {r T : ℝ} {f : ℝ → Phase → ℝ} {N : ℕ}
    {Φ : ℝ → Config N → Config N} {Z₀ : Config N}
    (h : Continuous (fun t : Set.Icc (0 : ℝ) T => fluctElement r f (t : ℝ) (Φ t Z₀)))
    (t : Set.Icc (0 : ℝ) T) : fluctPath r T f Φ Z₀ t = fluctElement r f t (Φ t Z₀) := by
  unfold fluctPath
  exact dite_continuousMap_apply h t

/-- The squared uniform distance of two paths is at most the supremum over `[0,T]` of the squared
distances of their values (B.7.7: `‖𝒵_N - 𝒴_N‖²_{C([0,T], H^{-r})} ≤ sup_t ‖𝒵_N(t) - 𝒴_N(t)‖²`). -/
theorem edist_sq_le_iSup {E : Type*} [NormedAddCommGroup E] {T : ℝ}
    (x y : C(Set.Icc (0 : ℝ) T, E)) (a c : ℝ → E) (hx : ∀ t : Set.Icc (0 : ℝ) T, x t = a t)
    (hy : ∀ t : Set.Icc (0 : ℝ) T, y t = c t) :
    edist x y ^ 2 ≤ ⨆ t ∈ Set.Icc (0 : ℝ) T, ENNReal.ofReal (‖a t - c t‖ ^ 2) := by
  set S := ⨆ t ∈ Set.Icc (0 : ℝ) T, ENNReal.ofReal (‖a t - c t‖ ^ 2) with hSdef
  rcases eq_or_ne S ⊤ with hS | hS
  · rw [hS]; exact le_top
  have hpt : ∀ t : Set.Icc (0 : ℝ) T, ‖(x - y) t‖ ≤ Real.sqrt S.toReal := by
    intro t
    have h1 : ENNReal.ofReal (‖a t - c t‖ ^ 2) ≤ S :=
      le_iSup₂ (f := fun (s : ℝ) (_ : s ∈ Set.Icc (0 : ℝ) T) => ENNReal.ofReal (‖a s - c s‖ ^ 2))
        (t : ℝ) t.2
    have h2 : ‖a t - c t‖ ^ 2 ≤ S.toReal := (ENNReal.ofReal_le_iff_le_toReal hS).1 h1
    rw [FunLike.coe_sub, Pi.sub_apply, hx, hy]
    have := Real.abs_le_sqrt h2
    rwa [abs_of_nonneg (norm_nonneg _)] at this
  have hn : ‖x - y‖ ≤ Real.sqrt S.toReal :=
    (ContinuousMap.norm_le _ (Real.sqrt_nonneg _)).2 hpt
  rw [edist_dist, dist_eq_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  calc ENNReal.ofReal (‖x - y‖ ^ 2) ≤ ENNReal.ofReal S.toReal := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc ‖x - y‖ ^ 2 ≤ (Real.sqrt S.toReal) ^ 2 := by gcongr
          _ = S.toReal := Real.sq_sqrt ENNReal.toReal_nonneg
    _ = S := ENNReal.ofReal_toReal hS

/-- `restrictTimes I` is continuous on `C([0,T], H)` (B.I7.4 helper). -/
theorem continuous_restrictTimes {H : Type*} [NormedAddCommGroup H] {T : ℝ}
    (I : Finset (Set.Icc (0 : ℝ) T)) : Continuous (restrictTimes (H := H) I) :=
  continuous_pi fun t => continuous_eval_const (t : Set.Icc (0 : ℝ) T)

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
  intro ω hω T hT W n fin hfin r hr f hf hf0 b hb I
  have hμ := vlasovMeasure_zero_eq hf0
  have hprob0 := isProbabilityMeasure_vlasovMeasure_long hω hfin hf hf0 0
  have hprob : IsProbabilityMeasure (initialMeasure fin) := hμ ▸ hprob0
  set X : Phase → (I → HNeg r) := fun z t => linFluctOne r f b ((t : Set.Icc (0 : ℝ) T) : ℝ) z
    with hXdef
  have hXc : Continuous X := continuous_pi fun t =>
    continuous_linFluctOne hr hω hT hfin hf hf0 hb (t : Set.Icc (0 : ℝ) T).2
  obtain ⟨B, hB0, hB⟩ := norm_linFluctOne_le hr hω hT hfin hf hf0 hb
  have hXb : ∀ z, ‖X z‖ ≤ B := fun z =>
    (pi_norm_le_iff_of_nonneg hB0).2 fun t => hB _ (t : Set.Icc (0 : ℝ) T).2 z
  have hL2 : MemLp X 2 (initialMeasure fin) :=
    MemLp.of_bound hXc.aestronglyMeasurable B (ae_of_all _ hXb)
  have hXti : ∀ t : I, Integrable (fun z => X z t) (initialMeasure fin) := fun t =>
    Integrable.mono' (integrable_const B)
      (continuous_linFluctOne hr hω hT hfin hf hf0 hb (t : Set.Icc (0 : ℝ) T).2).aestronglyMeasurable
      (ae_of_all _ fun z => hB _ (t : Set.Icc (0 : ℝ) T).2 z)
  have hmean : ∫ z, X z ∂(initialMeasure fin) = 0 := by
    funext t
    rw [eval_integral hXti t]
    exact integral_linFluctOne_eq_zero hr hω hT hfin hf hf0 hb (t : Set.Icc (0 : ℝ) T).2
  obtain ⟨γ, hG, h0, hcov, hconv⟩ := iid_pi_clt (𝕜 := ℂ) (initialMeasure fin) hXc.measurable hL2 hmean
  refine ⟨γ, inferInstance, hG, h0, ?_, ?_⟩
  · intro t t' φ φ' hφ hφc hφ' hφ'c
    obtain ⟨L, hL⟩ := exists_hNegPairing_clm hr hφ hφc
    obtain ⟨L', hL'⟩ := exists_hNegPairing_clm hr hφ' hφ'c
    set Λ : StrongDual ℝ (I → HNeg r) := L.comp (ContinuousLinearMap.proj t) with hΛdef
    set Λ' : StrongDual ℝ (I → HNeg r) := L'.comp (ContinuousLinearMap.proj t') with hΛ'def
    have hΛ : ∀ x : I → HNeg r, Λ x = hNegPairing r (x t) φ := fun x => hL (x t)
    have hΛ' : ∀ x : I → HNeg r, Λ' x = hNegPairing r (x t') φ' := fun x => hL' (x t')
    have := hG
    have hγL2 : MemLp id 2 (γ : Measure (I → HNeg r)) := IsGaussian.memLp_two_id
    have hγi : Integrable id (γ : Measure (I → HNeg r)) := hγL2.integrable one_le_two
    have hγm : ∀ L₀ : StrongDual ℝ (I → HNeg r), ∫ x, L₀ x ∂(γ : Measure (I → HNeg r)) = 0 :=
      fun L₀ => by
        rw [show (fun x => L₀ x) = fun x => L₀ (id x) from rfl, L₀.integral_comp_comm hγi]
        simp only [id]; rw [h0, map_zero]
    have e1 : ∫ x, hNegPairing r (x t) φ * hNegPairing r (x t') φ' ∂(γ : Measure (I → HNeg r)) =
        covarianceBilinDual (γ : Measure (I → HNeg r)) Λ Λ' := by
      rw [covarianceBilinDual_apply hγL2, hγm Λ, hγm Λ']
      simp only [sub_zero, hΛ, hΛ']
    have hmapL2 : MemLp id 2 ((initialMeasure fin).map X) :=
      (memLp_map_measure_iff aestronglyMeasurable_id hXc.measurable.aemeasurable).2 hL2
    have hX1 : ∀ z, Λ (X z) = b ((t : Set.Icc (0 : ℝ) T) : ℝ) φ 0 z -
        ∫ w, b ((t : Set.Icc (0 : ℝ) T) : ℝ) φ 0 w ∂(initialMeasure fin) := fun z => by
      rw [hΛ, ← hμ]
      exact hNegPairing_linFluctOne hr hω hT hfin hf hf0 hb (t : Set.Icc (0 : ℝ) T).2 hφ hφc z
    have hX2 : ∀ z, Λ' (X z) = b ((t' : Set.Icc (0 : ℝ) T) : ℝ) φ' 0 z -
        ∫ w, b ((t' : Set.Icc (0 : ℝ) T) : ℝ) φ' 0 w ∂(initialMeasure fin) := fun z => by
      rw [hΛ', ← hμ]
      exact hNegPairing_linFluctOne hr hω hT hfin hf hf0 hb (t' : Set.Icc (0 : ℝ) T).2 hφ' hφ'c z
    have hbi : ∀ (τ : I) (ψ : Phase → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ →
        HasCompactSupport ψ → Integrable (b ((τ : Set.Icc (0 : ℝ) T) : ℝ) ψ 0) (initialMeasure fin) := by
      intro τ ψ hψ hψc
      obtain ⟨C, -, hbd⟩ := hb.abs_le hω hT hfin hf hf0
      have hψ2 : ∃ Λ : ℝ, IsC2Bounded Λ ψ := isC2Bounded_of_contDiff_hasCompactSupport hψ hψc
      obtain ⟨M, hM⟩ := hψc.exists_bound_of_continuous hψ.continuous
      exact Integrable.mono' (integrable_const (C * M))
        (hb.continuous_zero (τ : Set.Icc (0 : ℝ) T).2 hψ2).aestronglyMeasurable
        (ae_of_all _ fun z => by
          rw [Real.norm_eq_abs]
          exact hbd _ (τ : Set.Icc (0 : ℝ) T).2 ψ hψ2 M (fun w => by
            have := hM w; rwa [Real.norm_eq_abs] at this) z)
    have hm1 : ∫ z, Λ (X z) ∂(initialMeasure fin) = 0 := by
      simp_rw [hX1]; exact integral_sub_integral_eq_zero (hbi t φ hφ hφc)
    have hm2 : ∫ z, Λ' (X z) ∂(initialMeasure fin) = 0 := by
      simp_rw [hX2]; exact integral_sub_integral_eq_zero (hbi t' φ' hφ' hφ'c)
    have hcm : ∀ L₀ : StrongDual ℝ (I → HNeg r), ∫ x, L₀ x ∂((initialMeasure fin).map X) =
        ∫ z, L₀ (X z) ∂(initialMeasure fin) := fun L₀ =>
      integral_map hXc.measurable.aemeasurable L₀.continuous.aestronglyMeasurable
    have hF : AEStronglyMeasurable (fun x : I → HNeg r => (Λ x - 0) * (Λ' x - 0))
        ((initialMeasure fin).map X) :=
      ((Λ.continuous.sub continuous_const).mul (Λ'.continuous.sub continuous_const)).aestronglyMeasurable
    rw [e1, hcov, covarianceBilinDual_apply hmapL2, hcm Λ, hcm Λ', hm1, hm2,
      integral_map hXc.measurable.aemeasurable hF]
    simp only [sub_zero, hX1, hX2]
    rfl
  · intro g
    refine (hconv g).congr fun N => ?_
    refine integral_congr_ae (ae_of_all _ fun Z₀ => ?_)
    show g ((Real.sqrt N)⁻¹ • ∑ i, X (Z₀ i)) =
      g (fun t : I => linFluctElement r f b ((t : Set.Icc (0 : ℝ) T) : ℝ) Z₀)
    congr 1
    funext t
    rw [linFluctElement_eq_smul_sum hr hω hT hfin hf hf0 hb (t : Set.Icc (0 : ℝ) T).2 Z₀,
      Pi.smul_apply, Finset.sum_apply, Real.sqrt_eq_rpow, ← Real.rpow_neg (Nat.cast_nonneg N)]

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

/-- **Finite-dimensional laws of the sheared field** (rev3 L2307-2308, R3.7.7; B.7.7): for a finite
set `I` of times, `(𝒴^♯_N(t))_{t ∈ I}` converges in law to a Gaussian probability measure on
`I → H^{-r}`: the image of the limit `ν_I` of `fluct_clt_fidi` under the continuous linear map
`(u_t)_t ↦ (hNegVShear r (-t) u_t)_t` (`linFluctElement_eq_hNegVShear`, continuous mapping,
`isGaussian_map`). -/
theorem shear_fidi_limit {r : ℝ} (hr : 3 < r) {ω : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ} (hT : 0 < T) {W : Phase → ℝ} {n : ℝ}
    {fin : Phase → ℝ} (hfin : IsLongDatum W n fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin) {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ}
    (hb : IsAdjointFamily ω f T b) (I : Finset (Set.Icc (0 : ℝ) T)) :
    ∃ ν : Measure (I → HNeg r), IsProbabilityMeasure ν ∧ IsGaussian ν ∧
      ∀ g : BoundedContinuousFunction (I → HNeg r) ℝ,
        Tendsto (fun N : ℕ => ∫ Z₀, g (fun t : I =>
            shearLinFluctElement r f b ((t : Set.Icc (0 : ℝ) T) : ℝ) Z₀) ∂(initialLaw fin N))
          atTop (𝓝 (∫ x, g x ∂ν)) := by
  have hr0 : (0 : ℝ) ≤ r := by linarith
  obtain ⟨ν, hνP, hνG, -, -, hνlim⟩ := fluct_clt_fidi ω hω T hT W n fin hfin r hr f hf hf0 b hb I
  choose V hV hVn using fun h : ℝ => hNegVShear_clm hr0 h
  let A : (I → HNeg r) →L[ℝ] (I → HNeg r) := ContinuousLinearMap.pi fun t =>
    ((V (-((t : Set.Icc (0 : ℝ) T) : ℝ))).restrictScalars ℝ).comp (ContinuousLinearMap.proj t)
  have hA : ∀ (y : I → HNeg r) (t : I),
      A y t = hNegVShear r (-((t : Set.Icc (0 : ℝ) T) : ℝ)) (y t) := fun y t => hV _ _
  have := hνP
  have := hνG
  refine ⟨ν.map A, (Measure.isProbabilityMeasure_map_iff A.continuous.measurable.aemeasurable).2 hνP,
    isGaussian_map A, fun g => ?_⟩
  have h := hνlim (g.compContinuous ⟨A, A.continuous⟩)
  rw [integral_map A.continuous.measurable.aemeasurable g.continuous.aestronglyMeasurable]
  have e : ∀ (N : ℕ) (Z₀ : Config N),
      (fun t : I => shearLinFluctElement r f b ((t : Set.Icc (0 : ℝ) T) : ℝ) Z₀) =
        A (fun t : I => linFluctElement r f b ((t : Set.Icc (0 : ℝ) T) : ℝ) Z₀) := by
    intro N Z₀
    funext t
    rw [hA]
    exact (linFluctElement_eq_hNegVShear hr hω hT hfin hf hf0 hb (t : Set.Icc (0 : ℝ) T).2 Z₀).2
  simp_rw [e]
  exact h

/-- **Tightness of the sheared paths** (rev3 L2309-2315, R3.7.7; B.7.7, B.I7.3): the laws of
`t ↦ 𝒴^♯_N(t)` in `C([0,T], H^{-r})`, `N ≥ 1`, form a tight family. Kolmogorov's criterion
(`kolmogorov_tightness`) with `θ = min(1, r-3)/2`, `m > 1/θ` (so `2mθ > 1`) and the moment bound
`shear_fluct_increment_moments`; the one-time marginals are tight by Le Cam
(`isTightMeasureSet_of_tendstoInDistribution`) since they converge (`shear_fidi_limit` at `I = {t}`). -/
theorem shear_path_tight {r : ℝ} (hr : 3 < r) {ω : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ} (hT : 0 < T) {W : Phase → ℝ} {n : ℝ}
    {fin : Phase → ℝ} (hfin : IsLongDatum W n fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin) {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ}
    (hb : IsAdjointFamily ω f T b) :
    IsTightMeasureSet (Set.range fun N : ℕ => (initialLaw fin (N + 1)).map
      (fun Z₀ : Config (N + 1) => shearLinFluctPath r T f b Z₀)) := by
  have : ∀ N, IsProbabilityMeasure (initialLaw fin N) := initialLaw_isProb_of_isLongDatum hfin
  have hmeas : ∀ N : ℕ, Measurable (fun Z₀ : Config (N + 1) => shearLinFluctPath r T f b Z₀) :=
    fun N => measurable_shearLinFluctPath hr hω hT hfin hf hf0 hb (N + 1)
  have happ : ∀ (N : ℕ) (Z₀ : Config N) (t : Set.Icc (0 : ℝ) T),
      shearLinFluctPath r T f b Z₀ t = shearLinFluctElement r f b t Z₀ :=
    fun N Z₀ t => (linFluctPath_eq_unshearPath hr hω hT hfin hf hf0 hb Z₀).1 t
  -- tightness of the one-time marginals
  have hmarg : ∀ t : Set.Icc (0 : ℝ) T, IsTightMeasureSet (Set.range fun N : ℕ =>
      (initialLaw fin (N + 1)).map (fun Z₀ : Config (N + 1) => shearLinFluctPath r T f b Z₀ t)) := by
    intro t
    obtain ⟨ν, hνP, -, hνlim⟩ := shear_fidi_limit hr hω hT hfin hf hf0 hb {t}
    let i : ({t} : Finset (Set.Icc (0 : ℝ) T)) := ⟨t, Finset.mem_singleton_self t⟩
    have := hνP
    let p : (({t} : Finset (Set.Icc (0 : ℝ) T)) → HNeg r) → HNeg r := fun y => y i
    have hp : Continuous p := continuous_apply i
    let ν1 : Measure (HNeg r) := ν.map p
    have : IsProbabilityMeasure ν1 :=
      (Measure.isProbabilityMeasure_map_iff hp.measurable.aemeasurable).2 hνP
    have hX : ∀ N : ℕ, AEMeasurable (fun Z₀ : Config (N + 1) => shearLinFluctPath r T f b Z₀ t)
        (initialLaw fin (N + 1)) :=
      fun N => ((continuous_eval_const t).measurable.comp (hmeas N)).aemeasurable
    refine isTightMeasureSet_of_tendstoInDistribution
      ((tendstoInDistribution_iff_tendsto_integral hX ν1).2 fun g => ?_)
    have h := (tendsto_add_atTop_iff_nat 1).2 (hνlim (g.compContinuous ⟨p, hp⟩))
    have e1 : ∫ x, g x ∂ν1 = ∫ y, g (p y) ∂ν :=
      integral_map hp.measurable.aemeasurable g.continuous.aestronglyMeasurable
    rw [e1]
    simp_rw [happ]
    exact h
  -- Kolmogorov's criterion
  set θ : ℝ := min 1 (r - 3) / 2 with hθdef
  have hm0 : 0 < min 1 (r - 3) := lt_min one_pos (by linarith)
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < min 1 (r - 3) := by rw [hθdef]; linarith
  set m : ℕ := ⌈1 / θ⌉₊ + 1 with hmdef
  have hm1 : 1 ≤ m := by omega
  have hmθ : 1 ≤ (m : ℝ) * θ := by
    have h1 : 1 / θ ≤ (⌈1 / θ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (m : ℝ) = (⌈1 / θ⌉₊ : ℝ) + 1 := by rw [hmdef]; push_cast; ring
    rw [div_le_iff₀ hθ0] at h1
    nlinarith
  obtain ⟨C, hC⟩ := shear_fluct_increment_moments ω hω T hT W n fin hfin r θ hr hθ0 hθ1 m hm1
  refine kolmogorov_tightness hT hmeas hmarg ((2 * m : ℕ) : ℝ) (2 * (m : ℝ) * θ - 1) (max C 1)
    (by positivity) (by nlinarith) (by positivity) ?_
  intro N s t
  have h := hC f hf hf0 b hb (N + 1) (by omega) s s.2 t t.2
  have e1 : ∀ Z₀ : Config (N + 1), ENNReal.ofReal
      (‖shearLinFluctPath r T f b Z₀ t - shearLinFluctPath r T f b Z₀ s‖ ^ ((2 * m : ℕ) : ℝ)) =
      ENNReal.ofReal (‖shearLinFluctElement r f b t Z₀ - shearLinFluctElement r f b s Z₀‖ ^
        (2 * m)) := by
    intro Z₀
    rw [happ, happ, Real.rpow_natCast]
  simp_rw [e1]
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have e2 : (1 + (2 * (m : ℝ) * θ - 1)) = 2 * (m : ℝ) * θ := by ring
  rw [e2]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (abs_nonneg _) _)

/-- **Convergence in law of the sheared paths** (rev3 L2309-2315, R3.7.7; B.7.7, B.I7.4): the laws of
`t ↦ 𝒴^♯_N(t)` converge weakly in `C([0,T], H^{-r})` to a Gaussian probability measure:
tightness (`shear_path_tight`) and convergence of the finite-dimensional laws (`shear_fidi_limit`)
give a limit (`convergence_in_law_C`), which is a Gaussian process law, hence Gaussian
(`isGaussian_of_isGaussianProcessLaw`). -/
theorem shear_path_limit {r : ℝ} (hr : 3 < r) {ω : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ} (hT : 0 < T) {W : Phase → ℝ} {n : ℝ}
    {fin : Phase → ℝ} (hfin : IsLongDatum W n fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin) {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ}
    (hb : IsAdjointFamily ω f T b) :
    ∃ μs : Measure C(Set.Icc (0 : ℝ) T, HNeg r), IsProbabilityMeasure μs ∧ IsGaussian μs ∧
      ∀ g : BoundedContinuousFunction C(Set.Icc (0 : ℝ) T, HNeg r) ℝ,
        Tendsto (fun N : ℕ => ∫ Z₀, g (shearLinFluctPath r T f b Z₀) ∂(initialLaw fin N))
          atTop (𝓝 (∫ x, g x ∂μs)) := by
  have : ∀ N, IsProbabilityMeasure (initialLaw fin N) := initialLaw_isProb_of_isLongDatum hfin
  have hmeas : ∀ N : ℕ, Measurable (fun Z₀ : Config (N + 1) => shearLinFluctPath r T f b Z₀) :=
    fun N => measurable_shearLinFluctPath hr hω hT hfin hf hf0 hb (N + 1)
  choose ν hνP hνG hνlim using shear_fidi_limit hr hω hT hfin hf hf0 hb
  let ν' : ∀ I : Finset (Set.Icc (0 : ℝ) T), ProbabilityMeasure (I → HNeg r) :=
    fun I => ⟨ν I, hνP I⟩
  have hfidi : ∀ I : Finset (Set.Icc (0 : ℝ) T),
      TendstoInDistribution (fun (N : ℕ) (Z₀ : Config (N + 1)) =>
        restrictTimes I (shearLinFluctPath r T f b Z₀)) atTop id
        (fun N => initialLaw fin (N + 1)) (ν' I : Measure (I → HNeg r)) := by
    intro I
    have hXm : ∀ N : ℕ, AEMeasurable (fun Z₀ : Config (N + 1) =>
        restrictTimes I (shearLinFluctPath r T f b Z₀)) (initialLaw fin (N + 1)) :=
      fun N => ((continuous_restrictTimes I).measurable.comp (hmeas N)).aemeasurable
    refine (tendstoInDistribution_iff_tendsto_integral hXm _).2 fun g => ?_
    have h := (tendsto_add_atTop_iff_nat 1).2 (hνlim I g)
    have e : ∀ (N : ℕ) (Z₀ : Config N), restrictTimes I (shearLinFluctPath r T f b Z₀) =
        fun t : I => shearLinFluctElement r f b ((t : Set.Icc (0 : ℝ) T) : ℝ) Z₀ := by
      intro N Z₀
      funext t
      exact (linFluctPath_eq_unshearPath hr hω hT hfin hf hf0 hb Z₀).1 t
    simp_rw [e]
    exact h
  obtain ⟨μs, hlim, -, hGP⟩ :=
    convergence_in_law_C hT hmeas (shear_path_tight hr hω hT hfin hf hf0 hb) ν' hfidi
  refine ⟨μs, inferInstance, isGaussian_of_isGaussianProcessLaw _ (hGP fun I => hνG I),
    fun g => ?_⟩
  exact (tendsto_add_atTop_iff_nat 1).1
    ((tendstoInDistribution_iff_tendsto_integral (fun N => (hmeas N).aemeasurable) _).1 hlim g)

/-- **Tightness and convergence of `𝒴_N`** (rev3 L2307-2315, R3.7.7; B.7.7): tightness of the sheared
paths from `shear_fluct_increment_moments`, Kolmogorov's criterion (B.I7.3) and the
finite-dimensional CLT (B.I7.2), then undoing the shear (G46, G47; route in the module docstring). -/
theorem fluct_Y_path_limit : FluctYPathLimit := by
  intro ω hω T hT r hr W n fin hfin f hf hf0 b hb
  have : ∀ N, IsProbabilityMeasure (initialLaw fin N) := initialLaw_isProb_of_isLongDatum hfin
  have hr0 : (0 : ℝ) ≤ r := by linarith
  -- the finite-dimensional laws of `𝒴_N`
  choose ν hνP hνG hν0 hνcov hνlim using
    fluct_clt_fidi ω hω T hT W n fin hfin r hr f hf hf0 b hb
  -- the sheared paths converge in law to a Gaussian measure
  obtain ⟨μs, hμsP, hμsG, hμslim⟩ := shear_path_limit hr hω hT hfin hf hf0 hb
  -- undoing the shear
  obtain ⟨U, hU⟩ := exists_unshear_clm hr0 T
  set μ𝒵 : Measure C(Set.Icc (0 : ℝ) T, HNeg r) := μs.map U with hμ𝒵
  have hμP : IsProbabilityMeasure μ𝒵 :=
    (Measure.isProbabilityMeasure_map_iff U.continuous.measurable.aemeasurable).2 hμsP
  have hμG : IsGaussian μ𝒵 := isGaussian_map U
  -- convergence of the paths of `𝒴_N`
  have hpath : ∀ g : BoundedContinuousFunction C(Set.Icc (0 : ℝ) T, HNeg r) ℝ,
      Tendsto (fun N : ℕ => ∫ Z₀, g (linFluctPath r T f b Z₀) ∂(initialLaw fin N)) atTop
        (𝓝 (∫ x, g x ∂μ𝒵)) := by
    intro g
    have h := hμslim (g.compContinuous ⟨U, U.continuous⟩)
    rw [hμ𝒵, integral_map U.continuous.measurable.aemeasurable g.continuous.aestronglyMeasurable]
    have e : ∀ (N : ℕ) (Z₀ : Config N), linFluctPath r T f b Z₀ = U (shearLinFluctPath r T f b Z₀) :=
      fun N Z₀ => by rw [hU]; exact (linFluctPath_eq_unshearPath hr hω hT hfin hf hf0 hb Z₀).2
    simp_rw [e]
    exact h
  -- the finite-dimensional laws of the limit are the `ν_I` (uniqueness of limits in law)
  have hfidi : ∀ I : Finset (Set.Icc (0 : ℝ) T), μ𝒵.map (restrictTimes I) = ν I := by
    intro I
    have := hνP I
    have : IsProbabilityMeasure (μ𝒵.map (restrictTimes I)) :=
      (Measure.isProbabilityMeasure_map_iff (continuous_restrictTimes I).measurable.aemeasurable).2
        hμP
    have hXm : ∀ N, AEMeasurable (fun Z₀ : Config N =>
        fun t : I => linFluctElement r f b ((t : Set.Icc (0 : ℝ) T) : ℝ) Z₀) (initialLaw fin N) :=
      fun N => ((measurable_pi_iff (g := fun (Z₀ : Config N) (t : I) =>
        linFluctElement r f b ((t : Set.Icc (0 : ℝ) T) : ℝ) Z₀)).2 fun t =>
        measurable_linFluctElement hr hω hT hfin hf hf0 hb (t : Set.Icc (0 : ℝ) T).2 N).aemeasurable
    have h1 := (tendstoInDistribution_iff_tendsto_integral hXm (ν I)).2 (hνlim I)
    have h2 := (tendstoInDistribution_iff_tendsto_integral hXm (μ𝒵.map (restrictTimes I))).2
      (by
        intro g
        have h := hpath (g.compContinuous ⟨restrictTimes I, continuous_restrictTimes I⟩)
        rw [integral_map (continuous_restrictTimes I).measurable.aemeasurable
          g.continuous.aestronglyMeasurable]
        have e : ∀ (N : ℕ) (Z₀ : Config N),
            (g.compContinuous ⟨restrictTimes I, continuous_restrictTimes I⟩)
              (linFluctPath r T f b Z₀) =
            g (fun t : I => linFluctElement r f b ((t : Set.Icc (0 : ℝ) T) : ℝ) Z₀) := by
          intro N Z₀
          rw [BoundedContinuousFunction.compContinuous_apply]
          congr 1
          funext t
          exact linFluctPath_apply hr hω hT hfin hf hf0 hb Z₀ t
        simp_rw [e] at h
        exact h)
    have := tendstoInDistribution_unique _ h2 h1
    simpa only [Measure.map_id] using this
  refine ⟨μ𝒵, hμP, hμG, ?_, ?_, hpath⟩
  · -- centred
    refine integral_eq_zero_of_forall_eval μ𝒵 fun t => ?_
    let I : Finset (Set.Icc (0 : ℝ) T) := {t}
    let i : I := ⟨t, Finset.mem_singleton_self t⟩
    have := hνP I
    have := hνG I
    have h1 : ∫ x, x t ∂μ𝒵 = ∫ y, y i ∂(μ𝒵.map (restrictTimes I)) := by
      rw [integral_map (continuous_restrictTimes I).measurable.aemeasurable
        (continuous_apply i).aestronglyMeasurable]
      rfl
    rw [h1, hfidi I, ← eval_integral (f := fun y : I → HNeg r => y)
      (fun j => (IsGaussian.integrable_id (μ := ν I)).eval j) i, hν0 I]
    rfl
  · -- covariance
    intro t ht t' ht' φ φ' hφ hφc hφ' hφ'c
    let I : Finset (Set.Icc (0 : ℝ) T) := {⟨t, ht⟩, ⟨t', ht'⟩}
    let i : I := ⟨⟨t, ht⟩, by simp [I]⟩
    let i' : I := ⟨⟨t', ht'⟩, by simp [I]⟩
    have hG : Continuous (fun y : I → HNeg r =>
        hNegPairing r (y i) φ * hNegPairing r (y i') φ') :=
      ((continuous_hNegPairing hr hφ hφc).comp (continuous_apply i)).mul
        ((continuous_hNegPairing hr hφ' hφ'c).comp (continuous_apply i'))
    have h1 : ∫ x, hNegPairing r (x ⟨t, ht⟩) φ * hNegPairing r (x ⟨t', ht'⟩) φ' ∂μ𝒵 =
        ∫ y, hNegPairing r (y i) φ * hNegPairing r (y i') φ' ∂(μ𝒵.map (restrictTimes I)) := by
      rw [integral_map (continuous_restrictTimes I).measurable.aemeasurable
        hG.aestronglyMeasurable]
      rfl
    rw [h1, hfidi I]
    exact hνcov I i i' φ φ' hφ hφc hφ' hφ'c

/-- **Convergence in law of `𝒵_N`** (rev3 Theorem 4, second assertion, L319-326, via L2314-2315;
B.7.7): the rate (`FluctRateStatement`) and the convergence of `𝒴_N` give that of `𝒵_N`. -/
theorem fluct_limit_of_rate (hrate : FluctRateStatement) (hY : FluctYPathLimit) :
    FluctLimitStatement := by
  intro ω hω T hT β hβ c hc C₀ r hr W n fin hfin f hf hf0 hdisp b hb
  obtain ⟨μ𝒵, hμP, hμG, hμ0, hμcov, hμlim⟩ := hY ω hω T hT r hr W n fin hfin f hf hf0 b hb
  refine ⟨μ𝒵, hμP, hμG, hμ0, hμcov, ?_⟩
  intro Kε hK Φ hΦ g
  have : ∀ N, IsProbabilityMeasure (initialLaw fin N) := initialLaw_isProb_of_isLongDatum hfin
  -- the rate exponent `-ν < 0`
  have hα : alphaBeta β < 1 / 2 := by
    have := hβ.2
    unfold alphaBeta
    exact max_lt (by linarith) (by linarith)
  have hm : 0 < min 1 ((r - 3) / 2) := lt_min one_pos (by linarith)
  set ν : ℝ := (1 / 2 - alphaBeta β) * min 1 ((r - 3) / 2) / 2 with hνdef
  have hν : 0 < ν := by
    have := mul_pos (sub_pos.2 hα) hm
    rw [hνdef]; positivity
  obtain ⟨C, hC⟩ := hrate ω hω T hT β hβ c hc C₀ r ν hr hν W n fin hfin
  have hexp : -((1 / 2 - alphaBeta β) * min 1 ((r - 3) / 2)) + ν = -ν := by rw [hνdef]; ring
  have hεpos : ∀ N : ℕ, 2 ≤ N → 0 < cutoffScale β N := fun N hN => by
    unfold cutoffScale
    exact Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < N)) _
  have hreg := fun (N : ℕ) (hN : 2 ≤ N) => fluct_regularity ω hω T hT r hr W n fin hfin f hf hf0
    b hb N (cutoffScale β N) C₀ (hεpos N hN) (Kε N) (hK N hN) (Φ N) (hΦ N hN)
  refine (tendsto_add_atTop_iff_nat 2).1 ?_
  refine tendsto_integral_of_lintegral_edist_sq (Ω := fun k => Config (k + 2))
    (P := fun k => initialLaw fin (k + 2))
    (X := fun k Z₀ => fluctPath r T f (Φ (k + 2)) Z₀) (Y := fun k Z₀ => linFluctPath r T f b Z₀)
    (fun k => (hreg (k + 2) (by omega)).2.2.1)
    (fun k => measurable_linFluctPath hr hω hT hfin hf hf0 hb (k + 2))
    (fun g => (tendsto_add_atTop_iff_nat 2).2 (hμlim g)) ?_ g
  -- the mean-square distance of the paths tends to zero
  have hbound : ∀ k : ℕ, ∫⁻ Z₀, edist (fluctPath r T f (Φ (k + 2)) Z₀) (linFluctPath r T f b Z₀) ^ 2
      ∂(initialLaw fin (k + 2)) ≤ ENNReal.ofReal ((C * ((k + 2 : ℕ) : ℝ) ^ (-ν)) ^ 2) := by
    intro k
    have hN : 2 ≤ k + 2 := by omega
    have h := hC f hf hf0 hdisp b hb (k + 2) hN (Kε (k + 2)) (hK _ hN) (Φ (k + 2)) (hΦ _ hN)
    rw [hexp] at h
    refine le_trans (lintegral_mono fun Z₀ => ?_) h
    exact edist_sq_le_iSup _ _ _ _
      (fun t => fluctPath_apply_of_continuous ((hreg _ hN).2.1 Z₀) t)
      (fun t => linFluctPath_apply hr hω hT hfin hf hf0 hb Z₀ t)
  have hlim : Tendsto (fun k : ℕ => ENNReal.ofReal ((C * ((k + 2 : ℕ) : ℝ) ^ (-ν)) ^ 2)) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => ((k + 2 : ℕ) : ℝ) ^ (-ν)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hν).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
    have h2 := (h1.const_mul C).pow 2
    rw [mul_zero, zero_pow two_ne_zero] at h2
    simpa using ENNReal.tendsto_ofReal h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le)
    hbound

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
