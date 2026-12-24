module

public import RieszChaos.Proofs.GaussianMGF
public import RieszChaos.ProofsB.MassPathLoss
public import RieszChaos.Setting.Prelude
public import RieszChaos.Setting.Profile
public import RieszChaos.Setting.PathLossProfile
public import RieszChaos.Setting.ParticleFlow
public import RieszChaos.Setting.Measures
public import RieszChaos.Setting.Linearised
public import RieszChaos.Setting.Empirical
public import RieszChaos.Infra.TV
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Order.WithTop

/-!
# Pathwise loss of control (`theo:pathloss`)

This module states the path-loss theorem of `Coulomb-subcritical-rev1.tex`,
TeX 2274–2313 and 2360–2469, together with the measure-theoretic,
Radon–Nikodym and path-supremum interfaces used in its proof.

* The two reference laws `Q_s` of TeX 2277–2282 are separated:
  `Q_s = G_s = f_s^{⊗N}` (`PathLossReference.gaussian`) and
  `Q_s = ((1 - N⁻¹) f_s + N⁻¹ W)^{⊗N}` (`PathLossReference.mixture`).
* `pathReferenceRatio` is the explicit ratio `R_s = (F_s/Q_s)(Z(s))` along the
  collision-free Newton trajectories of TeX 2284–2288, with initial law
  `G_0 = f_0^{⊗N}`; `pathVN` is `V_N(t)` and `pathLogMaximum` is
  `sup_{0 ≤ s ≤ t} log R_s`.
* `pathLossTVLower` and `pathLossPathMaxLower` are the two right sides of the
  liminf bounds of TeX 2304–2312, extended by `1` at `λ = ∞` (encoded by
  `WithTop ℝ`, with no `EReal` arithmetic).
* The analytic inputs of the paper's proof are separated as explicit open
  nodes: `gaussian_quadratic_mgf_bound` records the Gaussian tail bound of
  TeX 2383–2386, and `theorem_pathloss_gaussian` /
  `theorem_pathloss_mixture` are the full headline statements (the
  replacement argument `eq:quadraticloss` and the triangular CLT are
  internal to these open analytic nodes).  `theorem_pathloss` packages both
  reference-law cases, and `pathLoss_infiniteLambda_*` record the `λ = ∞`
  specialization with right sides equal to `1`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace RieszChaos

/-! ## Reference laws and densities (TeX 2274–2292) -/

/-- The two reference laws `Q_s` of TeX 2277–2282: the product law `G_s`, or
the product mixture `((1 - N⁻¹) f_s + N⁻¹ W)^{⊗N}`. -/
inductive PathLossReference where
  /-- `Q_s := G_s = f_s^{⊗ N}` (TeX 2277–2278). -/
  | gaussian
  /-- `Q_s := ((1 - N⁻¹) f_s + N⁻¹ W)^{⊗ N}` (TeX 2279–2281). -/
  | mixture
  deriving DecidableEq

/-- The spatial marginal `∫ W(x,v) dv` of a phase density `W`
(TeX 2282: bounded spatial marginal of `W`). -/
noncomputable def spatialMarginal (W : Phase → ℝ) (x : Pos) : ℝ :=
  ∫ v : Pos, W (x, v) ∂(volume : Measure Pos)

/-- `W` is a continuous probability density on phase space whose spatial
marginal `x ↦ ∫ W(x,v) dv` is bounded by `M` (TeX 2282–2283).

The Bochner integrability of each velocity slice is part of the assertion that
the spatial marginal is a genuine bounded function; `probability` says that
`W dz` is a probability measure (equivalently `∫ W = 1` when `W ≥ 0`). -/
structure IsReferenceMixtureDensity (W : Phase → ℝ) (M : ℝ) : Prop where
  /-- `W` is continuous (TeX 2282). -/
  continuous : Continuous W
  /-- `W` is a probability density (TeX 2282). -/
  nonneg : ∀ z : Phase, 0 ≤ W z
  /-- `W dz` is a probability measure (TeX 2282). -/
  probability : IsProbabilityMeasure (oneParticleMeasure W)
  /-- Every velocity slice is integrable, so the spatial marginal is genuine. -/
  slice_integrable : ∀ x : Pos,
    Integrable (fun v : Pos => W (x, v)) (volume : Measure Pos)
  /-- The spatial marginal is bounded by `M` (TeX 2282–2283). -/
  spatialMarginal_le : ∀ x : Pos, spatialMarginal W x ≤ M

/-- The one-particle density of the reference law `Q_s` (TeX 2277–2281):
`f_s` in the Gaussian case and `(1 - N⁻¹) f_s + N⁻¹ W` in the mixture case.
The definition is total; for `N = 0` Lean's `0⁻¹ = 0` gives `f_s`, and for
`N = 1` it gives `W`. -/
noncomputable def referenceOneParticleDensity (f : ℝ → Phase → ℝ)
    (W : Phase → ℝ) (N : ℕ) (ref : PathLossReference) (s : ℝ) (z : Phase) : ℝ :=
  match ref with
  | .gaussian => f s z
  | .mixture => (1 - (N : ℝ)⁻¹) * f s z + (N : ℝ)⁻¹ * W z

/-- The one-particle reference measure at time `s` (TeX 2277–2281). -/
noncomputable def referenceOneParticleMeasure (f : ℝ → Phase → ℝ)
    (W : Phase → ℝ) (N : ℕ) (ref : PathLossReference) (s : ℝ) : Measure Phase :=
  oneParticleMeasure (referenceOneParticleDensity f W N ref s)

/-- The `N`-fold product reference law `Q_s` (TeX 2277–2282). -/
noncomputable def referenceLaw (f : ℝ → Phase → ℝ) (W : Phase → ℝ)
    (N : ℕ) (ref : PathLossReference) (s : ℝ) : Measure (Config N) :=
  productMeasure (referenceOneParticleMeasure f W N ref s) N

/-- The product density `∏_i q_s(Z_i)` of the reference law, where `q_s` is
`referenceOneParticleDensity` (TeX 2277–2282). -/
noncomputable def referenceProductDensity (f : ℝ → Phase → ℝ) (W : Phase → ℝ)
    (N : ℕ) (ref : PathLossReference) (s : ℝ) (Z : Config N) : ℝ :=
  ∏ i : Fin N, referenceOneParticleDensity f W N ref s (Z i)

lemma referenceOneParticleDensity_gaussian (f : ℝ → Phase → ℝ) (W : Phase → ℝ)
    (N : ℕ) (s : ℝ) (z : Phase) :
    referenceOneParticleDensity f W N .gaussian s z = f s z := rfl

lemma referenceOneParticleDensity_mixture (f : ℝ → Phase → ℝ) (W : Phase → ℝ)
    (N : ℕ) (s : ℝ) (z : Phase) :
    referenceOneParticleDensity f W N .mixture s z =
      (1 - (N : ℝ)⁻¹) * f s z + (N : ℝ)⁻¹ * W z := rfl

lemma referenceOneParticleDensity_mixture_zero (f : ℝ → Phase → ℝ) (W : Phase → ℝ)
    (s : ℝ) (z : Phase) :
    referenceOneParticleDensity f W 0 .mixture s z = f s z := by
  simp [referenceOneParticleDensity]

lemma referenceOneParticleDensity_mixture_one (f : ℝ → Phase → ℝ) (W : Phase → ℝ)
    (s : ℝ) (z : Phase) :
    referenceOneParticleDensity f W 1 .mixture s z = W z := by
  simp [referenceOneParticleDensity]

lemma referenceLaw_gaussian (f : ℝ → Phase → ℝ) (W : Phase → ℝ)
    (N : ℕ) (s : ℝ) :
    referenceLaw f W N .gaussian s = productLaw f s N := rfl

lemma referenceProductDensity_def (f : ℝ → Phase → ℝ) (W : Phase → ℝ)
    (N : ℕ) (ref : PathLossReference) (s : ℝ) (Z : Config N) :
    referenceProductDensity f W N ref s Z =
      productDensity (referenceOneParticleDensity f W N ref s) Z := rfl

/-! ## Pathwise likelihood ratio, `V_N`, and the path maximum -/

/-- The explicit Radon–Nikodym ratio `R_s = (F_s/Q_s)(Z(s))` along the
trajectory `Z(s) = S_s Z(0)` (TeX 2284–2288), with initial law
`G_0 = f_0^{⊗ N}`:
`R_s = ∏_i f_0(Z_0)_i / ∏_i q_s(S_s Z_0)_i`.

The definition is total and depends only on the trajectory point `S_s Z_0`
(since the flow inverse on collision-free configurations gives
`jointDensity S (f 0) s (S_s Z_0) = ∏_i f_0((Z_0)_i)`); it agrees with the
true Radon–Nikodym derivative along collision-free trajectories by
`pathReferenceRatio_eq_densityRatio` and `rnDeriv_particleLaw_referenceLaw`.
At `N = 0` both finite products are `1`, so `R_s = 1`. -/
noncomputable def pathReferenceRatio {N : ℕ} (S : ℝ → Config N → Config N)
    (f : ℝ → Phase → ℝ) (W : Phase → ℝ) (ref : PathLossReference)
    (s : ℝ) (Z0 : Config N) : ℝ :=
  (∏ i : Fin N, f 0 (Z0 i)) /
    (∏ i : Fin N, referenceOneParticleDensity f W N ref s ((S s Z0) i))

/-- `log R_s` along the trajectory started at `Z0`. -/
noncomputable def pathLogReferenceRatio {N : ℕ} (S : ℝ → Config N → Config N)
    (f : ℝ → Phase → ℝ) (W : Phase → ℝ) (ref : PathLossReference)
    (s : ℝ) (Z0 : Config N) : ℝ :=
  Real.log (pathReferenceRatio S f W ref s Z0)

/-- The time-average functional `V_N(t)` of TeX 2286–2288:
`V_N(t) = (1/2) log ((1/t) ∫_0^t R_s^2 ds)`.

The definition is total: on the null collision set it is set to `0`; at
`t = 0` the product `(1/0) * …` is `0` in `ℝ` and `Real.log 0 = 0`; at
`N = 0` the integrand is `1` so `V_N(t) = 0`.  This totalisation differs
from the paper's trajectory definition only on the `G_0`-null collision set
and makes `V_N` measurable from the collision-free continuity lemmas. -/
noncomputable def pathVN {N : ℕ} (S : ℝ → Config N → Config N)
    (f : ℝ → Phase → ℝ) (W : Phase → ℝ) (ref : PathLossReference)
    (t : ℝ) (Z0 : Config N) : ℝ := by
  classical
  exact if Z0 ∈ collisionSet N then 0 else
    (1 / 2 : ℝ) * Real.log
      ((1 / t) * (∫ s in Set.Ioc 0 t,
        (pathReferenceRatio S f W ref s Z0) ^ 2 ∂(volume : Measure ℝ)))

/-- The path maximum `sup_{0 ≤ s ≤ t} log R_s` of TeX 2287, as the literal
order supremum of the image of `[0,t]` on collision-free configurations and
`0` on the collision null set (with Lean's `sSup ∅ = 0` and `sSup` of an
unbounded set as junk values outside the intended domain).  This
totalisation is `G_0`-a.e. the paper's path maximum. -/
noncomputable def pathLogMaximum {N : ℕ} (S : ℝ → Config N → Config N)
    (f : ℝ → Phase → ℝ) (W : Phase → ℝ) (ref : PathLossReference)
    (t : ℝ) (Z0 : Config N) : ℝ := by
  classical
  exact if Z0 ∈ collisionSet N then 0 else
    sSup ((fun s : ℝ => pathLogReferenceRatio S f W ref s Z0) '' Set.Icc 0 t)

/-! ## Standard normal CDF and the right sides of the liminf bounds -/

/-- The standard normal distribution function `Φ` of TeX 2302–2303. -/
noncomputable def standardNormalCDF (x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (gaussianReal 0 1) x

/-- `A := a √λ` of TeX 2301–2302 (finite `λ`). -/
noncomputable def pathLossA (a lam : ℝ) : ℝ := a * Real.sqrt lam

/-- The right side of the first liminf bound of TeX 2305–2306:
`2 Φ(a√λ) - 1` for finite `λ`, and `1` for `λ = ∞`. -/
noncomputable def pathLossTVLower (a : ℝ) (lam : WithTop ℝ) : ℝ :=
  match lam with
  | ⊤ => 1
  | (lam : ℝ) => 2 * standardNormalCDF (pathLossA a lam) - 1

/-- The right side of the second liminf bound of TeX 2307–2310:
`Φ(A - u/(2A)) - e^u Φ(-A - u/(2A))` with `A = a√λ` for finite `λ`, and
`1` for `λ = ∞`. -/
noncomputable def pathLossPathMaxLower (a : ℝ) (u : ℝ) (lam : WithTop ℝ) : ℝ :=
  match lam with
  | ⊤ => 1
  | (lam : ℝ) =>
      let A := pathLossA a lam
      standardNormalCDF (A - u / (2 * A)) -
        Real.exp u * standardNormalCDF (-A - u / (2 * A))


/-! ## Elementary support for the reference densities -/

lemma inv_natCast_nonneg (N : ℕ) : 0 ≤ (N : ℝ)⁻¹ :=
  inv_nonneg.mpr (Nat.cast_nonneg N)

lemma one_sub_inv_natCast_nonneg (N : ℕ) : 0 ≤ 1 - (N : ℝ)⁻¹ := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp
  · have hle : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hinv : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hle
    linarith

lemma one_sub_inv_natCast_pos {N : ℕ} (hN : 2 ≤ N) : 0 < 1 - (N : ℝ)⁻¹ := by
  have h1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hinv : (N : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
  linarith

lemma referenceOneParticleDensity_nonneg {f : ℝ → Phase → ℝ} {W : Phase → ℝ}
    {N : ℕ} {ref : PathLossReference} {s : ℝ}
    (hf : ∀ z : Phase, 0 ≤ f s z) (hW : ∀ z : Phase, 0 ≤ W z) :
    ∀ z : Phase, 0 ≤ referenceOneParticleDensity f W N ref s z := by
  intro z
  cases ref with
  | gaussian => exact hf z
  | mixture =>
      rw [referenceOneParticleDensity_mixture]
      exact add_nonneg (mul_nonneg (one_sub_inv_natCast_nonneg N) (hf z))
        (mul_nonneg (inv_natCast_nonneg N) (hW z))

lemma referenceOneParticleDensity_pos_gaussian {f : ℝ → Phase → ℝ} {W : Phase → ℝ}
    {N : ℕ} {s : ℝ} (hf : ∀ z : Phase, 0 < f s z) :
    ∀ z : Phase, 0 < referenceOneParticleDensity f W N .gaussian s z := by
  intro z
  exact hf z

lemma referenceOneParticleDensity_pos_mixture {f : ℝ → Phase → ℝ} {W : Phase → ℝ}
    {N : ℕ} {s : ℝ} (hN : 2 ≤ N) (hf : ∀ z : Phase, 0 < f s z)
    (hW : ∀ z : Phase, 0 ≤ W z) :
    ∀ z : Phase, 0 < referenceOneParticleDensity f W N .mixture s z := by
  intro z
  rw [referenceOneParticleDensity_mixture]
  exact add_pos_of_pos_of_nonneg
    (mul_pos (one_sub_inv_natCast_pos hN) (hf z))
    (mul_nonneg (inv_natCast_nonneg N) (hW z))

lemma isProbabilityMeasure_referenceOneParticleMeasure_gaussian
    {f : ℝ → Phase → ℝ} {W : Phase → ℝ} {N : ℕ} {s : ℝ}
    (hf : IsProbabilityMeasure (oneParticleMeasure (f s))) :
    IsProbabilityMeasure (referenceOneParticleMeasure f W N .gaussian s) := by
  have h : referenceOneParticleMeasure f W N .gaussian s = oneParticleMeasure (f s) := rfl
  rw [h]
  exact hf

lemma isProbabilityMeasure_referenceOneParticleMeasure_mixture
    {f : ℝ → Phase → ℝ} {W : Phase → ℝ} {N : ℕ} {s : ℝ} {M : ℝ}
    (hfprob : IsProbabilityMeasure (oneParticleMeasure (f s)))
    (hfmeas : Measurable (f s)) (hfnn : ∀ z : Phase, 0 ≤ f s z)
    (hW : IsReferenceMixtureDensity W M) :
    IsProbabilityMeasure (referenceOneParticleMeasure f W N .mixture s) := by
  have hN0 : (0 : ℝ) ≤ 1 - (N : ℝ)⁻¹ := one_sub_inv_natCast_nonneg N
  have hNinv : (0 : ℝ) ≤ (N : ℝ)⁻¹ := inv_natCast_nonneg N
  have hmeas_f : Measurable (fun z : Phase => ENNReal.ofReal (f s z)) :=
    ENNReal.measurable_ofReal.comp hfmeas
  have hmeas_W : Measurable (fun z : Phase => ENNReal.ofReal (W z)) :=
    ENNReal.measurable_ofReal.comp hW.continuous.measurable
  have hc1 : Measurable (fun z : Phase =>
      ENNReal.ofReal (1 - (N : ℝ)⁻¹) * ENNReal.ofReal (f s z)) :=
    Measurable.mul measurable_const hmeas_f
  have hdens : (fun z : Phase =>
        ENNReal.ofReal (referenceOneParticleDensity f W N .mixture s z)) =
      fun z : Phase =>
        ENNReal.ofReal (1 - (N : ℝ)⁻¹) * ENNReal.ofReal (f s z) +
          ENNReal.ofReal ((N : ℝ)⁻¹) * ENNReal.ofReal (W z) := by
    funext z
    rw [referenceOneParticleDensity_mixture, ENNReal.ofReal_add
      (mul_nonneg hN0 (hfnn z)) (mul_nonneg hNinv (hW.nonneg z)),
      ENNReal.ofReal_mul hN0, ENNReal.ofReal_mul hNinv]
  have hf_lin : ∫⁻ z : Phase, ENNReal.ofReal (f s z) = 1 := by
    have := hfprob
    have h := oneParticleMeasure_apply (f := f s) MeasurableSet.univ
    rw [setLIntegral_univ] at h
    rw [← h, measure_univ]
  have hW_lin : ∫⁻ z : Phase, ENNReal.ofReal (W z) = 1 := by
    have := hW.probability
    have h := oneParticleMeasure_apply (f := W) MeasurableSet.univ
    rw [setLIntegral_univ] at h
    rw [← h, measure_univ]
  rw [isProbabilityMeasure_iff]
  unfold referenceOneParticleMeasure oneParticleMeasure
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, hdens,
    lintegral_add_left hc1, lintegral_const_mul _ hmeas_f,
    lintegral_const_mul _ hmeas_W, hf_lin, hW_lin, mul_one, mul_one]
  rw [← ENNReal.ofReal_add hN0 hNinv]
  have hsum : (1 - (N : ℝ)⁻¹) + (N : ℝ)⁻¹ = (1 : ℝ) := by ring
  rw [hsum, ENNReal.ofReal_one]

lemma isProbabilityMeasure_referenceLaw
    {f : ℝ → Phase → ℝ} {W : Phase → ℝ} {N : ℕ} {ref : PathLossReference}
    {s : ℝ} (hprob : IsProbabilityMeasure (referenceOneParticleMeasure f W N ref s)) :
    IsProbabilityMeasure (referenceLaw f W N ref s) := by
  have := hprob
  unfold referenceLaw productMeasure
  infer_instance

/-! ## Standard normal distribution function -/

lemma standardNormalCDF_nonneg (x : ℝ) : 0 ≤ standardNormalCDF x :=
  ProbabilityTheory.cdf_nonneg _ x

lemma standardNormalCDF_le_one (x : ℝ) : standardNormalCDF x ≤ 1 :=
  ProbabilityTheory.cdf_le_one _ x

lemma monotone_standardNormalCDF : Monotone standardNormalCDF :=
  ProbabilityTheory.monotone_cdf _

lemma tendsto_standardNormalCDF_atTop :
    Tendsto standardNormalCDF atTop (𝓝 1) :=
  ProbabilityTheory.tendsto_cdf_atTop _

lemma tendsto_standardNormalCDF_atBot :
    Tendsto standardNormalCDF atBot (𝓝 0) :=
  ProbabilityTheory.tendsto_cdf_atBot _

lemma standardNormalCDF_eq_real (x : ℝ) :
    standardNormalCDF x = (gaussianReal 0 1).real (Set.Iic x) :=
  ProbabilityTheory.cdf_eq_real _ x


/-! ## Pathwise ratio: elementary identifications and measurability -/

lemma pathReferenceRatio_eq_densityRatio {N : ℕ} (S : ℝ → Config N → Config N)
    (f : ℝ → Phase → ℝ) (W : Phase → ℝ) (ref : PathLossReference)
    (s : ℝ) (Z0 : Config N) (h_inv : S (-s) (S s Z0) = Z0) :
    pathReferenceRatio S f W ref s Z0 =
      densityRatio S (fun t => referenceOneParticleDensity f W N ref t)
        (f 0) s (S s Z0) := by
  unfold pathReferenceRatio densityRatio
  rw [jointDensity_along_trajectory S (f 0) s Z0 h_inv]
  rfl

lemma log_pathReferenceRatio_gaussian {N : ℕ} (S : ℝ → Config N → Config N)
    (f : ℝ → Phase → ℝ) (W : Phase → ℝ) (s : ℝ) (Z0 : Config N)
    (h_inv : S (-s) (S s Z0) = Z0)
    (hfin_pos : ∀ i : Fin N, 0 < f 0 (Z0 i))
    (hf_pos : ∀ i : Fin N, 0 < f s ((S s Z0) i)) :
    Real.log (pathReferenceRatio (N := N) S f W .gaussian s Z0) =
      pathLogRatio S f (f 0) s Z0 := by
  rw [pathReferenceRatio_eq_densityRatio S f W .gaussian s Z0 h_inv]
  have hq : (fun t : ℝ => referenceOneParticleDensity f W N .gaussian t) = f := rfl
  rw [hq]
  simpa [logDensityRatio] using
    logDensityRatio_along_trajectory_eq_pathLogRatio S f (f 0) s Z0 h_inv
      hfin_pos hf_pos

lemma pathReferenceRatio_pos {N : ℕ} {S : ℝ → Config N → Config N}
    {f : ℝ → Phase → ℝ} {W : Phase → ℝ} {ref : PathLossReference} {s : ℝ}
    {Z0 : Config N}
    (hnum : ∀ i : Fin N, 0 < f 0 (Z0 i))
    (hden : ∀ i : Fin N,
      0 < referenceOneParticleDensity f W N ref s ((S s Z0) i)) :
    0 < pathReferenceRatio S f W ref s Z0 := by
  unfold pathReferenceRatio
  exact div_pos (Finset.prod_pos fun i _ => hnum i)
    (Finset.prod_pos fun i _ => hden i)

lemma pathReferenceRatio_nonneg {N : ℕ} {S : ℝ → Config N → Config N}
    {f : ℝ → Phase → ℝ} {W : Phase → ℝ} {ref : PathLossReference} {s : ℝ}
    {Z0 : Config N}
    (hnum : ∀ i : Fin N, 0 ≤ f 0 (Z0 i))
    (hden : ∀ i : Fin N,
      0 ≤ referenceOneParticleDensity f W N ref s ((S s Z0) i)) :
    0 ≤ pathReferenceRatio S f W ref s Z0 := by
  unfold pathReferenceRatio
  exact div_nonneg (Finset.prod_nonneg fun i _ => hnum i)
    (Finset.prod_nonneg fun i _ => hden i)

lemma measurable_pathReferenceRatio {α : ℝ} {N : ℕ}
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow α S)
    {f : ℝ → Phase → ℝ} {W : Phase → ℝ} {ref : PathLossReference} {s : ℝ}
    (hfin_meas : Measurable (f 0))
    (hq_meas : Measurable (referenceOneParticleDensity f W N ref s)) :
    Measurable (fun Z0 : Config N => pathReferenceRatio S f W ref s Z0) := by
  unfold pathReferenceRatio
  have hnum : Measurable (fun Z0 : Config N => ∏ i : Fin N, f 0 (Z0 i)) :=
    Finset.measurable_prod _ fun i _ =>
      hfin_meas.comp (measurable_pi_apply i)
  have hden : Measurable (fun Z0 : Config N =>
      ∏ i : Fin N, referenceOneParticleDensity f W N ref s ((S s Z0) i)) :=
    Finset.measurable_prod _ fun i _ =>
      hq_meas.comp ((measurable_pi_apply i).comp (hS.measurable s))
  exact hnum.div hden

lemma measurable_pathLogReferenceRatio {α : ℝ} {N : ℕ}
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow α S)
    {f : ℝ → Phase → ℝ} {W : Phase → ℝ} {ref : PathLossReference} {s : ℝ}
    (hfin_meas : Measurable (f 0))
    (hq_meas : Measurable (referenceOneParticleDensity f W N ref s)) :
    Measurable (fun Z0 : Config N =>
      pathLogReferenceRatio S f W ref s Z0) := by
  exact Real.measurable_log.comp
    (measurable_pathReferenceRatio hS hfin_meas hq_meas)


/-! ## Density of the particle law along a Riesz flow -/

/-- Off-collision volume preservation gives the density formula for the
particle law `F_t = (S_t)_# G_0` of TeX 94–99 without requiring the flow
identity on the null collision set.  This is the version used for the
Radon–Nikodym ratio `F_s/Q_s` in TeX 2284–2288. -/
theorem particleLaw_eq_withDensity_jointDensity_of_flow {α : ℝ} {N : ℕ}
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow α S)
    {fin : Phase → ℝ} (hfin : Measurable fin) (hnn : ∀ z : Phase, 0 ≤ fin z)
    (t : ℝ) :
    particleLaw S fin t =
      (volume : Measure (Config N)).withDensity
        (fun Z => ENNReal.ofReal (jointDensity S fin t Z)) := by
  let T : Config N → Config N := S t
  let Sinv : Config N → Config N := S (-t)
  have hT : MeasurePreserving T (volume : Measure (Config N)) volume :=
    hS.volume_preserving_global t
  have hTmeas : Measurable T := hS.measurable t
  have hSinvmeas : Measurable Sinv := hS.measurable (-t)
  have hnull : (volume : Measure (Config N)) (collisionSet N) = 0 :=
    volume_collisionSet_eq_zero N
  let g : Config N → ENNReal :=
    fun x => ENNReal.ofReal (productDensity fin x)
  have hgmeas : Measurable g := by
    refine ENNReal.measurable_ofReal.comp ?_
    exact Finset.measurable_prod _ fun i _ =>
      hfin.comp (measurable_pi_apply i)
  unfold particleLaw pushforwardLaw
  rw [initialProductLaw_eq_withDensity_productDensity hfin hnn]
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply hTmeas hA, withDensity_apply _ (hTmeas hA),
    withDensity_apply _ hA]
  have hFmeas : Measurable (fun x : Config N =>
      A.indicator (fun y => g (Sinv y)) x) :=
    (hgmeas.comp hSinvmeas).indicator hA
  have hcomp : (fun x : Config N =>
      A.indicator (fun y => g (Sinv y)) (T x))
      =ᵐ[volume] (T ⁻¹' A).indicator g := by
    filter_upwards [compl_mem_ae_iff.2 hnull] with x hx
    have hfree : IsCollisionFree x :=
      (isCollisionFree_iff_not_mem_collisionSet x).mpr hx
    have hST : Sinv (T x) = x := hS.flow_neg_apply t hfree
    by_cases hTx : T x ∈ A
    · have hxpre : x ∈ T ⁻¹' A := hTx
      simp [Set.indicator_of_mem, hTx, hxpre, hST]
    · have hxpre : x ∉ T ⁻¹' A := hTx
      simp [Set.indicator_of_notMem, hTx, hxpre]
  have hchain : ∫⁻ y in A, g (Sinv y) ∂(volume : Measure (Config N)) =
      ∫⁻ x in T ⁻¹' A, g x ∂(volume : Measure (Config N)) := by
    rw [← lintegral_indicator hA]
    rw [← hT.lintegral_comp hFmeas]
    rw [lintegral_congr_ae hcomp, lintegral_indicator (hTmeas hA)]
  simpa [g, T, Sinv, jointDensity, productDensity] using hchain.symm


lemma measurable_jointDensity {N : ℕ} (S : ℝ → Config N → Config N)
    {fin : Phase → ℝ} (hfin : Measurable fin) (t : ℝ)
    (hSmeas : Measurable (S (-t))) :
    Measurable (fun Z : Config N => jointDensity S fin t Z) := by
  unfold jointDensity
  exact Finset.measurable_prod _ fun i _ =>
    hfin.comp ((measurable_pi_apply i).comp hSmeas)

instance sigmaFinite_referenceLaw (f : ℝ → Phase → ℝ) (W : Phase → ℝ)
    (N : ℕ) (ref : PathLossReference) (s : ℝ) :
    SigmaFinite (referenceLaw f W N ref s) := by
  unfold referenceLaw referenceOneParticleMeasure productMeasure
  infer_instance

lemma referenceLaw_eq_withDensity_productDensity {f : ℝ → Phase → ℝ}
    {W : Phase → ℝ} {N : ℕ} {ref : PathLossReference} {s : ℝ}
    (hmeas : Measurable (referenceOneParticleDensity f W N ref s))
    (hnn : ∀ z : Phase, 0 ≤ referenceOneParticleDensity f W N ref s z) :
    referenceLaw f W N ref s =
      (volume : Measure (Config N)).withDensity
        (fun Z => ENNReal.ofReal (referenceProductDensity f W N ref s Z)) := by
  unfold referenceLaw referenceOneParticleMeasure
  rw [productMeasure_eq_withDensity hmeas]
  congr 1
  funext Z
  exact (ENNReal.ofReal_prod_of_nonneg fun i _ => hnn (Z i)).symm

/-- The explicit density ratio of `F_s` with respect to the reference law
`Q_s` is a Radon–Nikodym derivative (TeX 2284–2288).  Positivity of the
reference density is needed only to divide by `q_s(Z)` on the nose. -/
theorem rnDeriv_particleLaw_referenceLaw {α : ℝ} {N : ℕ}
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow α S)
    {f : ℝ → Phase → ℝ} {W : Phase → ℝ} {ref : PathLossReference} {s : ℝ}
    (hfin : Measurable (f 0)) (hfin_nn : ∀ z : Phase, 0 ≤ f 0 z)
    (hqmeas : Measurable (referenceOneParticleDensity f W N ref s))
    (hqnn : ∀ z : Phase, 0 ≤ referenceOneParticleDensity f W N ref s z)
    (hqpos : ∀ z : Phase, 0 < referenceOneParticleDensity f W N ref s z) :
    (particleLaw S (f 0) s).rnDeriv (referenceLaw f W N ref s)
      =ᵐ[referenceLaw f W N ref s]
      fun Z : Config N => ENNReal.ofReal
        (densityRatio S (fun t => referenceOneParticleDensity f W N ref t)
          (f 0) s Z) := by
  let JOINT : Config N → ℝ := jointDensity S (f 0) s
  let QD : Config N → ℝ := referenceProductDensity f W N ref s
  let ratioR : Config N → ℝ := fun Z => JOINT Z / QD Z
  have hJoint_meas : Measurable JOINT := by
    simpa [JOINT] using
      measurable_jointDensity S hfin s (hS.measurable (-s))
  have hQD_meas : Measurable QD := by
    unfold QD referenceProductDensity
    exact Finset.measurable_prod _ fun i _ => hqmeas.comp (measurable_pi_apply i)
  have hQD_nn : ∀ Z : Config N, 0 ≤ QD Z := by
    intro Z
    unfold QD referenceProductDensity
    exact Finset.prod_nonneg fun i _ => hqnn (Z i)
  have hQD_pos : ∀ Z : Config N, 0 < QD Z := by
    intro Z
    unfold QD referenceProductDensity
    exact Finset.prod_pos fun i _ => hqpos (Z i)
  have hratio_meas : Measurable (fun Z : Config N => ENNReal.ofReal (ratioR Z)) :=
    ENNReal.measurable_ofReal.comp (hJoint_meas.div hQD_meas)
  have hFQ : particleLaw S (f 0) s =
      (referenceLaw f W N ref s).withDensity
        (fun Z : Config N => ENNReal.ofReal (ratioR Z)) := by
    rw [particleLaw_eq_withDensity_jointDensity_of_flow hS hfin hfin_nn s,
      referenceLaw_eq_withDensity_productDensity hqmeas hqnn]
    rw [← withDensity_mul (volume : Measure (Config N))
      (f := fun Z => ENNReal.ofReal (QD Z))
      (g := fun Z => ENNReal.ofReal (ratioR Z))
      (ENNReal.measurable_ofReal.comp hQD_meas) hratio_meas]
    congr 1
    funext Z
    change ENNReal.ofReal (JOINT Z) =
      ENNReal.ofReal (QD Z) * ENNReal.ofReal (ratioR Z)
    rw [← ENNReal.ofReal_mul (hQD_nn Z)]
    congr 1
    have hne : QD Z ≠ 0 := (hQD_pos Z).ne'
    change JOINT Z = QD Z * (JOINT Z / QD Z)
    rw [mul_comm, div_mul_cancel₀ _ hne]
  have hrn := Measure.eq_rnDeriv (μ := particleLaw S (f 0) s)
    (ν := referenceLaw f W N ref s) (s := 0)
    (f := fun Z : Config N => ENNReal.ofReal (ratioR Z)) hratio_meas
    Measure.MutuallySingular.zero_left (by simpa using hFQ)
  have hfun : (fun Z : Config N => ENNReal.ofReal (ratioR Z)) =
      fun Z : Config N => ENNReal.ofReal
        (densityRatio S (fun t => referenceOneParticleDensity f W N ref t)
          (f 0) s Z) := by
    funext Z
    rfl
  rw [hfun] at hrn
  exact hrn.symm


/-! ## Probabilities of the reference laws and measurability of densities -/

lemma isProbabilityMeasure_initialProductLaw_of_pathLossProfile {T : ℝ}
    {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f) (N : ℕ) :
    IsProbabilityMeasure (initialProductLaw (f 0) N) := by
  apply isProbabilityMeasure_initialProductLaw
  apply isProbabilityMeasure_oneParticleMeasure
  · have h0 : (0 : ℝ) ∈ profileTimeInterval T := by
      refine ⟨le_rfl, ?_⟩
      linarith [hbase.hT]
    exact hbase.classical.integrable 0 h0
  · intro z
    exact le_of_lt (hbase.positive 0 (by
      refine ⟨le_rfl, ?_⟩
      linarith [hbase.hT]) z)
  · exact hbase.initial_mass_one

lemma PathLossProfile.measurable_of_mem {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    Measurable (f s) := by
  have hcd : ContDiff ℝ 2 (f s) := hbase.contDiff_two s hs
  exact hcd.continuous.measurable

lemma isProbabilityMeasure_oneParticleMeasure_of_vlasovFrame
    {T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile 2 T f)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame 2 T f Φ)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    IsProbabilityMeasure (oneParticleMeasure (f s)) := by
  have h := hbase.isProbabilityMeasure_vlasovMeasure hframe hs
  simpa [vlasovMeasure, oneParticleMeasure] using h

lemma measurable_referenceOneParticleDensity {f : ℝ → Phase → ℝ} {W : Phase → ℝ}
    {N : ℕ} {ref : PathLossReference} {s : ℝ}
    (hf : Measurable (f s)) (hW : Continuous W) :
    Measurable (referenceOneParticleDensity f W N ref s) := by
  cases ref with
  | gaussian => exact hf
  | mixture =>
      rw [show referenceOneParticleDensity f W N .mixture s =
        fun z : Phase => (1 - (N : ℝ)⁻¹) * f s z + (N : ℝ)⁻¹ * W z from rfl]
      exact (measurable_const.mul hf).add (measurable_const.mul hW.measurable)

lemma isProbabilityMeasure_referenceLaw_of_baseProfile
    {T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile 2 T f)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame 2 T f Φ)
    {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {W : Phase → ℝ} {M : ℝ} (hW : IsReferenceMixtureDensity W M)
    (N : ℕ) (ref : PathLossReference) :
    IsProbabilityMeasure (referenceLaw f W N ref s) := by
  have hfprob : IsProbabilityMeasure (oneParticleMeasure (f s)) :=
    isProbabilityMeasure_oneParticleMeasure_of_vlasovFrame hbase hframe hs
  cases ref with
  | gaussian =>
      exact isProbabilityMeasure_referenceLaw
        (isProbabilityMeasure_referenceOneParticleMeasure_gaussian hfprob)
  | mixture =>
      have hfmeas : Measurable (f s) := hbase.toPathLossProfile.measurable_of_mem hs
      have hfnn : ∀ z : Phase, 0 ≤ f s z := fun z =>
        le_of_lt (hbase.positive s hs z)
      exact isProbabilityMeasure_referenceLaw
        (isProbabilityMeasure_referenceOneParticleMeasure_mixture
          hfprob hfmeas hfnn hW)


/-! ## Continuity, integrability and measurability along trajectories -/

private lemma continuousOn_finset_prod' {ι X : Type*} [TopologicalSpace X] {s : Set X}
    {g : ι → X → ℝ} (t : Finset ι) (hg : ∀ i ∈ t, ContinuousOn (g i) s) :
    ContinuousOn (fun x => ∏ i ∈ t, g i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : X => (1 : ℝ)) s)
  | insert a t ha ih =>
      have hga : ContinuousOn (g a) s := hg a (Finset.mem_insert_self a t)
      have hgt : ContinuousOn (fun x => ∏ i ∈ t, g i x) s :=
        ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
      have hmul : ContinuousOn (fun x => g a x * (∏ i ∈ t, g i x)) s :=
        hga.mul hgt
      simpa [Finset.prod_insert ha] using hmul

lemma continuousOn_pathReferenceRatio_of_profile {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) {W : Phase → ℝ} (hWcont : Continuous W)
    (hWnn : ∀ z : Phase, 0 ≤ W z) {N : ℕ} (hN : 2 ≤ N)
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {ref : PathLossReference} {Z0 : Config N} (hfree : IsCollisionFree Z0) :
    ContinuousOn (fun s : ℝ => pathReferenceRatio S f W ref s Z0)
      (profileTimeInterval T) := by
  have hSdiff : Differentiable ℝ (fun s : ℝ => S s Z0) := fun t =>
    (hS.deriv t Z0 hfree).differentiableAt
  have hScont : Continuous (fun s : ℝ => S s Z0) := hSdiff.continuous
  have hfcont : ContinuousOn (fun p : ℝ × Phase => f p.1 p.2)
      ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) :=
    hbase.classical.contDiffOn.continuousOn
  have hcoord_cont : ∀ i : Fin N, Continuous (fun s : ℝ => (S s Z0) i) := fun i =>
    (continuous_apply i).comp hScont
  have hf_along : ∀ i : Fin N,
      ContinuousOn (fun s : ℝ => f s ((S s Z0) i)) (profileTimeInterval T) := by
    intro i
    have hcomp : ContinuousOn (fun s : ℝ => (s, (S s Z0) i)) (profileTimeInterval T) :=
      continuousOn_id.prodMk (hcoord_cont i).continuousOn
    have hmaps : Set.MapsTo (fun s : ℝ => (s, (S s Z0) i)) (profileTimeInterval T)
        ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) := by
      intro s hs
      exact ⟨hs, Set.mem_univ _⟩
    exact (hfcont.comp hcomp hmaps)
  have hW_along : ∀ i : Fin N,
      ContinuousOn (fun s : ℝ => W ((S s Z0) i)) (profileTimeInterval T) := fun i =>
    (hWcont.comp (hcoord_cont i)).continuousOn
  have hq_cont : ∀ i : Fin N, ContinuousOn (fun s : ℝ =>
      referenceOneParticleDensity f W N ref s ((S s Z0) i))
      (profileTimeInterval T) := by
    intro i
    cases ref with
    | gaussian => exact hf_along i
    | mixture =>
        have h1 : ContinuousOn (fun s : ℝ =>
            (1 - (N : ℝ)⁻¹) * f s ((S s Z0) i)) (profileTimeInterval T) :=
          (hf_along i).const_mul _
        have h2 : ContinuousOn (fun s : ℝ =>
            (N : ℝ)⁻¹ * W ((S s Z0) i)) (profileTimeInterval T) :=
          (hW_along i).const_mul _
        convert h1.add h2 using 1
        funext s
        rfl
  have hden_cont : ContinuousOn (fun s : ℝ =>
      ∏ i : Fin N, referenceOneParticleDensity f W N ref s ((S s Z0) i))
      (profileTimeInterval T) := by
    simpa using continuousOn_finset_prod' (Finset.univ : Finset (Fin N))
      (fun i _ => hq_cont i)
  have hden_ne : ∀ s ∈ profileTimeInterval T,
      (∏ i : Fin N, referenceOneParticleDensity f W N ref s ((S s Z0) i)) ≠ 0 := by
    intro s hs
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    cases ref with
    | gaussian => exact (hbase.positive s hs ((S s Z0) i)).ne'
    | mixture =>
        exact (referenceOneParticleDensity_pos_mixture hN
          (hbase.positive s hs) hWnn ((S s Z0) i)).ne'
  have hnum_cont : ContinuousOn (fun _ : ℝ =>
      ∏ i : Fin N, f 0 (Z0 i)) (profileTimeInterval T) := continuousOn_const
  unfold pathReferenceRatio
  exact hnum_cont.div hden_cont hden_ne

lemma continuousOn_pathLogReferenceRatio_of_profile {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) {W : Phase → ℝ} (hWcont : Continuous W)
    (hWnn : ∀ z : Phase, 0 ≤ W z) {N : ℕ} (hN : 2 ≤ N)
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {ref : PathLossReference} {Z0 : Config N} (hfree : IsCollisionFree Z0) :
    ContinuousOn (fun s : ℝ => pathLogReferenceRatio S f W ref s Z0)
      (profileTimeInterval T) := by
  apply ContinuousOn.log (continuousOn_pathReferenceRatio_of_profile hbase hWcont hWnn hN hS hfree)
  intro s hs
  have hnum : ∀ i : Fin N, 0 < f 0 (Z0 i) := fun i =>
    hbase.positive 0 (by
      refine ⟨le_rfl, ?_⟩
      linarith [hbase.hT]) (Z0 i)
  have hden : ∀ i : Fin N, 0 < referenceOneParticleDensity f W N ref s ((S s Z0) i) := by
    intro i
    cases ref with
    | gaussian => exact hbase.positive s hs ((S s Z0) i)
    | mixture =>
        exact referenceOneParticleDensity_pos_mixture hN (hbase.positive s hs)
          hWnn ((S s Z0) i)
  exact (pathReferenceRatio_pos hnum hden).ne'

lemma integrableOn_pathReferenceRatio_sq {T : ℝ} {f : ℝ → Phase → ℝ}
    {W : Phase → ℝ} {N : ℕ} {ref : PathLossReference}
    {S : ℝ → Config N → Config N} {Z0 : Config N} {t : ℝ}
    (hcont : ContinuousOn (fun s : ℝ => pathReferenceRatio S f W ref s Z0)
      (profileTimeInterval T)) (htT : t ≤ T) :
    IntegrableOn (fun s : ℝ => (pathReferenceRatio S f W ref s Z0) ^ 2)
      (Set.Ioc 0 t) := by
  have hsub : Set.Icc (0 : ℝ) t ⊆ profileTimeInterval T := by
    intro s hs
    refine ⟨hs.1, ?_⟩
    linarith [hs.2, htT]
  have hcontI : ContinuousOn (fun s : ℝ => (pathReferenceRatio S f W ref s Z0) ^ 2)
      (Set.Icc 0 t) := (hcont.mono hsub).pow 2
  exact (hcontI.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self


/-! ## Carathéodory measurability on a compact time interval -/

private lemma tendsto_floor_div_nat_succ (s : ℝ) :
    Tendsto (fun n : ℕ => (Int.floor (((n + 1 : ℕ) : ℝ) * s) : ℝ) / ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 s) := by
  have hupper : Tendsto (fun _ : ℕ => s) atTop (𝓝 s) := tendsto_const_nhds
  have hlower : Tendsto (fun n : ℕ => s - 1 / ((n : ℝ) + 1)) atTop (𝓝 s) := by
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have := (tendsto_const_nhds (x := s) (f := (atTop : Filter ℕ))).sub h1
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlower hupper ?_ ?_
  · intro n
    have hnpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by norm_num
    have hlt : ((n + 1 : ℕ) : ℝ) * s <
        (Int.floor (((n + 1 : ℕ) : ℝ) * s) : ℝ) + 1 := Int.lt_floor_add_one _
    have hlt' : ((n + 1 : ℕ) : ℝ) * s - 1 <
        (Int.floor (((n + 1 : ℕ) : ℝ) * s) : ℝ) := by linarith
    have heq : s - 1 / ((n : ℝ) + 1) =
        (((n + 1 : ℕ) : ℝ) * s - 1) / ((n + 1 : ℕ) : ℝ) := by
      rw [hcast]
      field_simp [hnpos.ne']
    change s - 1 / ((n : ℝ) + 1) ≤
      (Int.floor (((n + 1 : ℕ) : ℝ) * s) : ℝ) / ((n + 1 : ℕ) : ℝ)
    rw [heq]
    exact div_le_div_of_nonneg_right hlt'.le hnpos.le
  · intro n
    have hnpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hle : (Int.floor (((n + 1 : ℕ) : ℝ) * s) : ℝ) ≤
        ((n + 1 : ℕ) : ℝ) * s := Int.floor_le _
    rw [div_le_iff₀ hnpos]
    simpa [mul_comm] using hle

private lemma measurable_floorStep_Ioc
    {X : Type*} [MeasurableSpace X]
    (F : ℝ → X → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hmeas : ∀ s ∈ Set.Icc 0 t, Measurable (F s))
    {n : ℕ} (hn : 1 ≤ n) :
    Measurable (fun p : ℝ × X =>
      if p.1 ∈ Set.Ioc 0 t then
        F ((Int.floor ((n : ℝ) * p.1) : ℝ) / (n : ℝ)) p.2
      else 0) := by
  classical
  let M : ℕ := Int.toNat (Int.floor ((n : ℝ) * t))
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hM_nonneg : 0 ≤ Int.floor ((n : ℝ) * t) := by
    rw [Int.floor_nonneg]
    positivity
  have hM_int : (M : ℤ) = Int.floor ((n : ℝ) * t) := by
    dsimp [M]
    exact Int.toNat_of_nonneg hM_nonneg
  have hM_le : (M : ℝ) ≤ (n : ℝ) * t := by
    have := Int.floor_le ((n : ℝ) * t)
    rw [← hM_int] at this
    simpa using this
  let term : ℕ → ℝ × X → ℝ := fun k p =>
    if Int.floor ((n : ℝ) * p.1) = (k : ℤ) then
      (if p.1 ∈ Set.Ioc 0 t then F (((k : ℝ) / (n : ℝ))) p.2 else 0)
    else 0
  have hterm : ∀ k ∈ Finset.range (M + 1), Measurable (term k) := by
    intro k hk
    have hk_le : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hkIcc : ((k : ℝ) / (n : ℝ)) ∈ Set.Icc (0 : ℝ) t := by
      refine ⟨div_nonneg (by positivity) hnpos.le, ?_⟩
      rw [div_le_iff₀ hnpos]
      have hk_le_k : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk_le
      have : (k : ℝ) ≤ (n : ℝ) * t := le_trans hk_le_k hM_le
      nlinarith
    have hfl : Measurable (fun p : ℝ × X => Int.floor ((n : ℝ) * p.1)) :=
      Int.measurable_floor.comp (measurable_fst.const_mul (n : ℝ))
    have hset : MeasurableSet {p : ℝ × X |
        Int.floor ((n : ℝ) * p.1) = (k : ℤ)} :=
      MeasurableSet.preimage (measurableSet_singleton (k : ℤ)) hfl
    have hpIoc : MeasurableSet {p : ℝ × X | p.1 ∈ Set.Ioc (0 : ℝ) t} :=
      MeasurableSet.preimage measurableSet_Ioc measurable_fst
    have hFk : Measurable (fun p : ℝ × X => F (((k : ℝ) / (n : ℝ))) p.2) :=
      (hmeas _ hkIcc).comp measurable_snd
    have hinner : Measurable (fun p : ℝ × X =>
        if p.1 ∈ Set.Ioc (0 : ℝ) t then F (((k : ℝ) / (n : ℝ))) p.2 else 0) :=
      Measurable.ite hpIoc hFk measurable_const
    exact Measurable.ite hset hinner measurable_const
  have hsum : Measurable (fun p : (ℝ × X) => Finset.sum (Finset.range (M + 1)) (fun k => term k p)) :=
    Finset.measurable_sum _ hterm
  have heq : (fun p : ℝ × X =>
      if p.1 ∈ Set.Ioc 0 t then
        F ((Int.floor ((n : ℝ) * p.1) : ℝ) / (n : ℝ)) p.2
      else 0) =
      fun p : (ℝ × X) => Finset.sum (Finset.range (M + 1)) (fun k => term k p) := by
    funext p
    by_cases hp : p.1 ∈ Set.Ioc 0 t
    · have hfl_nonneg : 0 ≤ Int.floor ((n : ℝ) * p.1) := by
        rw [Int.floor_nonneg]
        exact mul_nonneg (by positivity) (le_of_lt hp.1)
      have hfl_le : Int.floor ((n : ℝ) * p.1) ≤ Int.floor ((n : ℝ) * t) :=
        Int.floor_mono (mul_le_mul_of_nonneg_left hp.2 hnpos.le)
      have hfl_le_M : Int.toNat (Int.floor ((n : ℝ) * p.1)) ≤ M :=
        Int.toNat_le_toNat hfl_le
      let k0 := Int.toNat (Int.floor ((n : ℝ) * p.1))
      have hk0mem : k0 ∈ Finset.range (M + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le hfl_le_M)
      rw [Finset.sum_eq_single k0]
      · have hfl_eq : Int.floor ((n : ℝ) * p.1) = (k0 : ℤ) := by
          dsimp [k0]
          exact (Int.toNat_of_nonneg hfl_nonneg).symm
        have hcastk : (((k0 : ℤ)) : ℝ) = (k0 : ℝ) := by simp
        simp only [term, hp, ite_true, hfl_eq, hcastk]
      · intro j hj hne
        have hne' : Int.floor ((n : ℝ) * p.1) ≠ (j : ℤ) := by
          intro h
          apply hne
          have hnat : Int.toNat (Int.floor ((n : ℝ) * p.1)) =
              Int.toNat (j : ℤ) := by rw [h]
          have hjnonneg : 0 ≤ (j : ℤ) := Int.natCast_nonneg j
          simpa [k0, Int.toNat_of_nonneg hjnonneg] using hnat.symm
        simp [term, hne']
      · intro hk0
        exact absurd hk0mem hk0
    · have hinner_zero : ∀ k : ℕ,
          (if p.1 ∈ Set.Ioc (0 : ℝ) t then
            F (((k : ℝ) / (n : ℝ))) p.2 else 0) = 0 := fun k => by simp [hp]
      have : ∀ k ∈ Finset.range (M + 1), term k p = 0 := by
        intro k hk
        dsimp [term]
        rw [hinner_zero k]
        split_ifs <;> rfl
      simp [hp, Finset.sum_congr rfl this]
  rw [heq]
  exact hsum

private lemma measurable_modified_Ioc_of_continuousOn
    {X : Type*} [MeasurableSpace X]
    (F : ℝ → X → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hmeas : ∀ s ∈ Set.Icc 0 t, Measurable (F s))
    (hcont : ∀ x : X, ContinuousOn (fun s => F s x) (Set.Icc 0 t)) :
    Measurable (fun p : ℝ × X =>
      if p.1 ∈ Set.Ioc 0 t then F p.1 p.2 else 0) := by
  let q : ℕ → ℝ → ℝ := fun n s =>
    (Int.floor (((n + 1 : ℕ) : ℝ) * s) : ℝ) / ((n + 1 : ℕ) : ℝ)
  have hstep : ∀ n : ℕ, Measurable (fun p : ℝ × X =>
      if p.1 ∈ Set.Ioc 0 t then F (q n p.1) p.2 else 0) := by
    intro n
    exact measurable_floorStep_Ioc F ht hmeas (n := n + 1) (by omega)
  have hlim : Tendsto (fun n : ℕ => fun p : ℝ × X =>
      if p.1 ∈ Set.Ioc 0 t then F (q n p.1) p.2 else 0) atTop
      (𝓝 (fun p : ℝ × X => if p.1 ∈ Set.Ioc 0 t then F p.1 p.2 else 0)) := by
    rw [tendsto_pi_nhds]
    intro p
    by_cases hp : p.1 ∈ Set.Ioc 0 t
    · have hsIcc : p.1 ∈ Set.Icc (0 : ℝ) t := ⟨le_of_lt hp.1, hp.2⟩
      have hq_tend : Tendsto (fun n : ℕ => q n p.1) atTop (𝓝 p.1) :=
        tendsto_floor_div_nat_succ p.1
      have hq_mem : ∀ᶠ n : ℕ in atTop, q n p.1 ∈ Set.Icc (0 : ℝ) t := by
        filter_upwards with n
        have hnpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hfl_nonneg : 0 ≤ Int.floor (((n + 1 : ℕ) : ℝ) * p.1) := by
          rw [Int.floor_nonneg]
          exact mul_nonneg (by positivity) (le_of_lt hp.1)
        have hfl_le : Int.floor (((n + 1 : ℕ) : ℝ) * p.1) ≤
            Int.floor (((n + 1 : ℕ) : ℝ) * t) :=
          Int.floor_mono (mul_le_mul_of_nonneg_left hp.2 hnpos.le)
        refine ⟨div_nonneg (by positivity) hnpos.le, ?_⟩
        rw [div_le_iff₀ hnpos]
        have hle : (Int.floor (((n + 1 : ℕ) : ℝ) * p.1) : ℝ) ≤
            ((n + 1 : ℕ) : ℝ) * t := le_trans (Int.floor_le _)
              (by simpa using mul_le_mul_of_nonneg_left hsIcc.2 hnpos.le)
        nlinarith
      have hq_within : Tendsto (fun n : ℕ => q n p.1) atTop
          (𝓝[Set.Icc (0 : ℝ) t] p.1) :=
        tendsto_nhdsWithin_iff.mpr ⟨hq_tend, hq_mem⟩
      have hcomp := ((hcont p.2).continuousWithinAt hsIcc).tendsto.comp hq_within
      simpa [hp, Function.comp_def] using hcomp
    · simp [hp]
  exact measurable_of_tendsto_metrizable hstep hlim


/-! ## Equating the path supremum to a countable rational supremum -/

private lemma sSup_image_Icc_eq_iSup_rat {g : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hcont : ContinuousOn g (Set.Icc 0 t)) :
    sSup (g '' Set.Icc (0 : ℝ) t) =
      ⨆ q : {q : ℚ // (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ t}, g (q : ℝ) := by
  let Q := {q : ℚ // (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ t}
  let Sreal : Set ℝ := g '' Set.Icc (0 : ℝ) t
  let Srat : Set ℝ := Set.range (fun q : Q => g (q : ℝ))
  have hbdd_real : BddAbove Sreal := IsCompact.bddAbove_image isCompact_Icc hcont
  have hne_real : Sreal.Nonempty := by
    refine ⟨g 0, ⟨0, ⟨le_rfl, le_of_lt ht⟩, rfl⟩⟩
  have hsub : Srat ⊆ Sreal := by
    rintro y ⟨q, rfl⟩
    exact ⟨(q : ℝ), ⟨q.2.1, q.2.2⟩, rfl⟩
  have hbdd_rat : BddAbove Srat := hbdd_real.mono hsub
  have hne_rat : Srat.Nonempty := by
    refine ⟨g 0, ⟨⟨0, ?_, ?_⟩, ?_⟩⟩
    · simp
    · simpa using le_of_lt ht
    · norm_num
  have hle1 : sSup Sreal ≤ sSup Srat := by
    refine csSup_le hne_real ?_
    rintro x ⟨s, hs, rfl⟩
    by_contra hnot
    push Not at hnot
    let a : ℝ := (sSup Srat + g s) / 2
    have ha_lt : a < g s := by dsimp [a]; linarith
    have hsSup_lt : sSup Srat < a := by dsimp [a]; linarith
    have hcwa : ContinuousWithinAt g (Set.Icc (0 : ℝ) t) s :=
      hcont.continuousWithinAt hs
    rw [Metric.continuousWithinAt_iff] at hcwa
    have heps : 0 < (g s - a) / 2 := by linarith
    obtain ⟨δ, hδpos, hδ⟩ := hcwa ((g s - a) / 2) heps
    have hlower_lt_upper : max (0 : ℝ) (s - δ / 2) < min t (s + δ / 2) := by
      refine max_lt ?_ ?_
      · exact lt_min ht (by linarith [hs.1, hδpos])
      · refine lt_min ?_ (by linarith [hδpos])
        linarith [hs.2, hδpos]
    obtain ⟨q, hqlow, hqup⟩ := exists_rat_btwn hlower_lt_upper
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hqlow)
    have hqt : (q : ℝ) ≤ t := le_of_lt (lt_of_lt_of_le hqup (min_le_left _ _))
    have hq_mem : (q : ℝ) ∈ Set.Icc (0 : ℝ) t := ⟨hq0, hqt⟩
    have hdist : dist (q : ℝ) s < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor
      · have : s - δ / 2 < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hqlow
        linarith
      · have : (q : ℝ) < s + δ / 2 := lt_of_lt_of_le hqup (min_le_right _ _)
        linarith
    have hclose : dist (g (q : ℝ)) (g s) < (g s - a) / 2 := hδ hq_mem hdist
    rw [Real.dist_eq, abs_lt] at hclose
    have hgq_gt_a : a < g (q : ℝ) := by linarith [hclose.1]
    have hmem_rat : g (q : ℝ) ∈ Srat := ⟨⟨q, hq0, hqt⟩, rfl⟩
    have hle_sup : g (q : ℝ) ≤ sSup Srat := le_csSup hbdd_rat hmem_rat
    linarith
  have hle2 : sSup Srat ≤ sSup Sreal := by
    refine csSup_le hne_rat ?_
    intro y hy
    exact le_csSup hbdd_real (hsub hy)
  have hEq : sSup Sreal = sSup Srat := le_antisymm hle1 hle2
  have hrange : sSup Srat = ⨆ q : Q, g (q : ℝ) := by
    dsimp [Srat]
    rw [sSup_range]
  exact hEq.trans hrange

lemma pathLogMaximum_eq_iSup_rat_of_continuousOn {N : ℕ}
    {S : ℝ → Config N → Config N} {f : ℝ → Phase → ℝ} {W : Phase → ℝ}
    {ref : PathLossReference} {t : ℝ} {Z0 : Config N}
    (hZ0 : Z0 ∉ collisionSet N) (ht : 0 < t)
    (hcont : ContinuousOn (fun s : ℝ => pathLogReferenceRatio S f W ref s Z0)
      (Set.Icc 0 t)) :
    pathLogMaximum S f W ref t Z0 =
      ⨆ q : {q : ℚ // (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ t},
        pathLogReferenceRatio S f W ref (q : ℝ) Z0 := by
  rw [pathLogMaximum]
  simp [hZ0]
  exact sSup_image_Icc_eq_iSup_rat ht hcont

lemma pathLoss_measurableSet_collisionSet (N : ℕ) :
    MeasurableSet (collisionSet N) := by
  have hpos : ∀ i : Fin N, Continuous (fun Z : Config N => position (Z i)) := by
    intro i
    exact (ContinuousLinearMap.fst ℝ Pos Pos).continuous.comp (continuous_apply i)
  have hset : collisionSet N = ⋃ i, ⋃ j, ⋃ (_ : i ≠ j),
      {Z : Config N | position (Z i) = position (Z j)} := by
    ext Z
    simp [collisionSet]
  rw [hset]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
    MeasurableSet.iUnion fun _ => (isClosed_eq (hpos i) (hpos j)).measurableSet

lemma initialProductLaw_collisionSet_eq_zero_of_profile {T : ℝ}
    {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f) (N : ℕ) :
    initialProductLaw (f 0) N (collisionSet N) = 0 := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := by
    refine ⟨le_rfl, ?_⟩
    linarith [hbase.hT]
  have hfin : Measurable (f 0) := hbase.measurable_of_mem h0
  rw [initialProductLaw_eq_withDensity hfin,
    withDensity_apply _ (pathLoss_measurableSet_collisionSet N)]
  rw [Measure.restrict_zero_set (volume_collisionSet_eq_zero N), lintegral_zero_measure]


/-! ## Measurability of the path maximum -/

lemma measurable_pathLogRatSup {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) {W : Phase → ℝ} (hWcont : Continuous W)
    {N : ℕ} {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {ref : PathLossReference} {t : ℝ} (htT : t ≤ T) :
    Measurable (fun Z0 : Config N =>
      ⨆ q : {q : ℚ // (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ t},
        pathLogReferenceRatio S f W ref (q : ℝ) Z0) := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := by
    refine ⟨le_rfl, ?_⟩
    linarith [hbase.hT]
  have hfin : Measurable (f 0) := hbase.measurable_of_mem h0
  refine Measurable.iSup fun q : {q : ℚ // (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ t} => ?_
  have hqmem : (q : ℝ) ∈ profileTimeInterval T := by
    refine ⟨q.2.1, ?_⟩
    have hqT : (q : ℝ) ≤ T := le_trans q.2.2 htT
    linarith
  have hfq : Measurable (f (q : ℝ)) := hbase.measurable_of_mem hqmem
  have hqmeas : Measurable (referenceOneParticleDensity f W N ref (q : ℝ)) :=
    measurable_referenceOneParticleDensity hfq hWcont
  exact measurable_pathLogReferenceRatio hS hfin hqmeas

lemma measurable_pathLogMaximum_of_profile {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) {W : Phase → ℝ} (hWcont : Continuous W)
    (hWnn : ∀ z : Phase, 0 ≤ W z) {N : ℕ} (hN : 2 ≤ N)
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {ref : PathLossReference} {t : ℝ} (ht0 : 0 < t) (htT : t ≤ T) :
    Measurable (fun Z0 : Config N => pathLogMaximum S f W ref t Z0) := by
  classical
  let ratSup : Config N → ℝ := fun Z0 =>
    ⨆ q : {q : ℚ // (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ t},
      pathLogReferenceRatio S f W ref (q : ℝ) Z0
  have hrat_meas : Measurable ratSup :=
    measurable_pathLogRatSup hbase hWcont hS htT
  let G : Config N → ℝ := fun Z0 =>
    if Z0 ∈ collisionSet N then 0 else ratSup Z0
  have hG_meas : Measurable G := by
    refine Measurable.ite (pathLoss_measurableSet_collisionSet N) measurable_const hrat_meas
  have hEq : (fun Z0 : Config N => pathLogMaximum S f W ref t Z0) = G := by
    funext Z0
    by_cases hZ : Z0 ∈ collisionSet N
    · simp [pathLogMaximum, G, hZ]
    · have hfree : IsCollisionFree Z0 :=
        (isCollisionFree_iff_not_mem_collisionSet Z0).mpr hZ
      have hcont : ContinuousOn (fun s : ℝ => pathLogReferenceRatio S f W ref s Z0)
          (profileTimeInterval T) :=
        continuousOn_pathLogReferenceRatio_of_profile hbase hWcont hWnn hN hS hfree
      have hsub : Set.Icc (0 : ℝ) t ⊆ profileTimeInterval T := by
        intro s hs
        refine ⟨hs.1, ?_⟩
        linarith [hs.2, htT]
      have heq := pathLogMaximum_eq_iSup_rat_of_continuousOn hZ ht0 (hcont.mono hsub)
      simp [G, ratSup, hZ, heq]
  rw [hEq]
  exact hG_meas


/-! ## Behaviour of the extended right sides at `λ = ∞` -/

@[simp] lemma pathLossTVLower_top (a : ℝ) : pathLossTVLower a ⊤ = 1 := rfl

@[simp] lemma pathLossPathMaxLower_top (a u : ℝ) :
    pathLossPathMaxLower a u ⊤ = 1 := rfl

lemma tendsto_pathLossA_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun L : ℝ => pathLossA a L) atTop atTop := by
  unfold pathLossA
  exact Filter.Tendsto.const_mul_atTop ha Real.tendsto_sqrt_atTop

lemma tendsto_pathLossTVLower_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun L : ℝ => pathLossTVLower a (L : WithTop ℝ)) atTop (𝓝 1) := by
  change Tendsto (fun L : ℝ =>
    2 * standardNormalCDF (pathLossA a L) - 1) atTop (𝓝 1)
  have hA : Tendsto (fun L : ℝ => pathLossA a L) atTop atTop :=
    tendsto_pathLossA_atTop ha
  have hPhi : Tendsto (fun L : ℝ => standardNormalCDF (pathLossA a L)) atTop (𝓝 1) :=
    tendsto_standardNormalCDF_atTop.comp hA
  have hlim : Tendsto (fun L : ℝ =>
      2 * standardNormalCDF (pathLossA a L) - 1) atTop (𝓝 (2 * 1 - 1)) :=
    (hPhi.const_mul 2).sub_const 1
  convert hlim using 1
  norm_num

lemma tendsto_pathLossPathMaxLower_atTop {a u : ℝ} (ha : 0 < a) (hu : 0 ≤ u) :
    Tendsto (fun L : ℝ => pathLossPathMaxLower a u (L : WithTop ℝ)) atTop (𝓝 1) := by
  change Tendsto (fun L : ℝ =>
      standardNormalCDF (pathLossA a L - u / (2 * pathLossA a L)) -
        Real.exp u * standardNormalCDF (-pathLossA a L - u / (2 * pathLossA a L)))
    atTop (𝓝 1)
  have hA : Tendsto (fun L : ℝ => pathLossA a L) atTop atTop :=
    tendsto_pathLossA_atTop ha
  have h2A : Tendsto (fun L : ℝ => 2 * pathLossA a L) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) hA
  have hsmall : Tendsto (fun L : ℝ => u / (2 * pathLossA a L)) atTop (𝓝 0) :=
    Filter.Tendsto.div_atTop tendsto_const_nhds h2A
  have hnegsmall : Tendsto (fun L : ℝ => -(u / (2 * pathLossA a L))) atTop (𝓝 0) := by
    simpa using hsmall.neg
  have hArg1 : Tendsto (fun L : ℝ =>
      pathLossA a L - u / (2 * pathLossA a L)) atTop atTop := by
    have h := hA.atTop_add hnegsmall
    convert h using 1
  have hArg2 : Tendsto (fun L : ℝ =>
      -pathLossA a L - u / (2 * pathLossA a L)) atTop atBot := by
    rw [Filter.tendsto_atBot]
    intro b
    have hAevent : ∀ᶠ L : ℝ in atTop, max 1 (-b) ≤ pathLossA a L :=
      (Filter.tendsto_atTop.mp hA) (max 1 (-b))
    filter_upwards [hAevent] with L hAL
    have hApos : 0 < pathLossA a L := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hAL)
    have hAle : -pathLossA a L ≤ b := by
      have : -b ≤ pathLossA a L := le_trans (le_max_right _ _) hAL
      linarith
    have hterm_nonneg : 0 ≤ u / (2 * pathLossA a L) :=
      div_nonneg hu (by positivity)
    linarith
  have hPhi1 : Tendsto (fun L : ℝ =>
      standardNormalCDF (pathLossA a L - u / (2 * pathLossA a L))) atTop (𝓝 1) :=
    tendsto_standardNormalCDF_atTop.comp hArg1
  have hPhi2 : Tendsto (fun L : ℝ =>
      standardNormalCDF (-pathLossA a L - u / (2 * pathLossA a L))) atTop (𝓝 0) :=
    tendsto_standardNormalCDF_atBot.comp hArg2
  have hlim : Tendsto (fun L : ℝ =>
      standardNormalCDF (pathLossA a L - u / (2 * pathLossA a L)) -
        Real.exp u * standardNormalCDF (-pathLossA a L - u / (2 * pathLossA a L)))
      atTop (𝓝 (1 - Real.exp u * 0)) :=
    hPhi1.sub (hPhi2.const_mul (Real.exp u))
  simpa using hlim


/-! ## The finite-`λ` and liminf conclusions of `theo:pathloss` -/

/-- The finite-time bound `eq:pathloss` of TeX 2297–2300 for one reference
law: for all `N ≥ 2` and all small positive times `0 < t ≤ tStar`,
`P{V_N(t) < c t log N} ≤ C exp(-(c t log N))`.

The probability is that of the initial product law `G_0 = f_0^{⊗ N}` (under
which `Z(0) ~ G_0` and `Z(s) = S_s Z(0)`); `N = 0, 1` are deliberately outside
the range, as in the theorem. -/
def PathLossFiniteBound (f : ℝ → Phase → ℝ) (W : Phase → ℝ)
    (ref : PathLossReference)
    (S : (N : ℕ) → ℝ → Config N → Config N) (c C tStar : ℝ) : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ t : ℝ, 0 < t → t ≤ tStar →
    (initialProductLaw (f 0) N).real
        {Z0 : Config N |
          pathVN (S N) f W ref t Z0 < c * t * Real.log (N : ℝ)} ≤
      C * Real.exp (-(c * t * Real.log (N : ℝ)))

/-- The first liminf lower bound of TeX 2304–2306, uniformly over the two
finite/infinite values of `λ` encoded by `WithTop ℝ`, for one reference law.
The right side is `pathLossTVLower a λ`, equal to the paper's
`2 Φ(a√λ) - 1` for finite `λ > 0` and `1` for `λ = ∞`. -/
def PathLossLiminfTV (f : ℝ → Phase → ℝ) (W : Phase → ℝ)
    (ref : PathLossReference)
    (S : (N : ℕ) → ℝ → Config N → Config N) (a γ : ℝ) : Prop :=
  ∀ (tSeq : ℕ → ℝ) (lam : WithTop ℝ), 0 < lam →
    (∀ N : ℕ, 0 < tSeq N) →
    Tendsto tSeq atTop (𝓝 0) →
    Tendsto (fun N : ℕ => ((tSeq N * Real.log (N : ℝ) : ℝ) : WithTop ℝ))
      atTop (𝓝 lam) →
    pathLossTVLower a lam ≤
      Filter.liminf (fun N : ℕ =>
        tvDistPaper (particleLaw (S N) (f 0) (tSeq N))
            (referenceLaw f W N ref (tSeq N)) +
          (initialProductLaw (f 0) N).real
            {Z0 : Config N |
              γ * Real.log (N : ℝ) <
                pathVN (S N) f W ref (tSeq N) Z0}) atTop

/-- The second liminf lower bound of TeX 2307–2310, uniformly over
`λ ∈ (0, ∞]`, for one reference law.  The right side is
`pathLossPathMaxLower a u λ`, the paper's normal-tail difference for finite
`λ`, set to `1` at `λ = ∞`. -/
def PathLossLiminfPathMax (f : ℝ → Phase → ℝ) (W : Phase → ℝ)
    (ref : PathLossReference)
    (S : (N : ℕ) → ℝ → Config N → Config N) (a : ℝ) : Prop :=
  ∀ (tSeq : ℕ → ℝ) (lam : WithTop ℝ), 0 < lam →
    (∀ N : ℕ, 0 < tSeq N) →
    Tendsto tSeq atTop (𝓝 0) →
    Tendsto (fun N : ℕ => ((tSeq N * Real.log (N : ℝ) : ℝ) : WithTop ℝ))
      atTop (𝓝 lam) →
    ∀ u : ℝ, 0 ≤ u →
      pathLossPathMaxLower a u lam ≤
        Filter.liminf (fun N : ℕ =>
          (initialProductLaw (f 0) N).real
            {Z0 : Config N |
              u < pathLogMaximum (S N) f W ref (tSeq N) Z0}) atTop

/-- **Open headline node B12 (Gaussian reference law).**
Theorem 12 (`theo:pathloss`) of `Coulomb-subcritical-rev1.tex`,
TeX 2294–2313, for the reference law `Q_s = G_s = f_s^{⊗ N}`.

The constants `a, c, C, γ, t_*` are positive and depend only on the profile
`PathLossProfile T f` (TeX 2274–2276: positivity, bounded Lipschitz
field/score, and rapid uniform decay of `f_s` through derivative order 2; no
all-order Schwartz hypothesis; `BaseProfile.toPathLossProfile` shows that
`BaseProfile` is a special case).  They are chosen before the flow family
`S`.  The condition
`t_* ≤ T` is harmless (the existence assertion is unchanged by replacing
`t_*` with `min t_* T`, since `T > 0`).  The finite-time bound is
`PathLossFiniteBound`, and both liminf lower bounds are
`PathLossLiminfTV` and `PathLossLiminfPathMax`, with the right sides extended
to `1` at `λ = ∞`.  The analytic proof (quadratic-form Gaussian tails,
replacement argument, triangular CLT) is deferred to Phase 3; no paper-proved
hypothesis is added as a headline assumption. -/
theorem theorem_pathloss_gaussian {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) :
    ∃ a c C γ tStar : ℝ,
      0 < a ∧ 0 < c ∧ 0 < C ∧ 0 < γ ∧ 0 < tStar ∧ tStar ≤ T ∧
      ∀ (S : (N : ℕ) → ℝ → Config N → Config N),
        (∀ N : ℕ, IsRieszParticleFlow 2 (S N)) →
          PathLossFiniteBound f (fun _ => 0) .gaussian S c C tStar ∧
          PathLossLiminfTV f (fun _ => 0) .gaussian S a γ ∧
          PathLossLiminfPathMax f (fun _ => 0) .gaussian S a := by
  sorry

/-- **Open headline node B12 (mixture reference law).**
Theorem 12 (`theo:pathloss`) of `Coulomb-subcritical-rev1.tex`,
TeX 2294–2313, for the mixture reference law
`Q_s = ((1 - N⁻¹) f_s + N⁻¹ W)^{⊗ N}` of TeX 2279–2281.

For every marginal bound `M > 0`, the constants `a, c, C, γ, t_*` are chosen
before `W` and depend only on the profile `PathLossProfile T f` (finite-order
C² rapid decay, TeX 2274–2276; `BaseProfile` is a special case) and on
`M`; `W`
enters only through `IsReferenceMixtureDensity W M` (continuous probability
density with spatial marginal bounded by `M`).  The condition `t_* ≤ T` is
again harmless. -/
theorem theorem_pathloss_mixture {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) :
    ∀ M : ℝ, 0 < M →
      ∃ a c C γ tStar : ℝ,
        0 < a ∧ 0 < c ∧ 0 < C ∧ 0 < γ ∧ 0 < tStar ∧ tStar ≤ T ∧
        ∀ (W : Phase → ℝ), IsReferenceMixtureDensity W M →
          ∀ (S : (N : ℕ) → ℝ → Config N → Config N),
            (∀ N : ℕ, IsRieszParticleFlow 2 (S N)) →
              PathLossFiniteBound f W .mixture S c C tStar ∧
              PathLossLiminfTV f W .mixture S a γ ∧
              PathLossLiminfPathMax f W .mixture S a := by
  sorry


/-- `theorem_pathloss` packages the two reference-law cases of
Theorem 12 (`theo:pathloss`, TeX 2294–2313); it is the planned headline
declaration of `Loss/PathLoss.lean`.  It is a direct consequence of the two
explicit open nodes `theorem_pathloss_gaussian` and
`theorem_pathloss_mixture` and carries the same `sorryAx` until Phase 3. -/
theorem theorem_pathloss {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) :
    (∃ a c C γ tStar : ℝ,
      0 < a ∧ 0 < c ∧ 0 < C ∧ 0 < γ ∧ 0 < tStar ∧ tStar ≤ T ∧
      ∀ (S : (N : ℕ) → ℝ → Config N → Config N),
        (∀ N : ℕ, IsRieszParticleFlow 2 (S N)) →
          PathLossFiniteBound f (fun _ => 0) .gaussian S c C tStar ∧
          PathLossLiminfTV f (fun _ => 0) .gaussian S a γ ∧
          PathLossLiminfPathMax f (fun _ => 0) .gaussian S a) ∧
    (∀ M : ℝ, 0 < M →
      ∃ a c C γ tStar : ℝ,
        0 < a ∧ 0 < c ∧ 0 < C ∧ 0 < γ ∧ 0 < tStar ∧ tStar ≤ T ∧
        ∀ (W : Phase → ℝ), IsReferenceMixtureDensity W M →
          ∀ (S : (N : ℕ) → ℝ → Config N → Config N),
            (∀ N : ℕ, IsRieszParticleFlow 2 (S N)) →
              PathLossFiniteBound f W .mixture S c C tStar ∧
              PathLossLiminfTV f W .mixture S a γ ∧
              PathLossLiminfPathMax f W .mixture S a) :=
  ⟨theorem_pathloss_gaussian hbase, theorem_pathloss_mixture hbase⟩

/-- The infinite-`λ` case of the first and second liminf bounds for the
Gaussian reference law: when `t_N → 0` and `t_N log N → ∞`, both right sides
of TeX 2304–2312 are equal to `1`. -/
theorem pathLoss_infiniteLambda_gaussian {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) :
    ∃ a c C γ tStar : ℝ,
      0 < a ∧ 0 < c ∧ 0 < C ∧ 0 < γ ∧ 0 < tStar ∧ tStar ≤ T ∧
      ∀ (S : (N : ℕ) → ℝ → Config N → Config N),
        (∀ N : ℕ, IsRieszParticleFlow 2 (S N)) →
        ∀ (tSeq : ℕ → ℝ), (∀ N : ℕ, 0 < tSeq N) →
          Tendsto tSeq atTop (𝓝 0) →
          Tendsto (fun N : ℕ => tSeq N * Real.log (N : ℝ)) atTop atTop →
          (1 ≤ Filter.liminf (fun N : ℕ =>
              tvDistPaper (particleLaw (S N) (f 0) (tSeq N))
                  (referenceLaw f (fun _ => 0) N .gaussian (tSeq N)) +
                (initialProductLaw (f 0) N).real
                  {Z0 : Config N |
                    γ * Real.log (N : ℝ) <
                      pathVN (S N) f (fun _ => 0) .gaussian (tSeq N) Z0}) atTop) ∧
          (∀ u : ℝ, 0 ≤ u →
            1 ≤ Filter.liminf (fun N : ℕ =>
              (initialProductLaw (f 0) N).real
                {Z0 : Config N |
                  u < pathLogMaximum (S N) f (fun _ => 0) .gaussian
                    (tSeq N) Z0}) atTop) := by
  obtain ⟨a, c, C, γ, tStar, ha, hc, hC, hγ, htStar, htT, h⟩ :=
    theorem_pathloss_gaussian hbase
  refine ⟨a, c, C, γ, tStar, ha, hc, hC, hγ, htStar, htT, ?_⟩
  intro S hS tSeq htpos ht0 htinf
  have hcoe : Tendsto (fun N : ℕ =>
      ((tSeq N * Real.log (N : ℝ) : ℝ) : WithTop ℝ))
      atTop (𝓝 (⊤ : WithTop ℝ)) :=
    (WithTop.tendsto_coe_atTop (ι := ℝ)).comp htinf
  have htop : (0 : WithTop ℝ) < ⊤ := by simp
  have hlim := h S hS
  constructor
  · have hTV := hlim.2.1 tSeq ⊤ htop htpos ht0 hcoe
    simpa using hTV
  · intro u hu
    have hmax := hlim.2.2 tSeq ⊤ htop htpos ht0 hcoe u hu
    simpa using hmax

/-- The infinite-`λ` case of the two liminf bounds for the mixture reference
law. -/
theorem pathLoss_infiniteLambda_mixture {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) :
    ∀ M : ℝ, 0 < M →
      ∃ a c C γ tStar : ℝ,
        0 < a ∧ 0 < c ∧ 0 < C ∧ 0 < γ ∧ 0 < tStar ∧ tStar ≤ T ∧
        ∀ (W : Phase → ℝ), IsReferenceMixtureDensity W M →
          ∀ (S : (N : ℕ) → ℝ → Config N → Config N),
            (∀ N : ℕ, IsRieszParticleFlow 2 (S N)) →
            ∀ (tSeq : ℕ → ℝ), (∀ N : ℕ, 0 < tSeq N) →
              Tendsto tSeq atTop (𝓝 0) →
              Tendsto (fun N : ℕ => tSeq N * Real.log (N : ℝ)) atTop atTop →
              (1 ≤ Filter.liminf (fun N : ℕ =>
                  tvDistPaper (particleLaw (S N) (f 0) (tSeq N))
                      (referenceLaw f W N .mixture (tSeq N)) +
                    (initialProductLaw (f 0) N).real
                      {Z0 : Config N |
                        γ * Real.log (N : ℝ) <
                          pathVN (S N) f W .mixture (tSeq N) Z0}) atTop) ∧
              (∀ u : ℝ, 0 ≤ u →
                1 ≤ Filter.liminf (fun N : ℕ =>
                  (initialProductLaw (f 0) N).real
                    {Z0 : Config N |
                      u < pathLogMaximum (S N) f W .mixture (tSeq N) Z0}) atTop) := by
  intro M hM
  obtain ⟨a, c, C, γ, tStar, ha, hc, hC, hγ, htStar, htT, h⟩ :=
    theorem_pathloss_mixture hbase M hM
  refine ⟨a, c, C, γ, tStar, ha, hc, hC, hγ, htStar, htT, ?_⟩
  intro W hW S hS tSeq htpos ht0 htinf
  have hcoe : Tendsto (fun N : ℕ =>
      ((tSeq N * Real.log (N : ℝ) : ℝ) : WithTop ℝ))
      atTop (𝓝 (⊤ : WithTop ℝ)) :=
    (WithTop.tendsto_coe_atTop (ι := ℝ)).comp htinf
  have htop : (0 : WithTop ℝ) < ⊤ := by simp
  have hlim := h W hW S hS
  constructor
  · have hTV := hlim.2.1 tSeq ⊤ htop htpos ht0 hcoe
    simpa using hTV
  · intro u hu
    have hmax := hlim.2.2 tSeq ⊤ htop htpos ht0 hcoe u hu
    simpa using hmax


/-! ## Gaussian quadratic-tail interface (TeX 2383–2386) -/

/-- **Open analytic interface (Gaussian quadratic exponential moment).**
For a standard normal variable `ξ`, the bound
`E exp(b (ξ² - 1)) ≤ exp(2 b²)` for `|b| ≤ 1/4` is the Gaussian tail input
used at TeX 2383–2386 in the proof of `eq:quadraticloss`.  The explicit
constant `2` is valid (the exact moment is `exp(-b) (1 - 2b)^{-1/2}` for
`b < 1/2`, and `-b - (1/2) log (1 - 2b) ≤ 2 b²` for `|b| ≤ 1/4`). -/
theorem gaussian_quadratic_mgf_bound (b : ℝ) (hb : |b| ≤ 1 / 4) :
    (∫ x : ℝ, Real.exp (b * (x ^ 2 - 1)) ∂(gaussianReal 0 1)) ≤
      Real.exp (2 * b ^ 2) :=
  Proofs.gaussian_quadratic_mgf_bound_proof b hb


/-! ## Almost-everywhere integrability and zero-particle / zero-time checks -/

lemma ae_integrableOn_pathReferenceRatio_sq_of_profile {T : ℝ}
    {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f) {W : Phase → ℝ}
    (hWcont : Continuous W) (hWnn : ∀ z : Phase, 0 ≤ W z)
    {N : ℕ} (hN : 2 ≤ N) {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow 2 S) {ref : PathLossReference} {t : ℝ} (htT : t ≤ T) :
    ∀ᵐ Z0 ∂(initialProductLaw (f 0) N),
      IntegrableOn (fun s : ℝ => (pathReferenceRatio S f W ref s Z0) ^ 2)
        (Set.Ioc 0 t) := by
  filter_upwards [compl_mem_ae_iff.2
    (initialProductLaw_collisionSet_eq_zero_of_profile hbase N)] with Z0 hZ
  have hfree : IsCollisionFree Z0 :=
    (isCollisionFree_iff_not_mem_collisionSet Z0).mpr hZ
  exact integrableOn_pathReferenceRatio_sq
    (continuousOn_pathReferenceRatio_of_profile hbase hWcont hWnn hN hS hfree) htT

@[simp] lemma pathReferenceRatio_zero_particles (S : ℝ → Config 0 → Config 0)
    (f : ℝ → Phase → ℝ) (W : Phase → ℝ) (ref : PathLossReference)
    (s : ℝ) (Z0 : Config 0) :
    pathReferenceRatio S f W ref s Z0 = 1 := by
  simp [pathReferenceRatio]

lemma pathVN_eq_zero_of_nonpos {N : ℕ} (S : ℝ → Config N → Config N)
    (f : ℝ → Phase → ℝ) (W : Phase → ℝ) (ref : PathLossReference)
    {t : ℝ} (ht : t ≤ 0) (Z0 : Config N) :
    pathVN S f W ref t Z0 = 0 := by
  classical
  unfold pathVN
  by_cases hZ : Z0 ∈ collisionSet N
  · simp [hZ]
  · have hempty : Set.Ioc (0 : ℝ) t = ∅ := by
      ext s
      simp only [Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2⟩
      linarith
    simp [hZ, hempty]

@[simp] lemma pathVN_zero_time {N : ℕ} (S : ℝ → Config N → Config N)
    (f : ℝ → Phase → ℝ) (W : Phase → ℝ) (ref : PathLossReference)
    (Z0 : Config N) :
    pathVN S f W ref 0 Z0 = 0 :=
  pathVN_eq_zero_of_nonpos S f W ref le_rfl Z0

/-- Measurability of the time-average functional `V_N(t)` under the
finite-order profile assumptions and a Riesz particle flow, for positive
`t ≤ T`.  This is proved from the collision-free continuity of `s ↦ R_s`
and fixed-time measurability via the Carathéodory floor-step lemma; no
additional joint-measurability hypothesis is needed. -/
lemma measurable_pathVN_of_profile {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) {W : Phase → ℝ} (hWcont : Continuous W)
    (hWnn : ∀ z : Phase, 0 ≤ W z) {N : ℕ} (hN : 2 ≤ N)
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {ref : PathLossReference} {t : ℝ} (htT : t ≤ T) :
    Measurable (fun Z0 : Config N => pathVN S f W ref t Z0) := by
  classical
  by_cases ht0 : 0 ≤ t
  · let F : ℝ → Config N → ℝ := fun s Z0 =>
      if Z0 ∈ collisionSet N then 0 else (pathReferenceRatio S f W ref s Z0) ^ 2
    have h0mem : (0 : ℝ) ∈ profileTimeInterval T := by
      refine ⟨le_rfl, ?_⟩
      linarith [hbase.hT]
    have hfin : Measurable (f 0) := hbase.measurable_of_mem h0mem
    have hFmeas : ∀ s ∈ Set.Icc (0 : ℝ) t, Measurable (F s) := by
      intro s hs
      have hsprof : s ∈ profileTimeInterval T := by
        refine ⟨hs.1, ?_⟩
        linarith [hs.2, htT, hbase.hT]
      have hfmeas : Measurable (f s) := hbase.measurable_of_mem hsprof
      have hqmeas : Measurable (referenceOneParticleDensity f W N ref s) :=
        measurable_referenceOneParticleDensity hfmeas hWcont
      have hratio : Measurable (fun Z0 => pathReferenceRatio S f W ref s Z0) :=
        measurable_pathReferenceRatio hS hfin hqmeas
      exact Measurable.ite (pathLoss_measurableSet_collisionSet N)
        measurable_const (hratio.pow measurable_const)
    have hFcont : ∀ Z0 : Config N,
        ContinuousOn (fun s : ℝ => F s Z0) (Set.Icc 0 t) := by
      intro Z0
      by_cases hZ : Z0 ∈ collisionSet N
      · have hconst : (fun s : ℝ => F s Z0) = fun _ => 0 := by
          funext s
          simp [F, hZ]
        rw [hconst]
        exact continuousOn_const
      · have hfree : IsCollisionFree Z0 :=
          (isCollisionFree_iff_not_mem_collisionSet Z0).mpr hZ
        have hcont := continuousOn_pathReferenceRatio_of_profile (ref := ref)
          hbase hWcont hWnn hN hS hfree
        have hsub : Set.Icc (0 : ℝ) t ⊆ profileTimeInterval T := by
          intro s hs
          refine ⟨hs.1, ?_⟩
          linarith [hs.2, htT, hbase.hT]
        have hFeq : (fun s : ℝ => F s Z0) =
            fun s : ℝ => (pathReferenceRatio S f W ref s Z0) ^ 2 := by
          funext s
          simp [F, hZ]
        rw [hFeq]
        exact (hcont.mono hsub).pow 2
    have hjoint : Measurable (fun p : ℝ × Config N =>
        if p.1 ∈ Set.Ioc (0 : ℝ) t then F p.1 p.2 else 0) :=
      measurable_modified_Ioc_of_continuousOn F ht0 hFmeas hFcont
    have hjoint_strong : StronglyMeasurable (fun p : ℝ × Config N =>
        if p.1 ∈ Set.Ioc (0 : ℝ) t then F p.1 p.2 else 0) :=
      hjoint.stronglyMeasurable
    have hInt_meas : Measurable (fun Z0 : Config N =>
        ∫ s : ℝ, (if s ∈ Set.Ioc (0 : ℝ) t then F s Z0 else 0) ∂
          (volume.restrict (Set.Ioc (0 : ℝ) t))) := by
      have hstrong := StronglyMeasurable.integral_prod_left'
        (μ := volume.restrict (Set.Ioc (0 : ℝ) t)) hjoint_strong
      exact hstrong.measurable
    have hpath_eq : (fun Z0 : Config N => pathVN S f W ref t Z0) =
        fun Z0 : Config N => (1 / 2 : ℝ) * Real.log ((1 / t) *
          (∫ s : ℝ, (if s ∈ Set.Ioc (0 : ℝ) t then F s Z0 else 0) ∂
            (volume.restrict (Set.Ioc (0 : ℝ) t)))) := by
      funext Z0
      by_cases hZ : Z0 ∈ collisionSet N
      · have hzero : (∫ s : ℝ,
            (if s ∈ Set.Ioc (0 : ℝ) t then F s Z0 else 0) ∂
              (volume.restrict (Set.Ioc (0 : ℝ) t))) = 0 := by
          have hconst : (fun s : ℝ =>
              (if s ∈ Set.Ioc (0 : ℝ) t then F s Z0 else 0)) = fun _ => 0 := by
            funext s
            by_cases hs : s ∈ Set.Ioc (0 : ℝ) t <;> simp [F, hZ, hs]
          rw [hconst]
          simp
        have hL : pathVN S f W ref t Z0 = 0 := by
          unfold pathVN
          simp [hZ]
        rw [hL, hzero]
        simp
      · have hL : pathVN S f W ref t Z0 =
            (1 / 2 : ℝ) * Real.log ((1 / t) *
              (∫ s in Set.Ioc (0 : ℝ) t,
                (pathReferenceRatio S f W ref s Z0) ^ 2 ∂(volume : Measure ℝ))) := by
          unfold pathVN
          simp [hZ]
        have hI : (∫ s : ℝ,
            (if s ∈ Set.Ioc (0 : ℝ) t then F s Z0 else 0) ∂
              (volume.restrict (Set.Ioc (0 : ℝ) t))) =
            ∫ s in Set.Ioc (0 : ℝ) t,
              (pathReferenceRatio S f W ref s Z0) ^ 2 ∂(volume : Measure ℝ) := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          simp [F, hZ, hs]
        rw [hL, hI]
    rw [hpath_eq]
    exact measurable_const.mul (Real.measurable_log.comp
      (measurable_const.mul hInt_meas))
  · have htneg : t ≤ 0 := le_of_lt (lt_of_not_ge ht0)
    have hEq : (fun Z0 : Config N => pathVN S f W ref t Z0) = fun _ => 0 := by
      funext Z0
      exact pathVN_eq_zero_of_nonpos S f W ref htneg Z0
    rw [hEq]
    exact measurable_const

/-! ## `WithTop ℝ` limit bookkeeping for `λ ∈ (0, ∞]` -/

lemma zero_lt_withTop_iff (lam : WithTop ℝ) :
    0 < lam ↔ lam = ⊤ ∨ ∃ L : ℝ, 0 < L ∧ lam = (L : WithTop ℝ) := by
  cases lam with
  | top => simp
  | coe L => simp

lemma tendsto_withTop_coe_iff {u : ℕ → ℝ} {L : ℝ} :
    Tendsto (fun N : ℕ => ((u N : ℝ) : WithTop ℝ)) atTop (𝓝 (L : WithTop ℝ)) ↔
      Tendsto u atTop (𝓝 L) := by
  exact (Topology.IsOpenEmbedding.tendsto_nhds_iff
    (WithTop.isOpenEmbedding_coe (ι := ℝ))).symm

lemma tendsto_withTop_top_iff {u : ℕ → ℝ} :
    Tendsto (fun N : ℕ => ((u N : ℝ) : WithTop ℝ)) atTop (𝓝 (⊤ : WithTop ℝ)) ↔
      Tendsto u atTop atTop := by
  rw [WithTop.tendsto_nhds_top_iff, Filter.tendsto_atTop]
  constructor
  · intro h b
    filter_upwards [h b] with N hN
    have hlt : b < u N := WithTop.coe_lt_coe.mp hN
    linarith
  · intro h i
    filter_upwards [h (i + 1)] with N hN
    have hlt : i < u N := by linarith
    exact WithTop.coe_lt_coe.mpr hlt


lemma pathLogMaximum_zero_time_of_mem {N : ℕ} (S : ℝ → Config N → Config N)
    (f : ℝ → Phase → ℝ) (W : Phase → ℝ) (ref : PathLossReference)
    (Z0 : Config N) (hZ : Z0 ∈ collisionSet N) :
    pathLogMaximum S f W ref 0 Z0 = 0 := by
  unfold pathLogMaximum
  simp [hZ]

lemma pathLogMaximum_zero_time_of_not_mem {N : ℕ} (S : ℝ → Config N → Config N)
    (f : ℝ → Phase → ℝ) (W : Phase → ℝ) (ref : PathLossReference)
    (Z0 : Config N) (hZ : Z0 ∉ collisionSet N) :
    pathLogMaximum S f W ref 0 Z0 = pathLogReferenceRatio S f W ref 0 Z0 := by
  have h : (fun s : ℝ => pathLogReferenceRatio S f W ref s Z0) ''
      Set.Icc (0 : ℝ) 0 = {pathLogReferenceRatio S f W ref 0 Z0} := by
    ext y
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hs0 : s = 0 := by simpa using hs
      subst hs0
      simp
    · intro hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact ⟨0, by simp, rfl⟩
  unfold pathLogMaximum
  simp [hZ, sSup_singleton]


@[simp] lemma pathVN_zero_particles (S : ℝ → Config 0 → Config 0)
    (f : ℝ → Phase → ℝ) (W : Phase → ℝ) (ref : PathLossReference)
    (t : ℝ) (Z0 : Config 0) :
    pathVN S f W ref t Z0 = 0 := by
  classical
  have hnot : Z0 ∉ collisionSet 0 := by
    simp [collisionSet]
  have hratio : ∀ s : ℝ, pathReferenceRatio S f W ref s Z0 = 1 := fun s =>
    pathReferenceRatio_zero_particles S f W ref s Z0
  have hI : (∫ s in Set.Ioc (0 : ℝ) t,
      (pathReferenceRatio S f W ref s Z0) ^ 2 ∂(volume : Measure ℝ)) = max t 0 := by
    simp only [hratio, one_pow]
    rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc, sub_zero]
  unfold pathVN
  simp only [hnot, ite_false, hI]
  by_cases ht : 0 < t
  · have hmax : max t 0 = t := max_eq_left ht.le
    rw [hmax]
    field_simp [ht.ne']
    simp
  · have hmax : max t 0 = 0 := max_eq_right (le_of_not_gt ht)
    rw [hmax]
    simp


lemma spatialMarginal_nonneg {W : Phase → ℝ} {M : ℝ}
    (hW : IsReferenceMixtureDensity W M) (x : Pos) :
    0 ≤ spatialMarginal W x := by
  unfold spatialMarginal
  exact integral_nonneg fun v => hW.nonneg (x, v)


/-! ## Measurable events for the two probabilities in `eq:pathloss` -/

lemma measurableSet_pathVN_lt_of_profile {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) {W : Phase → ℝ} (hWcont : Continuous W)
    (hWnn : ∀ z : Phase, 0 ≤ W z) {N : ℕ} (hN : 2 ≤ N)
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {ref : PathLossReference} {t : ℝ} (htT : t ≤ T) (a : ℝ) :
    MeasurableSet {Z0 : Config N | pathVN S f W ref t Z0 < a} :=
  measurableSet_lt (measurable_pathVN_of_profile hbase hWcont hWnn hN hS htT)
    measurable_const

lemma measurableSet_pathVN_gt_of_profile {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) {W : Phase → ℝ} (hWcont : Continuous W)
    (hWnn : ∀ z : Phase, 0 ≤ W z) {N : ℕ} (hN : 2 ≤ N)
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {ref : PathLossReference} {t : ℝ} (htT : t ≤ T) (a : ℝ) :
    MeasurableSet {Z0 : Config N | a < pathVN S f W ref t Z0} :=
  measurableSet_lt measurable_const
    (measurable_pathVN_of_profile hbase hWcont hWnn hN hS htT)

lemma measurableSet_pathLogMaximum_gt_of_profile {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) {W : Phase → ℝ} (hWcont : Continuous W)
    (hWnn : ∀ z : Phase, 0 ≤ W z) {N : ℕ} (hN : 2 ≤ N)
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {ref : PathLossReference} {t : ℝ} (ht0 : 0 < t) (htT : t ≤ T) (u : ℝ) :
    MeasurableSet {Z0 : Config N | u < pathLogMaximum S f W ref t Z0} :=
  measurableSet_lt measurable_const
    (measurable_pathLogMaximum_of_profile hbase hWcont hWnn hN hS ht0 htT)

/-! ## Mass conservation and reference-law probability at `PathLossProfile` level -/

/-- **(Mass conservation for a finite-order profile).**
Under `PathLossProfile T f` (the finite-order hypotheses of TeX 2274–2276),
the classical Vlasov solution has conserved mass one at every
`t ∈ profileTimeInterval T`.  This is the analytic mass-conservation input
for `Q_t` being a probability law; it is stated at the exact profile level
used by B12 rather than assuming a stronger all-order `BaseProfile`. -/
theorem pathLoss_integral_one {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    (∫ z : Phase, f t z ∂(volume : Measure Phase)) = 1 :=
  ProofsB.pathLoss_integral_one_proof hbase ht

lemma isProbabilityMeasure_oneParticleMeasure_of_pathLossProfile {T : ℝ}
    {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) :
    IsProbabilityMeasure (oneParticleMeasure (f t)) := by
  apply isProbabilityMeasure_oneParticleMeasure
  · exact hbase.classical.integrable t ht
  · intro z
    exact le_of_lt (hbase.positive t ht z)
  · exact pathLoss_integral_one hbase ht

lemma isProbabilityMeasure_referenceLaw_gaussian_of_pathLossProfile {T : ℝ}
    {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) (N : ℕ) :
    IsProbabilityMeasure (referenceLaw f (fun _ => 0) N .gaussian s) := by
  have hfprob : IsProbabilityMeasure (oneParticleMeasure (f s)) :=
    isProbabilityMeasure_oneParticleMeasure_of_pathLossProfile hbase hs
  exact isProbabilityMeasure_referenceLaw
    (isProbabilityMeasure_referenceOneParticleMeasure_gaussian hfprob)

lemma isProbabilityMeasure_referenceLaw_mixture_of_pathLossProfile {T : ℝ}
    {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) {W : Phase → ℝ} {M : ℝ}
    (hW : IsReferenceMixtureDensity W M) (N : ℕ) :
    IsProbabilityMeasure (referenceLaw f W N .mixture s) := by
  have hfprob : IsProbabilityMeasure (oneParticleMeasure (f s)) :=
    isProbabilityMeasure_oneParticleMeasure_of_pathLossProfile hbase hs
  have hfmeas : Measurable (f s) := hbase.measurable_of_mem hs
  have hfnn : ∀ z : Phase, 0 ≤ f s z := fun z =>
    le_of_lt (hbase.positive s hs z)
  exact isProbabilityMeasure_referenceLaw
    (isProbabilityMeasure_referenceOneParticleMeasure_mixture hfprob hfmeas hfnn hW)

/-! ## Field estimates `eq:field` and its truncated `p = 3/2` version -/

/-- A pointwise `C_b^1` bound `|a(z)| + ‖Da(z)‖ ≤ A` for a phase test `a`. -/
def IsCbOneBound (a : Phase → ℝ) (A : ℝ) : Prop :=
  0 ≤ A ∧ ContDiff ℝ 1 a ∧ ∀ z : Phase, |a z| + ‖fderiv ℝ a z‖ ≤ A

/-- A terminal-value backward test solving `∂_t a_t = T_t^* a_t` on the
profile interval.  The uniform `C_b^1` bound is separate from the bound at the
single time used by the field estimates. -/
structure IsBackwardTest (α T : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (a : ℝ → Phase → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ 1 (fun p : ℝ × Phase => a p.1 p.2)
    ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase))
  bounded : ∃ A : ℝ, ∀ t ∈ profileTimeInterval T, IsCbOneBound (a t) A
  equation : ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
    HasDerivWithinAt (fun r => a r z)
      (∫ z', transposedKernel (pulledBackKernel α f Φ t) z z' * a t z'
        ∂(vlasovMeasure f 0))
      (profileTimeInterval T) t

lemma isCbOneBound_zero : IsCbOneBound (fun _ : Phase => (0 : ℝ)) 0 := by
  refine ⟨le_rfl, contDiff_const, ?_⟩
  intro z
  simp

/-- The zero backward test, proving non-vacuity of `IsBackwardTest`. -/
lemma isBackwardTest_zero {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} : IsBackwardTest α T f Φ (fun _ _ => 0) where
  contDiffOn := contDiffOn_const
  bounded := ⟨0, fun _ _ => isCbOneBound_zero⟩
  equation := by
    intro t ht z
    simpa using (hasDerivWithinAt_const (s := profileTimeInterval T) (x := t)
      (c := (0 : ℝ)))

/-- **Open existence node for backward terminal values.**  A terminal `C_b^1`
test can be propagated by `∂_t a_t = T_t^* a_t`, with a uniform constant
multiple of its terminal bound. -/
theorem exists_backwardTest_terminal {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame 2 T f Φ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (φ : Phase → ℝ) (A : ℝ), IsCbOneBound φ A →
        ∀ t₀ ∈ profileTimeInterval T,
          ∃ a : ℝ → Phase → ℝ,
            IsBackwardTest 2 T f Φ a ∧ a t₀ = φ ∧
            ∀ t ∈ profileTimeInterval T, IsCbOneBound (a t) (C * A) := by
  sorry

/-- The `L^p(μ)` norm `(∫ |g|^p dμ)^{1/p}` of a configuration observable. -/
noncomputable def configLpNorm {N : ℕ} (μ : Measure (Config N)) (p : ℝ)
    (g : Config N → ℝ) : ℝ :=
  (∫ Z : Config N, |g Z| ^ p ∂μ) ^ (1 / p)

/-- The space-time transport derivative `D_N` along a Riesz particle flow,
as used in `eq:field` (TeX 647–659) and in the truncated estimate of
TeX 2414–2418.  It is the within-interval derivative of
`t ↦ P(t, S_{t-s} Z)` at `t = s`. -/
noncomputable def pathLossTransportDerivative {N : ℕ} (T : ℝ)
    (S : ℝ → Config N → Config N) (P : ℝ → Config N → ℝ) (s : ℝ)
    (Z : Config N) : ℝ :=
  derivWithin (fun t : ℝ => P t (S (t - s) Z)) (profileTimeInterval T) s

/-- The empirical field observable `X_{N,t}(a_t)` of TeX 181–182 pulled
back along the Vlasov characteristics `Φ_{0,t}`. -/
noncomputable def pathLossFieldObservable {N : ℕ}
    (Φ : ℝ → ℝ → Phase → Phase) (a : ℝ → Phase → ℝ) (t : ℝ)
    (Z : Config N) : ℝ :=
  pulledBackEmpiricalField (backwardCharacteristic Φ) t (a t) Z

/-- The separated-minimum-distance event
`{min_{i ≠ j} |x_i - x_j| ≥ r}` of TeX 2415. -/
def minSeparationAtLeast {N : ℕ} (r : ℝ) (Z : Config N) : Prop :=
  ∀ i j : Fin N, i ≠ j → r ≤ ‖position (Z i) - position (Z j)‖

/-- The collision-truncated empirical field derivative of TeX 2414–2418:
`1_{min_{i≠j}|x_i-x_j| ≥ N^{-3}} D_N X_{N,s}(a_s)`. -/
noncomputable def pathLossTruncatedTransportField {N : ℕ} (T : ℝ)
    (S : ℝ → Config N → Config N) (Φ : ℝ → ℝ → Phase → Phase)
    (a : ℝ → Phase → ℝ) (_m : ℕ) (s : ℝ) (Z : Config N) : ℝ := by
  classical
  exact if minSeparationAtLeast ((N : ℝ) ^ (-(3 : ℝ))) Z then
    pathLossTransportDerivative T S (pathLossFieldObservable Φ a) s Z
  else 0

/-- **Open analytic interface: `eq:field` for `4/3 < p < 3/2`.**
This is the displayed estimate of TeX 655–659:
for all `4/3 < p < 3/2`, the normalized empirical field transport
derivative has `L^p(G_s)` norm bounded by
`C_p N^{2/p - 3/2} ‖a_s‖_{C_b^1}` (with a pointwise `C_b^1` bound `A` on
`a_s` and the backward equation `∂_t a_t = T_t^* a_t` of TeX 647;
integrability of `|D_N X|^p` is part of the conclusion, not an extra
hypothesis).  The constant depends only on `p`, the profile and the
Vlasov frame, and is chosen before `N`, the Newton flow, `s` and the test. -/
theorem pathLoss_eq_field {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame 2 T f Φ) :
    (∀ p : ℝ, 4 / 3 < p → p < 3 / 2 →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (N : ℕ), 1 ≤ N →
        ∀ (S : ℝ → Config N → Config N), IsRieszParticleFlow 2 S →
        ∀ s ∈ Set.Icc (0 : ℝ) T,
        ∀ (a : ℝ → Phase → ℝ), IsBackwardTest 2 T f Φ a →
          ∀ (A : ℝ), IsCbOneBound (a s) A →
          (Integrable (fun Z : Config N =>
              |pathLossTransportDerivative T S (pathLossFieldObservable Φ a) s Z| ^ p)
            (productLaw f s N)) ∧
          configLpNorm (productLaw f s N) p
              (fun Z : Config N =>
                pathLossTransportDerivative T S (pathLossFieldObservable Φ a) s Z)
            ≤ C * (N : ℝ) ^ (2 / p - 3 / 2) * A) := by
  sorry

/-- **Open analytic interface: truncated `eq:field` at `p = 3/2`.**
This is the displayed estimate of TeX 2414–2418:
`‖1_{min_{i≠j}|x_i-x_j| ≥ N^{-3}} D_N X_{N,s}(a_s)‖_{L^{3/2}(Q_s)}
 ≲ m^4 N^{-1/6} (log N)^{2/3}` under `‖a_s‖_{C_b^1} ≲ m^4` and the same
backward-test equation, for either reference law `Q_s` (`ref = .gaussian`
or `.mixture` with `IsReferenceMixtureDensity W M`).  Integrability of the
`3/2`-power is part of the conclusion. -/
theorem pathLoss_eq_field_truncated_p32 {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame 2 T f Φ)
    : ∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ref : PathLossReference) (W : Phase → ℝ),
        (ref = .mixture → IsReferenceMixtureDensity W M) →
        ∀ (N : ℕ), 2 ≤ N →
      ∀ (S : ℝ → Config N → Config N), IsRieszParticleFlow 2 S →
      ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∀ a : ℝ → Phase → ℝ, IsBackwardTest 2 T f Φ a →
        ∀ m : ℕ, 1 ≤ m →
        IsCbOneBound (a s) ((m : ℝ) ^ 4) →
          (Integrable (fun Z : Config N =>
              |pathLossTruncatedTransportField T S Φ a m s Z| ^ (3 / 2 : ℝ))
            (referenceLaw f W N ref s)) ∧
          configLpNorm (referenceLaw f W N ref s) (3 / 2 : ℝ)
              (fun Z : Config N =>
                pathLossTruncatedTransportField T S Φ a m s Z)
            ≤ C * (m : ℝ) ^ 4 * (N : ℝ) ^ (-(1 / 6 : ℝ)) *
                (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) := by
  sorry


/-- The Jensen/average inequality of TeX 2286–2288:
`V_N(t) = (1/2) log((1/t) ∫_0^t R_s² ds) ≤ sup_{0 ≤ s ≤ t} log R_s`.
It is proved from positivity of `R_s` on the collision-free trajectory and
integrability of `R_s²`, both already established. -/
lemma pathVN_le_pathLogMaximum {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) {W : Phase → ℝ} (hWcont : Continuous W)
    (hWnn : ∀ z : Phase, 0 ≤ W z) {N : ℕ} (hN : 2 ≤ N)
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {ref : PathLossReference} {t : ℝ} {Z0 : Config N}
    (ht0 : 0 < t) (htT : t ≤ T) :
    pathVN S f W ref t Z0 ≤ pathLogMaximum S f W ref t Z0 := by
  classical
  by_cases hZ : Z0 ∈ collisionSet N
  · simp [pathVN, pathLogMaximum, hZ]
  · have hfree : IsCollisionFree Z0 :=
      (isCollisionFree_iff_not_mem_collisionSet Z0).mpr hZ
    have h0mem : (0 : ℝ) ∈ profileTimeInterval T := by
      refine ⟨le_rfl, ?_⟩
      linarith [hbase.hT]
    have hsub : Set.Icc (0 : ℝ) t ⊆ profileTimeInterval T := by
      intro s hs
      refine ⟨hs.1, ?_⟩
      linarith [hs.2, htT, hbase.hT]
    have hcont_log := (continuousOn_pathLogReferenceRatio_of_profile (ref := ref)
      hbase hWcont hWnn hN hS hfree).mono hsub
    have hbdd : BddAbove ((fun s : ℝ => pathLogReferenceRatio S f W ref s Z0) ''
        Set.Icc (0 : ℝ) t) :=
      IsCompact.bddAbove_image isCompact_Icc hcont_log
    set M : ℝ := pathLogMaximum S f W ref t Z0 with hMdef
    have hM_eq : M = sSup ((fun s : ℝ => pathLogReferenceRatio S f W ref s Z0) ''
        Set.Icc (0 : ℝ) t) := by
      rw [hMdef]
      simp [pathLogMaximum, hZ]
    have hRpos : ∀ s ∈ Set.Icc (0 : ℝ) t,
        0 < pathReferenceRatio S f W ref s Z0 := by
      intro s hs
      have hsprof : s ∈ profileTimeInterval T := hsub hs
      have hnum : ∀ i : Fin N, 0 < f 0 (Z0 i) := fun i =>
        hbase.positive 0 h0mem (Z0 i)
      have hden : ∀ i : Fin N,
          0 < referenceOneParticleDensity f W N ref s ((S s Z0) i) := by
        intro i
        cases ref with
        | gaussian => exact hbase.positive s hsprof ((S s Z0) i)
        | mixture =>
            exact referenceOneParticleDensity_pos_mixture hN
              (hbase.positive s hsprof) hWnn ((S s Z0) i)
      exact pathReferenceRatio_pos hnum hden
    have hlog_le : ∀ s ∈ Set.Ioc (0 : ℝ) t,
        pathLogReferenceRatio S f W ref s Z0 ≤ M := by
      intro s hs
      have hsIcc : s ∈ Set.Icc (0 : ℝ) t :=
        ⟨le_of_lt hs.1, hs.2⟩
      have hle : pathLogReferenceRatio S f W ref s Z0 ≤
          sSup ((fun s : ℝ => pathLogReferenceRatio S f W ref s Z0) ''
            Set.Icc (0 : ℝ) t) :=
        le_csSup hbdd ⟨s, hsIcc, rfl⟩
      simpa [hM_eq] using hle
    have hpoint : ∀ s ∈ Set.Ioc (0 : ℝ) t,
        (pathReferenceRatio S f W ref s Z0) ^ 2 ≤ Real.exp (2 * M) := by
      intro s hs
      have hsIcc : s ∈ Set.Icc (0 : ℝ) t := ⟨le_of_lt hs.1, hs.2⟩
      have hpos := hRpos s hsIcc
      have hleR : pathReferenceRatio S f W ref s Z0 ≤ Real.exp M :=
        (Real.log_le_iff_le_exp hpos).mp (hlog_le s hs)
      have hsq : (pathReferenceRatio S f W ref s Z0) ^ 2 ≤ (Real.exp M) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt hpos) hleR 2
      have hexp : (Real.exp M) ^ 2 = Real.exp (2 * M) := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      simpa [hexp] using hsq
    have hcontR := continuousOn_pathReferenceRatio_of_profile (ref := ref)
      hbase hWcont hWnn hN hS hfree
    have hintR : IntegrableOn
        (fun s : ℝ => (pathReferenceRatio S f W ref s Z0) ^ 2)
        (Set.Ioc (0 : ℝ) t) :=
      integrableOn_pathReferenceRatio_sq hcontR htT
    have hconstcont : ContinuousOn (fun _ : ℝ => Real.exp (2 * M))
        (Set.Icc (0 : ℝ) t) := continuousOn_const
    have hintC : IntegrableOn (fun _ : ℝ => Real.exp (2 * M))
        (Set.Ioc (0 : ℝ) t) :=
      (hconstcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have hInt_le : (∫ s in Set.Ioc (0 : ℝ) t,
          (pathReferenceRatio S f W ref s Z0) ^ 2 ∂(volume : Measure ℝ)) ≤
        ∫ s in Set.Ioc (0 : ℝ) t, Real.exp (2 * M) ∂(volume : Measure ℝ) :=
      setIntegral_mono_on hintR hintC measurableSet_Ioc hpoint
    have hconstval : (∫ s in Set.Ioc (0 : ℝ) t,
          Real.exp (2 * M) ∂(volume : Measure ℝ)) = t * Real.exp (2 * M) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc, sub_zero,
        max_eq_left ht0.le, mul_comm]
    have hint_pos : 0 < ∫ s in Set.Ioc (0 : ℝ) t,
        (pathReferenceRatio S f W ref s Z0) ^ 2 ∂(volume : Measure ℝ) := by
      have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) t)]
          (fun s : ℝ => (pathReferenceRatio S f W ref s Z0) ^ 2) :=
        Eventually.of_forall fun s => sq_nonneg _
      refine (setIntegral_pos_iff_support_of_nonneg_ae hnonneg hintR).mpr ?_
      have hsupp : Set.Ioc (0 : ℝ) t ⊆
          Function.support (fun s : ℝ => (pathReferenceRatio S f W ref s Z0) ^ 2) := by
        intro s hs
        have hsIcc : s ∈ Set.Icc (0 : ℝ) t := ⟨le_of_lt hs.1, hs.2⟩
        exact pow_ne_zero 2 (ne_of_gt (hRpos s hsIcc))
      have hinter : Function.support (fun s : ℝ =>
            (pathReferenceRatio S f W ref s Z0) ^ 2) ∩ Set.Ioc (0 : ℝ) t =
          Set.Ioc (0 : ℝ) t := Set.inter_eq_right.mpr hsupp
      rw [hinter, Real.volume_Ioc, sub_zero]
      exact ENNReal.ofReal_pos.mpr ht0
    have hInt_le' : (∫ s in Set.Ioc (0 : ℝ) t,
          (pathReferenceRatio S f W ref s Z0) ^ 2 ∂(volume : Measure ℝ)) ≤
        t * Real.exp (2 * M) := by
      rwa [hconstval] at hInt_le
    have havg_pos : 0 < (1 / t) * (∫ s in Set.Ioc (0 : ℝ) t,
        (pathReferenceRatio S f W ref s Z0) ^ 2 ∂(volume : Measure ℝ)) :=
      mul_pos (one_div_pos.mpr ht0) hint_pos
    have havg_le : (1 / t) * (∫ s in Set.Ioc (0 : ℝ) t,
          (pathReferenceRatio S f W ref s Z0) ^ 2 ∂(volume : Measure ℝ)) ≤
        Real.exp (2 * M) := by
      have hmul := mul_le_mul_of_nonneg_left hInt_le'
        (one_div_nonneg.mpr ht0.le)
      have hsimp : (1 / t) * (t * Real.exp (2 * M)) = Real.exp (2 * M) := by
        field_simp [ht0.ne']
      linarith
    have hlogavg : Real.log ((1 / t) * (∫ s in Set.Ioc (0 : ℝ) t,
          (pathReferenceRatio S f W ref s Z0) ^ 2 ∂(volume : Measure ℝ))) ≤
        Real.log (Real.exp (2 * M)) :=
      Real.log_le_log havg_pos havg_le
    rw [Real.log_exp] at hlogavg
    have hV_eq : pathVN S f W ref t Z0 =
        (1 / 2 : ℝ) * Real.log ((1 / t) * (∫ s in Set.Ioc (0 : ℝ) t,
          (pathReferenceRatio S f W ref s Z0) ^ 2 ∂(volume : Measure ℝ))) := by
      unfold pathVN
      simp [hZ]
    rw [hV_eq]
    linarith


lemma eventually_measurableSet_pathVN_gt_of_profile {T : ℝ}
    {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f) {W : Phase → ℝ}
    (hWcont : Continuous W) (hWnn : ∀ z : Phase, 0 ≤ W z)
    {S : (N : ℕ) → ℝ → Config N → Config N}
    (hS : ∀ N : ℕ, IsRieszParticleFlow 2 (S N))
    {ref : PathLossReference} {tSeq : ℕ → ℝ}
    (htend : Tendsto tSeq atTop (𝓝 0)) (a : ℕ → ℝ) :
    ∀ᶠ N : ℕ in atTop, 2 ≤ N ∧
      MeasurableSet {Z0 : Config N |
        a N < pathVN (S N) f W ref (tSeq N) Z0} := by
  have hT : ∀ᶠ N : ℕ in atTop, tSeq N < T :=
    htend.eventually (Iio_mem_nhds hbase.hT)
  have hN2 : ∀ᶠ N : ℕ in atTop, 2 ≤ N :=
    eventually_atTop.2 ⟨2, fun N hN => hN⟩
  filter_upwards [hN2, hT] with N hN hTlt
  exact ⟨hN, measurableSet_pathVN_gt_of_profile hbase hWcont hWnn hN (hS N)
    (le_of_lt hTlt) (a N)⟩

lemma eventually_measurableSet_pathLogMaximum_gt_of_profile {T : ℝ}
    {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f) {W : Phase → ℝ}
    (hWcont : Continuous W) (hWnn : ∀ z : Phase, 0 ≤ W z)
    {S : (N : ℕ) → ℝ → Config N → Config N}
    (hS : ∀ N : ℕ, IsRieszParticleFlow 2 (S N))
    {ref : PathLossReference} {tSeq : ℕ → ℝ} (htpos : ∀ N : ℕ, 0 < tSeq N)
    (htend : Tendsto tSeq atTop (𝓝 0)) (u : ℝ) :
    ∀ᶠ N : ℕ in atTop, 2 ≤ N ∧
      MeasurableSet {Z0 : Config N |
        u < pathLogMaximum (S N) f W ref (tSeq N) Z0} := by
  have hT : ∀ᶠ N : ℕ in atTop, tSeq N < T :=
    htend.eventually (Iio_mem_nhds hbase.hT)
  have hN2 : ∀ᶠ N : ℕ in atTop, 2 ≤ N :=
    eventually_atTop.2 ⟨2, fun N hN => hN⟩
  filter_upwards [hN2, hT] with N hN hTlt
  exact ⟨hN, measurableSet_pathLogMaximum_gt_of_profile hbase hWcont hWnn hN
    (hS N) (htpos N) (le_of_lt hTlt) u⟩

end RieszChaos
