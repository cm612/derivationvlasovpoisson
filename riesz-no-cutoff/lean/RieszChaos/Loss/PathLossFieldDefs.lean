module

public import RieszChaos.Loss.PathLossBackwardDefs
public import RieszChaos.ProofsB.MassPathLoss
public import RieszChaos.Setting.PathLossProfile
public import RieszChaos.Setting.ParticleFlow
public import RieszChaos.Setting.Measures
public import RieszChaos.Setting.Empirical
public import RieszChaos.Setting.Linearised

/-!
# Field-estimate definitions and reference-law support split out of `Loss/PathLoss.lean`

Verbatim copy of the definitions used in the frozen field-estimate statements
`pathLoss_eq_field` and `pathLoss_eq_field_truncated_p32` and the elementary
reference-law support lemmas they use, so proof modules can state the same
types without importing `RieszChaos/Loss/PathLoss.lean`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace RieszChaos

/-! ## reference laws, densities and elementary product-density lemmas -/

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

/-! ## elementary nonneg/integrability and probability of reference laws -/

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

/-! ## one-particle and reference-law probability/measurability support -/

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



/-! ## mass-one and reference-law probability at PathLossProfile -/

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

/-! ## Reference-law density identity and sigma-finiteness -/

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

/-! ## field-estimate observables -/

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


end RieszChaos
