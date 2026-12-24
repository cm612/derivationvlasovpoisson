module

public import RieszChaos.Setting.Prelude
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Laws, densities, marginals and the likelihood

This module formalises the measure-theoretic objects of
`Coulomb-subcritical-rev1.tex`, lines 88–100, together with the
propagation-of-chaos notation of lines 130–138 (the total-variation
convention of line 132 itself is defined in `RieszChaos.Infra.TV`, and the
Gaussian laws of lines 133–138 belong to the Gaussian layer):

* the one-particle density measure `f dz` on `Phase = ℝ³ × ℝ³`
  (TeX 85–93);
* the initial product law `G_0 = f_in^{⊗N}` (TeX 93);
* the time-`t` product law `G_t = f_t^{⊗N}` (TeX 93);
* the pushforward particle law `F_t = (S_t)_# G_0` for an arbitrary
  total `S : ℝ → Config N → Config N` (TeX 94);
* the first-`k` marginal `F_t^{(k)}` using `Fin.castLE` (TeX 94);
* the product density `∏ f_t(z_i)` and the joint density pulled back
  from `S(-t)` (TeX 95–99);
* the exact path log-likelihood
  `Λ_{N,t} = ∑_i (log f_in(z_i(0)) − log f_t(z_i(t)))` (TeX 97–100),
  and its identification with the logarithm of the joint-to-product
  density ratio along a trajectory under explicit pointwise positivity
  and the inverse-flow identity (TeX 95–99).

The constructions `Measure.map`, `Measure.pi` and `Measure.withDensity`
are total: outside their stated domains they carry junk values.  Lemmas
that evaluate or identify these measures therefore carry explicit
measurability hypotheses, and absolute continuity is not added as an
unproved assumption.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace RieszChaos

/-- The one-particle density measure `f dz` on phase space, with density
`f` with respect to Lebesgue measure (TeX 85–93; `f_in dz` of TeX 85–86
is `oneParticleMeasure f_in`).  It is the total `Measure.withDensity`
construction, so negative or non-measurable `f` produces junk values; the
lemmas below expose the needed measurability and nonnegativity. -/
noncomputable def oneParticleMeasure (f : Phase → ℝ) : Measure Phase :=
  volume.withDensity (fun z => ENNReal.ofReal (f z))

/-- Every one-particle density measure is σ-finite (bookkeeping for the
product measure of TeX 93). -/
instance sigmaFinite_oneParticleMeasure (f : Phase → ℝ) : SigmaFinite (oneParticleMeasure f) := by
  unfold oneParticleMeasure
  infer_instance

/-- The `N`-fold product measure `μ^{⊗N}` on `Config N = Fin N → Phase`
(TeX 93: `G_t := f_t^{⊗N}`). -/
noncomputable def productMeasure (μ : Measure Phase) (N : ℕ) : Measure (Config N) :=
  Measure.pi (fun _ : Fin N => μ)

/-- The initial product law `G_0 = f_in^{⊗N}` of `N` independent
particles (TeX 93, with `f_0 = f_in` at TeX 91). -/
noncomputable def initialProductLaw (fin : Phase → ℝ) (N : ℕ) : Measure (Config N) :=
  productMeasure (oneParticleMeasure fin) N

/-- The time-`t` product law `G_t = f_t^{⊗N}` (TeX 93). -/
noncomputable def productLaw (f : ℝ → Phase → ℝ) (t : ℝ) (N : ℕ) : Measure (Config N) :=
  productMeasure (oneParticleMeasure (f t)) N

/-- Pushforward of a configuration law along an arbitrary total map
(TeX 94: `F_t = (S_t)_# G_0`).  No measurability or flow property is
imposed here; `Measure.map` is total and takes a junk value when the map
is not almost everywhere measurable. -/
noncomputable def pushforwardLaw {N : ℕ} (S : Config N → Config N)
    (μ : Measure (Config N)) : Measure (Config N) :=
  μ.map S

/-- The particle law `F_t = (S_t)_# G_0` at time `t` for an arbitrary
total `S : ℝ → Config N → Config N` (TeX 94).  No flow property is used
in the definition; the lemmas below require measurability where
`Measure.map` needs it. -/
noncomputable def particleLaw {N : ℕ} (S : ℝ → Config N → Config N)
    (fin : Phase → ℝ) (t : ℝ) : Measure (Config N) :=
  pushforwardLaw (S t) (initialProductLaw fin N)

/-- The marginal on the first `k` particles of a configuration law
(TeX 94), using `Fin.castLE h` for `h : k ≤ N`. -/
noncomputable def firstKMarginal {N : ℕ} (μ : Measure (Config N))
    (k : ℕ) (h : k ≤ N) : Measure (Config k) :=
  μ.map (fun Z i => Z (Fin.castLE h i))

/-- The first-`k` marginal `F_t^{(k)}` of the particle law (TeX 94). -/
noncomputable def marginalLaw {N : ℕ} (S : ℝ → Config N → Config N)
    (fin : Phase → ℝ) (t : ℝ) (k : ℕ) (h : k ≤ N) : Measure (Config k) :=
  firstKMarginal (particleLaw S fin t) k h

/-- The product density `∏_i f(z_i)` of `N` independent phase points
(TeX 93; at time `t` the density of `G_t = f_t^{⊗N}` is
`productDensity (f t)`).  It is a total real-valued function; positivity
hypotheses appear only in the lemmas. -/
noncomputable def productDensity {N : ℕ} (f : Phase → ℝ) (Z : Config N) : ℝ :=
  ∏ i, f (Z i)

/-- Candidate joint density of the pushforward particle law `F_t` at a
configuration `Z`: the initial product density evaluated at the backward
image `S(-t) Z` (TeX 95–99).  Under volume preservation and the flow
inverse identity `S(-t)(S_t Z) = Z`, this is the density of
`F_t = (S_t)_# G_0`; see `jointDensity_along_trajectory` and
`particleLaw_eq_withDensity_jointDensity`.  For a general total `S` it is
just a real-valued function. -/
noncomputable def jointDensity {N : ℕ} (S : ℝ → Config N → Config N)
    (fin : Phase → ℝ) (t : ℝ) (Z : Config N) : ℝ :=
  ∏ i, fin ((S (-t) Z) i)

/-- The pointwise joint-to-product density ratio `F_t / G_t` at a
configuration `Z` (TeX 98–99). -/
noncomputable def densityRatio {N : ℕ} (S : ℝ → Config N → Config N)
    (f : ℝ → Phase → ℝ) (fin : Phase → ℝ) (t : ℝ) (Z : Config N) : ℝ :=
  jointDensity S fin t Z / productDensity (f t) Z

/-- The logarithm of the joint-to-product density ratio `log(F_t/G_t)`
at a configuration `Z` (TeX 98–99). -/
noncomputable def logDensityRatio {N : ℕ} (S : ℝ → Config N → Config N)
    (f : ℝ → Phase → ℝ) (fin : Phase → ℝ) (t : ℝ) (Z : Config N) : ℝ :=
  Real.log (densityRatio S f fin t Z)

/-- The exact path log-likelihood
`Λ_{N,t} = ∑_i (log f_in(z_i(0)) − log f_t(z_i(t)))` evaluated along
the trajectory `Z(t) = S_t Z(0)` (TeX 97–100). -/
noncomputable def pathLogRatio {N : ℕ} (S : ℝ → Config N → Config N)
    (f : ℝ → Phase → ℝ) (fin : Phase → ℝ) (t : ℝ) (Z0 : Config N) : ℝ :=
  ∑ i : Fin N, (Real.log (fin (Z0 i)) - Real.log (f t ((S t Z0) i)))

/-- Evaluation of the one-particle density measure on a measurable set,
`(f dz)(A) = ∫⁻_A ofReal f` (TeX 88–93). -/
@[simp] lemma oneParticleMeasure_apply {f : Phase → ℝ} {A : Set Phase}
    (hA : MeasurableSet A) :
    oneParticleMeasure f A = ∫⁻ z in A, ENNReal.ofReal (f z) := by
  unfold oneParticleMeasure
  exact withDensity_apply _ hA

/-- The total mass of a one-particle density measure is the Lebesgue
integral of its density (TeX 85–86, 90, 93).  Measurability enters
through Bochner integrability. -/
lemma oneParticleMeasure_univ_of_integral {f : Phase → ℝ}
    (hint : Integrable f) (hnonneg : ∀ z, 0 ≤ f z) :
    oneParticleMeasure f Set.univ = ENNReal.ofReal (∫ z, f z) := by
  rw [oneParticleMeasure_apply MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnonneg)]

/-- An integrable nonnegative density with integral one defines a
probability measure on phase space (TeX 85–86, 90). -/
lemma isProbabilityMeasure_oneParticleMeasure {f : Phase → ℝ}
    (hint : Integrable f) (hnonneg : ∀ z, 0 ≤ f z) (hone : ∫ z, f z = 1) :
    IsProbabilityMeasure (oneParticleMeasure f) := by
  constructor
  rw [oneParticleMeasure_univ_of_integral hint hnonneg, hone, ENNReal.ofReal_one]

/-- Rectangle formula for the initial product law (TeX 93). -/
lemma initialProductLaw_pi {fin : Phase → ℝ} {N : ℕ} (s : Fin N → Set Phase) :
    initialProductLaw fin N (Set.univ.pi s) = ∏ i, oneParticleMeasure fin (s i) := by
  unfold initialProductLaw productMeasure
  exact Measure.pi_pi (fun _ : Fin N => oneParticleMeasure fin) s

/-- Rectangle formula for the time-`t` product law (TeX 93). -/
lemma productLaw_pi (f : ℝ → Phase → ℝ) (t : ℝ) (N : ℕ) (s : Fin N → Set Phase) :
    productLaw f t N (Set.univ.pi s) = ∏ i, oneParticleMeasure (f t) (s i) := by
  unfold productLaw productMeasure
  exact Measure.pi_pi (fun _ : Fin N => oneParticleMeasure (f t)) s

/-- The initial product law is a probability measure as soon as the
one-particle density measure is (TeX 93). -/
lemma isProbabilityMeasure_initialProductLaw {fin : Phase → ℝ} {N : ℕ}
    (hfin : IsProbabilityMeasure (oneParticleMeasure fin)) :
    IsProbabilityMeasure (initialProductLaw fin N) := by
  have := hfin
  unfold initialProductLaw productMeasure
  infer_instance

/-- The time-`t` product law is a probability measure as soon as the
one-particle density measure at time `t` is (TeX 93). -/
lemma isProbabilityMeasure_productLaw {f : ℝ → Phase → ℝ} {t : ℝ} {N : ℕ}
    (hf : IsProbabilityMeasure (oneParticleMeasure (f t))) :
    IsProbabilityMeasure (productLaw f t N) := by
  have := hf
  unfold productLaw productMeasure
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- Fubini for a finite product measure with product integrand
(`[0, ∞]`-valued; bookkeeping for the product law of TeX 93). -/
private theorem lintegral_fin_prod_pi {n : ℕ} {E : Fin n → Type*}
    {mE : ∀ i, MeasurableSpace (E i)} {μ : (i : Fin n) → Measure (E i)} [∀ i, SigmaFinite (μ i)]
    (f : (i : Fin n) → E i → ENNReal) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : (i : Fin n) → E i, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂(μ i) := by
  induction n with
  | zero => simp
  | succ n n_ih =>
      calc
        _ = ∫⁻ x : E 0 × ((i : Fin n) → E (Fin.succ i)),
            f 0 x.1 * ∏ i : Fin n, f (Fin.succ i) (x.2 i)
            ∂((μ 0).prod (Measure.pi (fun i ↦ μ i.succ))) := by
          rw [← ((measurePreserving_piFinSuccAbove μ 0).symm).lintegral_comp']
          · simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
              Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
              Fin.zero_succAbove, cast_eq, Fin.cons_zero]
          · exact (Finset.measurable_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)).aemeasurable
        _ = (∫⁻ x, f 0 x ∂μ 0)
            * ∏ i : Fin n, ∫⁻ (x : E (Fin.succ i)), f (Fin.succ i) x ∂(μ i.succ) := by
          rw [← n_ih (fun i => f i.succ) (fun i => hf _), ← lintegral_prod_mul]
          · exact (hf 0).aemeasurable
          · exact (Finset.measurable_prod _ fun i _ => (hf _).comp (measurable_pi_apply i)).aemeasurable
        _ = ∏ i, ∫⁻ x, f i x ∂(μ i) := by rw [Fin.prod_univ_succ]

set_option backward.isDefEq.respectTransparency false in
/-- The `N`-fold product of the one-particle density measure is Lebesgue
measure on `Config N` with the product density `∏_i ofReal (g (Z_i))`
(TeX 90, 93).  The measurability hypothesis is needed because the density
enters through `Measure.withDensity`. -/
theorem productMeasure_eq_withDensity {N : ℕ} {g : Phase → ℝ} (hg : Measurable g) :
    productMeasure (oneParticleMeasure g) N =
      (volume : Measure (Config N)).withDensity (fun Z => ∏ i, ENNReal.ofReal (g (Z i))) := by
  have hf : Measurable (fun z : Phase => ENNReal.ofReal (g z)) := ENNReal.measurable_ofReal.comp hg
  have : SigmaFinite (oneParticleMeasure g) := by
    unfold oneParticleMeasure; infer_instance
  refine Measure.pi_eq fun s hs => ?_
  have hbox : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  rw [withDensity_apply _ hbox, ← lintegral_indicator hbox]
  have hind : (Set.univ.pi s).indicator (fun Z : Config N => ∏ i, ENNReal.ofReal (g (Z i))) =
      fun Z => ∏ i, (s i).indicator (fun z => ENNReal.ofReal (g z)) (Z i) := by
    funext Z
    by_cases hZ : Z ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hZ]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (Set.mem_univ_pi.1 hZ i)]
    · rw [Set.indicator_of_notMem hZ]
      obtain ⟨i, hi⟩ : ∃ i, Z i ∉ s i := by
        by_contra hcon
        push Not at hcon
        exact hZ (Set.mem_univ_pi.2 hcon)
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  have hvol : (volume : Measure (Config N)) = Measure.pi (fun _ : Fin N => (volume : Measure Phase)) :=
    rfl
  rw [hind, hvol, lintegral_fin_prod_pi (μ := fun _ : Fin N => (volume : Measure Phase))
    (fun _ => (s _).indicator (fun z => ENNReal.ofReal (g z)))
    (fun i => hf.indicator (hs i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [lintegral_indicator (hs i)]
  show _ = (volume.withDensity _) (s i)
  rw [withDensity_apply _ (hs i)]

/-- The initial product law `G_0 = f_in^{⊗N}` has product density
`∏_i f_in(Z_i)` with respect to Lebesgue measure on `Config N`
(TeX 93), under measurability of `f_in`. -/
theorem initialProductLaw_eq_withDensity {N : ℕ} {fin : Phase → ℝ} (hfin : Measurable fin) :
    initialProductLaw fin N =
      (volume : Measure (Config N)).withDensity (fun Z => ∏ i, ENNReal.ofReal (fin (Z i))) :=
  productMeasure_eq_withDensity hfin

/-- The time-`t` product law `G_t = f_t^{⊗N}` has product density
`∏_i f_t(Z_i)` with respect to Lebesgue measure on `Config N`
(TeX 93), under measurability of `f_t`. -/
theorem productLaw_eq_withDensity {N : ℕ} {f : ℝ → Phase → ℝ} {t : ℝ}
    (hf : Measurable (f t)) :
    productLaw f t N =
      (volume : Measure (Config N)).withDensity (fun Z => ∏ i, ENNReal.ofReal (f t (Z i))) :=
  productMeasure_eq_withDensity hf

/-- The initial product law has density `productDensity fin` with respect
to Lebesgue measure on `Config N` (TeX 93), under measurability and
nonnegativity of `f_in`. -/
theorem initialProductLaw_eq_withDensity_productDensity {N : ℕ} {fin : Phase → ℝ}
    (hfin : Measurable fin) (hnn : ∀ z, 0 ≤ fin z) :
    initialProductLaw fin N =
      (volume : Measure (Config N)).withDensity
        (fun Z => ENNReal.ofReal (productDensity fin Z)) := by
  rw [initialProductLaw_eq_withDensity hfin]
  congr 1
  funext Z
  exact (ENNReal.ofReal_prod_of_nonneg fun i _ => hnn (Z i)).symm

/-- The time-`t` product law has density `productDensity (f t)` with
respect to Lebesgue measure on `Config N` (TeX 93), under measurability
and nonnegativity of `f_t`. -/
theorem productLaw_eq_withDensity_productDensity {N : ℕ} {f : ℝ → Phase → ℝ} {t : ℝ}
    (hf : Measurable (f t)) (hnn : ∀ z, 0 ≤ f t z) :
    productLaw f t N =
      (volume : Measure (Config N)).withDensity
        (fun Z => ENNReal.ofReal (productDensity (f t) Z)) := by
  rw [productLaw_eq_withDensity hf]
  congr 1
  funext Z
  exact (ENNReal.ofReal_prod_of_nonneg fun i _ => hnn (Z i)).symm

/-- Evaluation of a pushforward law on measurable sets (TeX 94), with the
measurability hypothesis required by `Measure.map_apply`. -/
lemma pushforwardLaw_apply {N : ℕ} (S : Config N → Config N) (μ : Measure (Config N))
    (hS : Measurable S) {A : Set (Config N)} (hA : MeasurableSet A) :
    pushforwardLaw S μ A = μ (S ⁻¹' A) := by
  unfold pushforwardLaw
  exact Measure.map_apply hS hA

/-- Evaluation of a pushforward law on measurable sets (TeX 94), with the
weaker almost-everywhere measurability hypothesis of
`Measure.map_apply_of_aemeasurable`. -/
lemma pushforwardLaw_apply_of_aemeasurable {N : ℕ} (S : Config N → Config N)
    (μ : Measure (Config N)) (hS : AEMeasurable S μ) {A : Set (Config N)}
    (hA : MeasurableSet A) :
    pushforwardLaw S μ A = μ (S ⁻¹' A) := by
  unfold pushforwardLaw
  exact Measure.map_apply_of_aemeasurable hS hA

/-- Evaluation of the particle law `F_t = (S_t)_# G_0` on measurable sets
(TeX 94).  The hypothesis `Measurable (S t)` is essential for
`Measure.map_apply`; without it, `Measure.map` is a junk value. -/
lemma particleLaw_apply {N : ℕ} (S : ℝ → Config N → Config N) (fin : Phase → ℝ)
    {t : ℝ} (hS : Measurable (S t)) {A : Set (Config N)} (hA : MeasurableSet A) :
    particleLaw S fin t A = initialProductLaw fin N (S t ⁻¹' A) :=
  pushforwardLaw_apply (S t) (initialProductLaw fin N) hS hA

/-- The first-`k` projection `Z ↦ (Z_i)_{i<k}` on configurations is
measurable (TeX 94). -/
lemma measurable_firstKProjection {N k : ℕ} (h : k ≤ N) :
    Measurable (fun Z : Config N => fun i : Fin k => Z (Fin.castLE h i)) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (Fin.castLE h i)

/-- Evaluation of the first-`k` marginal on measurable sets (TeX 94). -/
lemma firstKMarginal_apply {N : ℕ} (μ : Measure (Config N)) {k : ℕ} (h : k ≤ N)
    {A : Set (Config k)} (hA : MeasurableSet A) :
    firstKMarginal μ k h A =
      μ ((fun Z : Config N => fun i : Fin k => Z (Fin.castLE h i)) ⁻¹' A) := by
  unfold firstKMarginal
  exact Measure.map_apply (measurable_firstKProjection h) hA

/-- The first-`k` marginal of the particle law is the pushforward of the
initial product law along `Z ↦ (S_t Z_i)_{i<k}` (TeX 94), under
measurability of `S_t`. -/
lemma marginalLaw_eq_map {N : ℕ} (S : ℝ → Config N → Config N) (fin : Phase → ℝ)
    {t : ℝ} {k : ℕ} (h : k ≤ N) (hS : Measurable (S t)) :
    marginalLaw S fin t k h =
      (initialProductLaw fin N).map
        (fun Z : Config N => fun i : Fin k => S t Z (Fin.castLE h i)) := by
  unfold marginalLaw firstKMarginal particleLaw pushforwardLaw
  rw [Measure.map_map (measurable_firstKProjection h) hS]
  congr 1

/-- Evaluation of the marginal law `F_t^{(k)}` on measurable sets
(TeX 94). -/
lemma marginalLaw_apply {N : ℕ} (S : ℝ → Config N → Config N) (fin : Phase → ℝ)
    {t : ℝ} {k : ℕ} (h : k ≤ N) (hS : Measurable (S t)) {A : Set (Config k)}
    (hA : MeasurableSet A) :
    marginalLaw S fin t k h A =
      initialProductLaw fin N
        ((fun Z : Config N => fun i : Fin k => S t Z (Fin.castLE h i)) ⁻¹' A) := by
  rw [marginalLaw_eq_map S fin h hS]
  exact Measure.map_apply ((measurable_firstKProjection h).comp hS) hA

/-- The pushforward particle law is a probability measure when the
initial product law is (TeX 93–94); Mathlib's total `Measure.map` sends
probability measures to probability measures. -/
lemma isProbabilityMeasure_particleLaw {fin : Phase → ℝ} {N : ℕ}
    (hfin : IsProbabilityMeasure (initialProductLaw fin N))
    (S : ℝ → Config N → Config N) (t : ℝ) :
    IsProbabilityMeasure (particleLaw S fin t) := by
  have := hfin
  unfold particleLaw pushforwardLaw
  infer_instance

/-- The first-`k` marginal of a probability configuration law is a
probability measure (TeX 94). -/
lemma isProbabilityMeasure_firstKMarginal {N : ℕ} {μ : Measure (Config N)}
    [IsProbabilityMeasure μ] (k : ℕ) (h : k ≤ N) :
    IsProbabilityMeasure (firstKMarginal μ k h) := by
  unfold firstKMarginal
  infer_instance

/-- If `f` is nonnegative then the product density is nonnegative
(TeX 93). -/
lemma productDensity_nonneg {N : ℕ} {f : Phase → ℝ} (hf : ∀ z, 0 ≤ f z)
    (Z : Config N) : 0 ≤ productDensity f Z :=
  Finset.prod_nonneg fun i _ => hf (Z i)

/-- If `f_in` is nonnegative then the candidate joint density is
nonnegative (TeX 95–99). -/
lemma jointDensity_nonneg {N : ℕ} {S : ℝ → Config N → Config N}
    {fin : Phase → ℝ} (hfin : ∀ z, 0 ≤ fin z) (t : ℝ) (Z : Config N) :
    0 ≤ jointDensity S fin t Z :=
  Finset.prod_nonneg fun i _ => hfin ((S (-t) Z) i)

/-- At time zero, if `S 0` is the identity (the identity-at-zero clause of
the flow of TeX 81), the joint density is the product density (TeX 95–99). -/
lemma jointDensity_zero {N : ℕ} (S : ℝ → Config N → Config N) (fin : Phase → ℝ)
    (hzero : ∀ Z, S 0 Z = Z) (Z : Config N) :
    jointDensity S fin 0 Z = productDensity fin Z := by
  unfold jointDensity productDensity
  rw [neg_zero, hzero Z]

/-- If `S(-t)` is a left inverse of `S(t)` at `Z0` (the inverse-flow
identity of TeX 81–82, 95–96), the joint density at the trajectory point
`Z(t) = S_t Z0` equals the initial product density at `Z0`. -/
lemma jointDensity_along_trajectory {N : ℕ} (S : ℝ → Config N → Config N)
    (fin : Phase → ℝ) (t : ℝ) (Z0 : Config N)
    (h_inv : S (-t) (S t Z0) = Z0) :
    jointDensity S fin t (S t Z0) = ∏ i, fin (Z0 i) := by
  unfold jointDensity
  rw [h_inv]

/-- The density ratio `F_t/G_t` along the trajectory
`Z(t) = S_t Z(0)` (TeX 96–99). -/
lemma densityRatio_along_trajectory {N : ℕ} (S : ℝ → Config N → Config N)
    (f : ℝ → Phase → ℝ) (fin : Phase → ℝ) (t : ℝ) (Z0 : Config N)
    (h_inv : S (-t) (S t Z0) = Z0) :
    densityRatio S f fin t (S t Z0) =
      (∏ i, fin (Z0 i)) / (∏ i, f t ((S t Z0) i)) := by
  unfold densityRatio productDensity
  rw [jointDensity_along_trajectory S fin t Z0 h_inv]

/-- The logarithm of the joint-to-product density ratio along the
trajectory `Z(t) = S_t Z(0)` equals the exact path log-likelihood
`∑_i (log f_in(z_i(0)) − log f_t(z_i(t)))` of `eq:log` (TeX 97–100),
under pointwise positivity of both densities and the inverse-flow
identity `S(-t)(S_t Z0) = Z0`. -/
theorem logDensityRatio_along_trajectory_eq_pathLogRatio {N : ℕ}
    (S : ℝ → Config N → Config N) (f : ℝ → Phase → ℝ) (fin : Phase → ℝ)
    (t : ℝ) (Z0 : Config N)
    (h_inv : S (-t) (S t Z0) = Z0)
    (hfin_pos : ∀ i : Fin N, 0 < fin (Z0 i))
    (hf_pos : ∀ i : Fin N, 0 < f t ((S t Z0) i)) :
    logDensityRatio S f fin t (S t Z0) = pathLogRatio S f fin t Z0 := by
  have hprod_fin : (∏ i : Fin N, fin (Z0 i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => (hfin_pos i).ne'
  have hprod_f : (∏ i : Fin N, f t ((S t Z0) i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => (hf_pos i).ne'
  unfold logDensityRatio pathLogRatio
  rw [densityRatio_along_trajectory S f fin t Z0 h_inv,
    Real.log_div hprod_fin hprod_f,
    Real.log_prod (s := Finset.univ) (f := fun i => fin (Z0 i))
      (fun i _ => (hfin_pos i).ne'),
    Real.log_prod (s := Finset.univ) (f := fun i => f t ((S t Z0) i))
      (fun i _ => (hf_pos i).ne')]
  rw [Finset.sum_sub_distrib]

/-- Pushforward of a density under a measure-preserving injection with a
left inverse (bookkeeping for the volume-preservation step of TeX 95–96). -/
theorem map_withDensity_of_measurePreserving {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T S : X → X} (hT : MeasurePreserving T μ μ) (hemb : MeasurableEmbedding T)
    (hS : ∀ x, S (T x) = x) (g : X → ENNReal) :
    (μ.withDensity g).map T = μ.withDensity (g ∘ S) := by
  ext s hs
  rw [Measure.map_apply hT.measurable hs, withDensity_apply _ (hT.measurable hs),
    withDensity_apply _ hs, ← hT.setLIntegral_comp_preimage_emb hemb (g ∘ S) s]
  simp [hS]

/-- Under Lebesgue-volume preservation by `S_t` and the inverse-flow
identities of TeX 81–82 and 95–96, the pushforward particle law
`F_t = (S_t)_# G_0` has density `jointDensity S fin t` with respect to
Lebesgue measure on `Config N`.  All hypotheses are explicit; the lemma
applies to any total `S`, and no absolute-continuity assumption is built in. -/
theorem particleLaw_eq_withDensity_jointDensity {N : ℕ}
    (S : ℝ → Config N → Config N) {fin : Phase → ℝ} (hfin : Measurable fin)
    (hnn : ∀ z, 0 ≤ fin z) (t : ℝ)
    (hleft : ∀ Z, S (-t) (S t Z) = Z)
    (hright : ∀ Z, S t (S (-t) Z) = Z)
    (hSinvmeas : Measurable (S (-t)))
    (hvol : MeasurePreserving (S t) volume volume) :
    particleLaw S fin t =
      (volume : Measure (Config N)).withDensity
        (fun Z => ENNReal.ofReal (jointDensity S fin t Z)) := by
  have hsurj : Function.Surjective (S t) := fun Z => ⟨S (-t) Z, hright Z⟩
  have hemb : MeasurableEmbedding (S t) :=
    MeasurableEmbedding.of_measurable_inverse hvol.measurable
      (by rw [Set.range_eq_univ.mpr hsurj]; exact MeasurableSet.univ) hSinvmeas hleft
  unfold particleLaw pushforwardLaw
  rw [initialProductLaw_eq_withDensity hfin,
    map_withDensity_of_measurePreserving hvol hemb hleft
      (fun Z => ∏ i, ENNReal.ofReal (fin (Z i)))]
  congr 1
  funext Z
  simp only [Function.comp_apply, jointDensity]
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ => hnn _]

end RieszChaos
