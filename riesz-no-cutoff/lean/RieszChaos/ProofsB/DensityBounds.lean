module

public import RieszChaos.Setting.C2Linearised
public import RieszChaos.Setting.C2Profile
public import RieszChaos.ProofsB.RieszFlowPotential
public import RieszChaos.Setting.Linearised
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Quantitative density package for `BaseProfile`

Compile-checked density facts extracted from `C2Profile α T f` for use by
the `hT4` kernel and measure-transport directions.  Nothing here assumes
`1 < α` or a Hilbert–Schmidt property of the single-time generator: the
facts are valid for every `BaseProfile` and are uniform on
`profileTimeInterval T`.

The package records:

* pointwise positivity and strict positivity of the spatial marginal
  `ρ_t(x) = ∫ v, f_t(x,v)`;
* the explicit Schwartz decay `|ρ_t(x)| ≤ C (1 + |x|²)⁻²`, a uniform `L∞`
  bound, integrability, and a single integrable majorant `W(x)`;
* `L²` membership of `ρ_t` and integrability of the product density
  `ρ_t(x) ρ_t(y)` on `ℝ³ × ℝ³`;
* the density representation of `vlasovMeasure f t`, its probability
  normalisation along an `IsVlasovFrame`, and `∫ ρ_t = 1`;
* time/joint regularity of `t ↦ ρ_t` and `t ↦ f_t`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal

namespace RieszChaos.ProofsB

open RieszChaos

/-! ## Positivity of the spatial marginal -/

/-- Every time slice of a `BaseProfile` is strictly positive on phase space. -/
lemma densityPackage_phase_pos {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : C2Profile α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    (z : Phase) : 0 < f t z :=
  hf.positive t ht z

/-- The spatial marginal `ρ_t(x) = ∫ v, f_t(x,v)` of a `BaseProfile` is
strictly positive at every `x : Pos`. -/
lemma densityPackage_spatialDensity_pos {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : C2Profile α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    (x : Pos) : 0 < spatialDensity f t x := by
  have hcont : Continuous (fun v : Pos => f t (x, v)) :=
    (hf.contDiff_two t ht).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hint : Integrable (fun v : Pos => f t (x, v)) (volume : Measure Pos) :=
    hf.classical.spatialDensity_integrable t ht x
  have hnn : 0 ≤ fun v : Pos => f t (x, v) :=
    fun v => (hf.positive t ht (x, v)).le
  have hne : f t (x, (0 : Pos)) ≠ 0 :=
    ne_of_gt (hf.positive t ht (x, (0 : Pos)))
  have hpos : 0 < ∫ v : Pos, f t (x, v) :=
    integral_pos_of_integrable_nonneg_ne_zero hcont hint hnn hne
  simpa [spatialDensity] using hpos

/-- Nonnegativity of `ρ_t`. -/
lemma densityPackage_spatialDensity_nonneg {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : C2Profile α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    (x : Pos) : 0 ≤ spatialDensity f t x :=
  (densityPackage_spatialDensity_pos hf ht x).le

/-! ## Explicit decay, uniform bound, integrability and majorant -/

/-- Explicit Schwarz decay of the spatial marginal:
`|ρ_t(x)| ≤ C (1 + |x|²)⁻²`, uniformly on `[0,T+1]`. -/
lemma densityPackage_spatialDensity_decay {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : C2Profile α T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      |spatialDensity f t x| ≤ C * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := schwartz_value_bound hf
  have h2 : Integrable (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-2 : ℝ))
      (volume : Measure Pos) :=
    integrable_one_add_norm_sq_rpow_neg (p := 2) (by norm_num)
  set I2 : ℝ := ∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) with hI2
  have hI2_nonneg : 0 ≤ I2 := integral_nonneg fun v => by positivity
  refine ⟨C * I2, mul_nonneg hC hI2_nonneg, ?_⟩
  intro t ht x
  have hsliceInt : Integrable (fun v : Pos => f t (x, v)) (volume : Measure Pos) :=
    hf.classical.spatialDensity_integrable t ht x
  have hpt : ∀ v : Pos, ‖f t (x, v)‖ ≤
      (C * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ)) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by
    intro v
    have h := hbound t ht (x, v)
    have hle := one_add_phaseNormSq_rpow_neg_four_le x v
    calc ‖f t (x, v)‖
        ≤ C * (1 + phaseNormSq ((x, v) : Phase)) ^ (-4 : ℝ) := h
      _ ≤ C * ((1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hle hC
      _ = (C * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ)) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by ring
  have hint2 : Integrable (fun v : Pos =>
      (C * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ)) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) :=
    h2.const_mul _
  have hmain : ‖spatialDensity f t x‖ ≤
      ∫ v : Pos, (C * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ)) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by
    unfold spatialDensity
    calc ‖∫ v : Pos, f t (x, v)‖ ≤ ∫ v : Pos, ‖f t (x, v)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ _ := integral_mono hsliceInt.norm hint2 hpt
  rw [Real.norm_eq_abs] at hmain
  refine hmain.trans_eq ?_
  rw [integral_const_mul, ← hI2]
  ring

/-- A uniform `L∞` bound on the spatial marginal, independent of `t` and
of the Riesz exponent `α`. -/
lemma densityPackage_spatialDensity_uniform_bound {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : C2Profile α T f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      |spatialDensity f t x| ≤ M := by
  obtain ⟨C, hC, hdecay⟩ := densityPackage_spatialDensity_decay hf
  refine ⟨C, hC, ?_⟩
  intro t ht x
  have hle : (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos
      (by nlinarith [sq_nonneg ‖x‖]) (by norm_num)
  calc |spatialDensity f t x|
      ≤ C * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) := hdecay t ht x
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left hle hC
    _ = C := mul_one C

/-- A single integrable spatial majorant `W` for all times together with
integrability of every marginal `ρ_t`. -/
lemma densityPackage_spatialMajorant {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : C2Profile α T f) :
    ∃ (W : Pos → ℝ) (C : ℝ), 0 ≤ C ∧ Integrable W ∧
      (∀ t ∈ profileTimeInterval T, ∀ x : Pos, |spatialDensity f t x| ≤ W x) ∧
      (∀ t ∈ profileTimeInterval T, Integrable (spatialDensity f t)) :=
  exists_spatialMajorant hf

/-- Integrability of the spatial marginal at every time. -/
lemma densityPackage_spatialDensity_integrable {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : C2Profile α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Integrable (spatialDensity f t) (volume : Measure Pos) := by
  rcases densityPackage_spatialMajorant hf with ⟨W, C, hC0, hWint, hbound, hint⟩
  exact hint t ht

/-- The phase density `f_t` is integrable on the product phase space. -/
lemma densityPackage_f_integrable_prod {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : C2Profile α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Integrable (f t) ((volume : Measure Pos).prod (volume : Measure Pos)) := by
  rw [← Measure.volume_eq_prod]
  exact hf.classical.integrable t ht

/-! ## `L²` membership and product-density integrability -/

/-- The marginal `ρ_t` is square integrable on `ℝ³`. -/
lemma densityPackage_spatialDensity_memLp_two {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : C2Profile α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    MemLp (spatialDensity f t) 2 (volume : Measure Pos) := by
  obtain ⟨M, hM0, hM⟩ := densityPackage_spatialDensity_uniform_bound hf
  have hcont : Continuous (spatialDensity f t) := spatialDensity_continuous hf ht
  have hint : Integrable (spatialDensity f t) (volume : Measure Pos) :=
    densityPackage_spatialDensity_integrable hf ht
  have hmeas : AEStronglyMeasurable (spatialDensity f t) (volume : Measure Pos) :=
    hcont.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  refine (hint.const_mul M).mono' (hcont.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have hρ0 : 0 ≤ spatialDensity f t x := densityPackage_spatialDensity_nonneg hf ht x
  have hρle : spatialDensity f t x ≤ M := by
    have := hM t ht x
    rwa [abs_of_nonneg hρ0] at this
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  rw [sq]
  exact mul_le_mul_of_nonneg_right hρle hρ0

/-- The product density `(x,y) ↦ ρ_t(x) ρ_t(y)` is integrable on
`ℝ³ × ℝ³`. -/
lemma densityPackage_density_prod_integrable {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : C2Profile α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Integrable (fun p : Pos × Pos =>
        spatialDensity f t p.1 * spatialDensity f t p.2)
      ((volume : Measure Pos).prod (volume : Measure Pos)) :=
  (densityPackage_spatialDensity_integrable hf ht).mul_prod
    (densityPackage_spatialDensity_integrable hf ht)

/-! ## The Vlasov measure density representation -/

/-- Measurability of the density defining `vlasovMeasure f t`. -/
lemma densityPackage_vlasovMeasure_density_measurable {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : C2Profile α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Measurable (fun z : Phase => ENNReal.ofReal (f t z)) :=
  ((hf.contDiff_two t ht).continuous.measurable).ennreal_ofReal

/-- Integration against `vlasovMeasure f t` is integration against the
Lebesgue density `f_t`. -/
lemma densityPackage_vlasov_integral {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : C2Profile α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (g : Phase → E) :
    ∫ z, g z ∂(vlasovMeasure f t) =
      ∫ z, f t z • g z ∂(volume : Measure Phase) := by
  unfold vlasovMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (densityPackage_vlasovMeasure_density_measurable hf ht)
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top) g]
  congr 1
  funext z
  rw [ENNReal.toReal_ofReal (le_of_lt (hf.positive t ht z))]

/-- Integrability against `vlasovMeasure f t` is equivalent to integrability
against `f_t dz`. -/
lemma densityPackage_vlasov_integrable_iff {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : C2Profile α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : Phase → E) :
    Integrable g (vlasovMeasure f t) ↔
      Integrable (fun z => f t z • g z) (volume : Measure Phase) := by
  unfold vlasovMeasure
  rw [integrable_withDensity_iff_integrable_smul'
    (densityPackage_vlasovMeasure_density_measurable hf ht)
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
  have e : (fun z => (ENNReal.ofReal (f t z)).toReal • g z) =
      fun z => f t z • g z :=
    funext fun z => by rw [ENNReal.toReal_ofReal (le_of_lt (hf.positive t ht z))]
  rw [e]

/-- The mass integral of `f_t` equals one under an `IsVlasovFrame`. -/
lemma densityPackage_phase_mass_eq_one {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : C2Profile α T f) {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovFrame α T f Φ) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    ∫ z : Phase, f t z = 1 := by
  have hI := hf.classical.integrable t ht
  have hnn : 0 ≤ᵐ[volume] f t := by
    filter_upwards with z
    exact (hf.positive t ht z).le
  have hmeas : Measurable (fun z : Phase => ENNReal.ofReal (f t z)) :=
    densityPackage_vlasovMeasure_density_measurable hf ht
  have h1 : (vlasovMeasure f t) Set.univ = ENNReal.ofReal (∫ z : Phase, f t z) := by
    rw [vlasovMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ofReal_integral_eq_lintegral_ofReal hI hnn]
  have hprob : IsProbabilityMeasure (vlasovMeasure f t) :=
    C2Profile.isProbabilityMeasure_vlasovMeasure hf hΦ ht
  have h2 : ENNReal.ofReal (∫ z : Phase, f t z) = 1 := by
    rw [← h1, hprob.measure_univ]
  exact (ENNReal.ofReal_eq_one.mp h2)

/-- The spatial marginal has total mass one under an `IsVlasovFrame`. -/
lemma densityPackage_spatialDensity_integral_eq_one {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : C2Profile α T f) {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovFrame α T f Φ) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    ∫ x : Pos, spatialDensity f t x = 1 := by
  have hmass := densityPackage_phase_mass_eq_one hf hΦ ht
  have hint : Integrable (f t) ((volume : Measure Pos).prod (volume : Measure Pos)) :=
    densityPackage_f_integrable_prod hf ht
  unfold spatialDensity
  rw [← hmass, Measure.volume_eq_prod, integral_prod _ hint]

/-- The product density has total integral one under an `IsVlasovFrame`. -/
lemma densityPackage_density_prod_integral_eq_one {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : C2Profile α T f) {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovFrame α T f Φ) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    ∫ p : Pos × Pos, spatialDensity f t p.1 * spatialDensity f t p.2
        ∂((volume : Measure Pos).prod (volume : Measure Pos)) = 1 := by
  have hprodint := integral_prod_mul (spatialDensity f t) (spatialDensity f t)
    (μ := (volume : Measure Pos)) (ν := (volume : Measure Pos))
  rw [hprodint, densityPackage_spatialDensity_integral_eq_one hf hΦ ht]
  ring

/-! ## Measurability and time regularity -/

/-- Joint continuity of the marginal `(t,x) ↦ ρ_t(x)` on the profile
cylinder. -/
lemma densityPackage_spatialDensity_continuousOn {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : C2Profile α T f) :
    ContinuousOn (fun p : ℝ × Pos => spatialDensity f p.1 p.2)
      (profileTimeInterval T ×ˢ (univ : Set Pos)) :=
  spatialDensity_continuousOn hf

/-- Continuity of every time slice `x ↦ ρ_t(x)`. -/
lemma densityPackage_spatialDensity_continuous {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : C2Profile α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Continuous (spatialDensity f t) :=
  spatialDensity_continuous hf ht

/-- Joint continuity of the phase density `(t,z) ↦ f_t(z)` on the profile
cylinder. -/
lemma densityPackage_phase_continuousOn {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : C2Profile α T f) :
    ContinuousOn (fun p : ℝ × Phase => f p.1 p.2)
      (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
  hf.classical.contDiffOn.continuousOn

/-- Every time slice `z ↦ f_t(z)` is continuous. -/
lemma densityPackage_phase_continuous {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : C2Profile α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Continuous (f t) :=
  (hf.contDiff_two t ht).continuous

/-- The spatial marginal has full support: no compact-support hypothesis is
available, only the Schwartz decay above. -/
lemma densityPackage_spatialDensity_support_eq_univ {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : C2Profile α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Function.support (spatialDensity f t) = univ := by
  ext x
  simp only [Function.mem_support, Set.mem_univ, iff_true]
  exact ne_of_gt (densityPackage_spatialDensity_pos hf ht x)

/-- The phase density has full support. -/
lemma densityPackage_phase_support_eq_univ {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : C2Profile α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Function.support (f t) = univ := by
  ext z
  simp only [Function.mem_support, Set.mem_univ, iff_true]
  exact ne_of_gt (hf.positive t ht z)

/-! ## Uniform phase-space majorant and derivative bounds -/

/-- Explicit Schwartz value decay of the phase density. -/
lemma densityPackage_f_value_decay {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : C2Profile α T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖f t z‖ ≤ C * (1 + phaseNormSq z) ^ (-4 : ℝ) :=
  schwartz_value_bound hf

/-- A single integrable majorant on phase space for all time slices `f_t`. -/
lemma densityPackage_f_has_integrable_majorant {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : C2Profile α T f) :
    ∃ g : Phase → ℝ, Integrable g (volume : Measure Phase) ∧
      ∀ t ∈ profileTimeInterval T, ∀ z : Phase, ‖f t z‖ ≤ g z := by
  obtain ⟨C, hC, hbound⟩ := schwartz_value_bound hf
  have hx : Integrable (fun x : Pos => (1 + ‖x‖ ^ 2) ^ (-2 : ℝ))
      (volume : Measure Pos) :=
    integrable_one_add_norm_sq_rpow_neg (p := 2) (by norm_num)
  have hprod : Integrable (fun z : Phase =>
      (1 + ‖z.1‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖z.2‖ ^ 2) ^ (-2 : ℝ))
      (volume : Measure Phase) := by
    rw [Measure.volume_eq_prod]
    exact hx.mul_prod hx
  refine ⟨fun z : Phase =>
    C * ((1 + ‖z.1‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖z.2‖ ^ 2) ^ (-2 : ℝ)),
    hprod.const_mul C, ?_⟩
  intro t ht z
  have h := hbound t ht z
  have hle := one_add_phaseNormSq_rpow_neg_four_le z.1 z.2
  calc ‖f t z‖
      ≤ C * (1 + phaseNormSq z) ^ (-4 : ℝ) := h
    _ ≤ C * ((1 + ‖z.1‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖z.2‖ ^ 2) ^ (-2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hle hC

/-- Explicit Schwartz decay of the phase derivative of `f_t`. -/
lemma densityPackage_f_fderiv_bound {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : C2Profile α T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖fderiv ℝ (f t) z‖ ≤ C * (1 + phaseNormSq z) ^ (-5 : ℝ) :=
  schwartz_fderiv_bound hf

/-- Uniform bound on the spatial gradient of the marginal. -/
lemma densityPackage_spatialDensityDeriv_bound {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : C2Profile α T f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      ‖spatialDensityDeriv f t x‖ ≤ M :=
  exists_spatialDensityDeriv_bound hf

/-! ## Explicit boundedness extracted from `BaseProfile` -/

/-- Uniform bound on the velocity score. -/
lemma densityPackage_score_bound {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : C2Profile α T f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖velocityScore f t z‖ ≤ B :=
  hf.score_boundedLipschitz.bounded

/-- Uniform bound on the Riesz field. -/
lemma densityPackage_field_bound {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : C2Profile α T f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      ‖rieszField α f t x‖ ≤ B := by
  obtain ⟨B, hB0, hB⟩ := hf.field_boundedLipschitz.bounded
  refine ⟨B, hB0, fun t ht x => ?_⟩
  simpa [position] using hB t ht (x, (0 : Pos))

/-! ## Measure normalisation along a Vlasov frame -/

/-- Under a Vlasov frame, every `vlasovMeasure f t` is a probability measure. -/
lemma densityPackage_vlasovMeasure_isProbability {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : C2Profile α T f) {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovFrame α T f Φ) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    IsProbabilityMeasure (vlasovMeasure f t) :=
  C2Profile.isProbabilityMeasure_vlasovMeasure hf hΦ ht

/-- Under a Vlasov frame, `(vlasovMeasure f t) univ = 1`. -/
lemma densityPackage_vlasovMeasure_univ_eq_one {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : C2Profile α T f) {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovFrame α T f Φ) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    (vlasovMeasure f t) univ = 1 :=
  (densityPackage_vlasovMeasure_isProbability hf hΦ ht).measure_univ

/-- `L¹` norm of the spatial marginal equals one along a Vlasov frame. -/
lemma densityPackage_spatialDensity_L1_eq_one {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : C2Profile α T f) {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovFrame α T f Φ) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    ∫ x : Pos, |spatialDensity f t x| = 1 := by
  have hnonneg : ∀ x : Pos, 0 ≤ spatialDensity f t x :=
    fun x => densityPackage_spatialDensity_nonneg hf ht x
  simp_rw [abs_of_nonneg (hnonneg _)]
  exact densityPackage_spatialDensity_integral_eq_one hf hΦ ht

/-- The marginal is essentially bounded (`MemLp` at exponent `∞`). -/
lemma densityPackage_spatialDensity_memLp_top {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : C2Profile α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    MemLp (spatialDensity f t) ∞ (volume : Measure Pos) := by
  obtain ⟨M, hM0, hM⟩ := densityPackage_spatialDensity_uniform_bound hf
  refine memLp_top_of_bound (spatialDensity_continuous hf ht).aestronglyMeasurable M ?_
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact hM t ht x

/-- No uniform positive lower bound holds: Schwartz decay forces the
marginal below any prescribed positive level at sufficiently large `x`. -/
lemma densityPackage_spatialDensity_tendsto_zero {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : C2Profile α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Tendsto (fun x : Pos => spatialDensity f t x) (Filter.cocompact Pos) (nhds 0) := by
  obtain ⟨C, hC, hdecay⟩ := densityPackage_spatialDensity_decay hf
  have hdecay_t : ∀ x : Pos,
      |spatialDensity f t x| ≤ C * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) :=
    fun x => hdecay t ht x
  have hzero : Tendsto (fun x : Pos => C * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ))
      (Filter.cocompact Pos) (nhds 0) := by
    have hnorm : Tendsto (fun x : Pos => ‖x‖) (Filter.cocompact Pos) atTop :=
      tendsto_norm_cocompact_atTop
    have h1 : Tendsto (fun x : Pos => (1 + ‖x‖ ^ 2)) (Filter.cocompact Pos) atTop := by
      refine tendsto_atTop_mono (fun x => ?_)
        ((tendsto_pow_atTop (α := ℝ) (n := 2) (by norm_num)).comp hnorm)
      change ‖x‖ ^ 2 ≤ 1 + ‖x‖ ^ 2
      linarith
    have hbase : Tendsto (fun x : Pos => (1 + ‖x‖ ^ 2) ^ (-2 : ℝ))
        (Filter.cocompact Pos) (nhds 0) :=
      (tendsto_rpow_neg_atTop (y := 2) (by norm_num)).comp h1
    simpa using hbase.const_mul C
  refine squeeze_zero_norm (fun x => ?_) hzero
  simpa [Real.norm_eq_abs] using hdecay_t x

end RieszChaos.ProofsB
