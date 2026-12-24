module

public import RieszChaos.Soft.Setup
public import RieszChaos.ProofsB.SoftVlasovFrameCore
public import RieszChaos.Setting.Empirical
public import RieszChaos.Estimates.BackwardDefs
public import RieszChaos.Soft.GaussianDefs
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gaussian-measure Bochner-integral helpers for the exact-Coulomb targets

Low-level probability, measurability and Bochner-integral facts for the
frozen measures of Section 8 (`vlasovMeasure`, `productLaw`,
`initialProductLaw`, product measures) and for Markov/Chebyshev passage from
integral bounds to probability bounds.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Topology ENNReal NNReal BigOperators

namespace RieszChaos.ProofsB

open RieszChaos

section ProbabilityMeasures

variable {T0 : ℝ} {f : ℝ → Phase → ℝ}

/-- The one-particle Vlasov measure is the density measure of `f t`. -/
lemma smb_vlasovMeasure_eq_oneParticleMeasure (f : ℝ → Phase → ℝ) (t : ℝ) :
    vlasovMeasure f t = oneParticleMeasure (f t) := rfl

/-- The time-`t` product law is the product of the one-particle density measures. -/
lemma smb_productLaw_eq_productMeasure (f : ℝ → Phase → ℝ) (t : ℝ) (N : ℕ) :
    productLaw f t N = productMeasure (oneParticleMeasure (f t)) N := rfl

/-- Under `SoftProfileCoulomb`, the initial one-particle density measure is a
probability measure. -/
lemma smb_SoftProfileCoulomb_isProbabilityMeasure_vlasovMeasure_zero
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0) :
    IsProbabilityMeasure (vlasovMeasure f 0) := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, hT0.le⟩
  have hint : Integrable (f 0) (volume : Measure Phase) := hf.classical.integrable 0 h0
  have hnn : ∀ z : Phase, 0 ≤ f 0 z := fun z => le_of_lt (hf.positive z)
  have h := isProbabilityMeasure_oneParticleMeasure (f := f 0) hint hnn hf.initial_mass_one
  simpa [smb_vlasovMeasure_eq_oneParticleMeasure] using h

/-- Under `SoftProfileCoulomb` and an exact Vlasov frame, every time-`t`
one-particle Vlasov measure on `[0,T0]` is a probability measure. -/
lemma smb_SoftProfileCoulomb_isProbabilityMeasure_vlasovMeasure_of_frame
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : SoftVlasovFrameFields T0 f Φ)
    {t : ℝ} (ht : t ∈ softTimeInterval T0) :
    IsProbabilityMeasure (vlasovMeasure f t) := by
  haveI : IsProbabilityMeasure (vlasovMeasure f 0) :=
    smb_SoftProfileCoulomb_isProbabilityMeasure_vlasovMeasure_zero hf hT0
  rw [← (hΦ.pushes_measure t ht).map_eq]
  infer_instance

/-- Under `SoftProfileCoulomb`, every time-`t` Vlasov measure on `[0,T0]`
is a probability measure (via the proved soft Vlasov frame). -/
lemma smb_SoftProfileCoulomb_isProbabilityMeasure_vlasovMeasure
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0)
    {t : ℝ} (ht : t ∈ softTimeInterval T0) :
    IsProbabilityMeasure (vlasovMeasure f t) := by
  obtain ⟨Φ, hΦ⟩ := softVlasovFrame_fields hf hT0
  exact smb_SoftProfileCoulomb_isProbabilityMeasure_vlasovMeasure_of_frame hf hT0 hΦ ht

/-- Under `SoftProfileCoulomb`, every time-`t` one-particle density measure
on `[0,T0]` is a probability measure. -/
lemma smb_SoftProfileCoulomb_isProbabilityMeasure_oneParticleMeasure
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0)
    {t : ℝ} (ht : t ∈ softTimeInterval T0) :
    IsProbabilityMeasure (oneParticleMeasure (f t)) := by
  simpa [smb_vlasovMeasure_eq_oneParticleMeasure] using
    smb_SoftProfileCoulomb_isProbabilityMeasure_vlasovMeasure hf hT0 ht

/-- Under `SoftProfileCoulomb`, every time-`t` product law on `[0,T0]` is a
probability measure, for all `N` (including `N = 0`). -/
lemma smb_SoftProfileCoulomb_isProbabilityMeasure_productLaw
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0)
    {t : ℝ} (ht : t ∈ softTimeInterval T0) (N : ℕ) :
    IsProbabilityMeasure (productLaw f t N) := by
  have hprob : IsProbabilityMeasure (oneParticleMeasure (f t)) :=
    smb_SoftProfileCoulomb_isProbabilityMeasure_oneParticleMeasure hf hT0 ht
  exact RieszChaos.isProbabilityMeasure_productLaw (f := f) (t := t) (N := N) hprob

/-- Under `SoftProfileCoulomb`, the initial product law is a probability
measure for all `N`. -/
lemma smb_SoftProfileCoulomb_isProbabilityMeasure_initialProductLaw
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0) (N : ℕ) :
    IsProbabilityMeasure (initialProductLaw (f 0) N) := by
  have hprob : IsProbabilityMeasure (oneParticleMeasure (f 0)) := by
    simpa [smb_vlasovMeasure_eq_oneParticleMeasure] using
      smb_SoftProfileCoulomb_isProbabilityMeasure_vlasovMeasure_zero hf hT0
  exact RieszChaos.isProbabilityMeasure_initialProductLaw (fin := f 0) (N := N) hprob

/-- For `t ∈ [0,T0]`, the slice `f t` is measurable (indeed smooth). -/
lemma smb_SoftProfileCoulomb_measurable_slice
    (hf : SoftProfileCoulomb T0 f) {t : ℝ} (ht : t ∈ softTimeInterval T0) :
    Measurable (f t) :=
  (hf.regularity.slice_contDiff t ht).continuous.measurable

/-- For `t ∈ [0,T0]`, the slice `f t` is continuous. -/
lemma smb_SoftProfileCoulomb_continuous_slice
    (hf : SoftProfileCoulomb T0 f) {t : ℝ} (ht : t ∈ softTimeInterval T0) :
    Continuous (f t) :=
  (hf.regularity.slice_contDiff t ht).continuous

/-- For `t ∈ [0,T0]`, the slice `f t` is integrable for Lebesgue measure. -/
lemma smb_SoftProfileCoulomb_integrable_slice
    (hf : SoftProfileCoulomb T0 f) {t : ℝ} (ht : t ∈ softTimeInterval T0) :
    Integrable (f t) (volume : Measure Phase) :=
  hf.classical.integrable t ht

/-- For `t ∈ [0,T0]`, `f t` is nonnegative. -/
lemma smb_SoftProfileCoulomb_nonneg_slice
    (hf : SoftProfileCoulomb T0 f) {t : ℝ} (ht : t ∈ softTimeInterval T0) :
    ∀ z : Phase, 0 ≤ f t z :=
  fun z => le_of_lt (SoftProfileCoulomb.positive_at hf ht z)

/-- Under `SoftSetup`, every time-`t` product law on `[0,T0]` is a
probability measure. -/
lemma smb_SoftSetup_isProbabilityMeasure_productLaw {σ T0 : ℝ} {χ : ℝ → ℝ}
    {B : SoftBounds} {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ}
    (h : SoftSetup σ T0 χ B f fd) {t : ℝ} (ht : t ∈ softTimeInterval T0) (N : ℕ) :
    IsProbabilityMeasure (productLaw f t N) :=
  smb_SoftProfileCoulomb_isProbabilityMeasure_productLaw
    h.limiting.toSoftProfileCoulomb h.hT0 ht N

/-- Under `SoftSetup`, the initial product law of the limiting profile is a
probability measure for all `N`. -/
lemma smb_SoftSetup_isProbabilityMeasure_initialProductLaw {σ T0 : ℝ} {χ : ℝ → ℝ}
    {B : SoftBounds} {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ}
    (h : SoftSetup σ T0 χ B f fd) (N : ℕ) :
    IsProbabilityMeasure (initialProductLaw (f 0) N) :=
  smb_SoftProfileCoulomb_isProbabilityMeasure_initialProductLaw
    h.limiting.toSoftProfileCoulomb h.hT0 N

end ProbabilityMeasures


section MarkovChebyshev

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Converting a real `L¹` integral into its `ℝ≥0∞` lintegral form (the
form consumed by `smb_tendsto_measure_ge_of_lintegral_norm_tendsto_zero`). -/
lemma smb_lintegral_ofReal_norm_eq_ofReal_integral {μ : Measure Ω}
    {g : Ω → ℝ} (hg : Integrable g μ) :
    ∫⁻ x, ENNReal.ofReal (‖g x‖) ∂μ = ENNReal.ofReal (∫ x, ‖g x‖ ∂μ) :=
  (ofReal_integral_eq_lintegral_ofReal hg.norm
    (Filter.Eventually.of_forall fun _ => norm_nonneg _)).symm

/-- Converting a real squared integral into its `ℝ≥0∞` lintegral form. -/
lemma smb_lintegral_ofReal_sq_eq_ofReal_integral_sq {μ : Measure Ω}
    {g : Ω → ℝ} (hg : Integrable (fun x => (g x) ^ 2) μ) :
    ∫⁻ x, ENNReal.ofReal ((g x) ^ 2) ∂μ =
      ENNReal.ofReal (∫ x, (g x) ^ 2 ∂μ) :=
  (ofReal_integral_eq_lintegral_ofReal hg
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)).symm


/-- Markov's inequality in `ℝ≥0∞` form with the threshold pulled back from a
real norm: for a measurable real function `g`, `ε > 0` and any measure `μ`,
`μ {x | ε ≤ ‖g x‖} ≤ (∫⁻ x, ofReal ‖g x‖) / ofReal ε`. -/
lemma smb_measure_ge_le_lintegral_norm_div {μ : Measure Ω}
    {g : Ω → ℝ} (hg : Measurable g) {ε : ℝ} (hε : 0 < ε) :
    μ {x | ε ≤ ‖g x‖} ≤
      (∫⁻ x, ENNReal.ofReal (‖g x‖) ∂μ) / ENNReal.ofReal ε := by
  have hεne : ENNReal.ofReal ε ≠ 0 := by simpa using (ENNReal.ofReal_pos.mpr hε).ne'
  have hεtop : ENNReal.ofReal ε ≠ ⊤ := ENNReal.ofReal_ne_top
  have hset : {x : Ω | ENNReal.ofReal ε ≤ ENNReal.ofReal (‖g x‖)} =
      {x : Ω | ε ≤ ‖g x‖} := by
    ext x
    exact ENNReal.ofReal_le_ofReal_iff (norm_nonneg (g x))
  have hmeas : AEMeasurable (fun x : Ω => ENNReal.ofReal (‖g x‖)) μ :=
    (ENNReal.measurable_ofReal.comp hg.norm).aemeasurable
  have h := meas_ge_le_lintegral_div (μ := μ) (f := fun x : Ω => ENNReal.ofReal (‖g x‖))
    hmeas hεne hεtop
  rwa [hset] at h

/-- **Markov passage to zero probability.**  If a sequence of probability
measures `μ N` and measurable functions `g N` has vanishing first-moment
`L¹` majorant `∫⁻ ofReal ‖g N‖ → 0`, then the probability of
`{ε ≤ ‖g N‖}` tends to zero for every `ε > 0`. -/
lemma smb_tendsto_measure_ge_of_lintegral_norm_tendsto_zero
    {μ : ℕ → Measure Ω}
    {g : ℕ → Ω → ℝ} (hg : ∀ N, Measurable (g N))
    {ε : ℝ} (hε : 0 < ε)
    (hint : Tendsto (fun N => ∫⁻ x, ENNReal.ofReal (‖g N x‖) ∂(μ N)) atTop (𝓝 0)) :
    Tendsto (fun N => μ N {x | ε ≤ ‖g N x‖}) atTop (𝓝 0) := by
  have hle : ∀ N, μ N {x | ε ≤ ‖g N x‖} ≤
      (∫⁻ x, ENNReal.ofReal (‖g N x‖) ∂(μ N)) * (ENNReal.ofReal ε)⁻¹ := by
    intro N
    have h := smb_measure_ge_le_lintegral_norm_div (μ := μ N) (hg N) hε
    simpa [div_eq_mul_inv] using h
  have hlim : Tendsto
      (fun N => (∫⁻ x, ENNReal.ofReal (‖g N x‖) ∂(μ N)) * (ENNReal.ofReal ε)⁻¹)
      atTop (𝓝 0) := by
    have hεne : ENNReal.ofReal ε ≠ 0 := by
      simpa using (ENNReal.ofReal_pos.mpr hε).ne'
    have h : Tendsto
        (fun N => (∫⁻ x, ENNReal.ofReal (‖g N x‖) ∂(μ N)) * (ENNReal.ofReal ε)⁻¹)
        atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const (b := (ENNReal.ofReal ε)⁻¹) hint
        (Or.inr (ENNReal.inv_ne_top.mpr hεne))
    simpa using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun N => zero_le) hle

/-- **Chebyshev passage to zero probability.**  If a sequence of probability
measures and `ℝ≥0∞`-valued measurable functions `h N` has vanishing second
moment `∫⁻ h N ^ 2 → 0`, then `μ N {ε ≤ h N} → 0` for every `ε > 0`. -/
lemma smb_tendsto_measure_ge_of_lintegral_sq_tendsto_zero
    {μ : ℕ → Measure Ω}
    {h : ℕ → Ω → ℝ≥0∞} (hh : ∀ N, AEMeasurable (h N) (μ N))
    {ε : ℝ} (hε : 0 < ε)
    (hint : Tendsto (fun N => ∫⁻ x, (h N x) ^ 2 ∂(μ N)) atTop (𝓝 0)) :
    Tendsto (fun N => μ N {x | ENNReal.ofReal ε ≤ h N x}) atTop (𝓝 0) := by
  have hε2ne : (ENNReal.ofReal ε) ^ 2 ≠ 0 := by
    have h0 : ENNReal.ofReal ε ≠ 0 := by simpa using (ENNReal.ofReal_pos.mpr hε).ne'
    exact pow_ne_zero 2 h0
  have hε2top : (ENNReal.ofReal ε) ^ 2 ≠ ⊤ := by
    have hfin : ENNReal.ofReal ε ≠ ⊤ := ENNReal.ofReal_ne_top
    exact ENNReal.pow_ne_top hfin
  have hle : ∀ N, μ N {x | ENNReal.ofReal ε ≤ h N x} ≤
      (∫⁻ x, (h N x) ^ 2 ∂(μ N)) * ((ENNReal.ofReal ε) ^ 2)⁻¹ := by
    intro N
    have hsub : {x | ENNReal.ofReal ε ≤ h N x} ⊆
        {x | (ENNReal.ofReal ε) ^ 2 ≤ (h N x) ^ 2} := by
      intro x hx
      change ENNReal.ofReal ε ≤ h N x at hx
      exact pow_le_pow_left₀ zero_le hx 2
    calc
      μ N {x | ENNReal.ofReal ε ≤ h N x}
          ≤ μ N {x | (ENNReal.ofReal ε) ^ 2 ≤ (h N x) ^ 2} := measure_mono hsub
      _ ≤ (∫⁻ x, (h N x) ^ 2 ∂(μ N)) / ((ENNReal.ofReal ε) ^ 2) := by
            exact meas_ge_le_lintegral_div ((hh N).pow_const 2) hε2ne hε2top
      _ = (∫⁻ x, (h N x) ^ 2 ∂(μ N)) * ((ENNReal.ofReal ε) ^ 2)⁻¹ := by
            rw [div_eq_mul_inv]
  have hlim : Tendsto
      (fun N => (∫⁻ x, (h N x) ^ 2 ∂(μ N)) * ((ENNReal.ofReal ε) ^ 2)⁻¹)
      atTop (𝓝 0) := by
    have h : Tendsto
        (fun N => (∫⁻ x, (h N x) ^ 2 ∂(μ N)) * ((ENNReal.ofReal ε) ^ 2)⁻¹)
        atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const (b := ((ENNReal.ofReal ε) ^ 2)⁻¹) hint
        (Or.inr (ENNReal.inv_ne_top.mpr hε2ne))
    simpa using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun N => zero_le) hle

/-- Markov's inequality for the `L²` norm of a measurable real function. -/
lemma smb_measure_ge_le_lintegral_sq_norm_div {μ : Measure Ω}
    {g : Ω → ℝ} (hg : Measurable g) {ε : ℝ} (hε : 0 < ε) :
    μ {x | ε ≤ ‖g x‖} ≤
      (∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂μ) / ENNReal.ofReal (ε ^ 2) := by
  have hε2pos : 0 < ε ^ 2 := pow_pos hε 2
  have hε2ne : ENNReal.ofReal (ε ^ 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hε2pos).ne'
  have hε2top : ENNReal.ofReal (ε ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmeas : AEMeasurable (fun x : Ω => ENNReal.ofReal (‖g x‖ ^ 2)) μ :=
    (ENNReal.measurable_ofReal.comp (hg.norm.pow_const 2)).aemeasurable
  have hsub : {x : Ω | ε ≤ ‖g x‖} ⊆
      {x : Ω | ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal (‖g x‖ ^ 2)} := by
    intro x hx
    change ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal (‖g x‖ ^ 2)
    rw [ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)]
    exact pow_le_pow_left₀ hε.le hx 2
  calc
    μ {x : Ω | ε ≤ ‖g x‖}
        ≤ μ {x : Ω | ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal (‖g x‖ ^ 2)} :=
          measure_mono hsub
    _ ≤ (∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂μ) / ENNReal.ofReal (ε ^ 2) :=
          meas_ge_le_lintegral_div hmeas hε2ne hε2top


/-- **Real `L¹` → probability-zero form of Markov.**  This is the form in
which the paper estimates a remainder (a real Bochner norm bound) to get the
`o_P(1)` probability assertion. -/
lemma smb_tendsto_measure_ge_of_integral_norm_tendsto_zero
    {μ : ℕ → Measure Ω} {g : ℕ → Ω → ℝ}
    (hg : ∀ N, Measurable (g N))
    (hg_int : ∀ N, Integrable (g N) (μ N))
    {ε : ℝ} (hε : 0 < ε)
    (hint : Tendsto (fun N => ∫ x, ‖g N x‖ ∂(μ N)) atTop (𝓝 0)) :
    Tendsto (fun N => μ N {x | ε ≤ ‖g N x‖}) atTop (𝓝 0) := by
  have hcongr : (fun N => ∫⁻ x, ENNReal.ofReal (‖g N x‖) ∂(μ N)) =
      fun N => ENNReal.ofReal (∫ x, ‖g N x‖ ∂(μ N)) := by
    funext N
    exact smb_lintegral_ofReal_norm_eq_ofReal_integral (hg_int N)
  have hlint : Tendsto (fun N => ∫⁻ x, ENNReal.ofReal (‖g N x‖) ∂(μ N))
      atTop (𝓝 0) := by
    rw [hcongr]
    have h1 := ENNReal.continuous_ofReal.tendsto 0 |>.comp hint
    simpa [Function.comp_def] using h1
  exact smb_tendsto_measure_ge_of_lintegral_norm_tendsto_zero (g := g) hg hε hlint

/-- **Real `L²` → probability-zero form of Chebyshev.**  From
`∫ (g N)^2 → 0` one gets `μ N {ε ≤ ‖g N‖} → 0`. -/
lemma smb_tendsto_measure_ge_of_integral_sq_tendsto_zero
    {μ : ℕ → Measure Ω} {g : ℕ → Ω → ℝ}
    (hg : ∀ N, Measurable (g N))
    (hg_int : ∀ N, Integrable (fun x => (g N x) ^ 2) (μ N))
    {ε : ℝ} (hε : 0 < ε)
    (hint : Tendsto (fun N => ∫ x, (g N x) ^ 2 ∂(μ N)) atTop (𝓝 0)) :
    Tendsto (fun N => μ N {x | ε ≤ ‖g N x‖}) atTop (𝓝 0) := by
  have hmeas : ∀ N, AEMeasurable (fun x : Ω => ENNReal.ofReal (‖g N x‖)) (μ N) :=
    fun N => (ENNReal.measurable_ofReal.comp (hg N).norm).aemeasurable
  have hlint : Tendsto
      (fun N => ∫⁻ x, (ENNReal.ofReal (‖g N x‖)) ^ 2 ∂(μ N)) atTop (𝓝 0) := by
    have hcongr : (fun N => ∫⁻ x, (ENNReal.ofReal (‖g N x‖)) ^ 2 ∂(μ N)) =
        fun N => ENNReal.ofReal (∫ x, (g N x) ^ 2 ∂(μ N)) := by
      funext N
      calc
        ∫⁻ x, (ENNReal.ofReal (‖g N x‖)) ^ 2 ∂(μ N)
            = ∫⁻ x, ENNReal.ofReal (‖g N x‖ ^ 2) ∂(μ N) := by
                refine lintegral_congr fun x => ?_
                rw [ENNReal.ofReal_pow (norm_nonneg _), sq]
        _ = ∫⁻ x, ENNReal.ofReal ((g N x) ^ 2) ∂(μ N) := by
                refine lintegral_congr fun x => ?_
                rw [Real.norm_eq_abs, sq_abs]
        _ = ENNReal.ofReal (∫ x, (g N x) ^ 2 ∂(μ N)) :=
                smb_lintegral_ofReal_sq_eq_ofReal_integral_sq (hg_int N)
    rw [hcongr]
    have h1 := ENNReal.continuous_ofReal.tendsto 0 |>.comp hint
    simpa [Function.comp_def] using h1
  have hmain := smb_tendsto_measure_ge_of_lintegral_sq_tendsto_zero
    (μ := μ) (h := fun N x => ENNReal.ofReal (‖g N x‖)) hmeas hε hlint
  have hset : ∀ N, {x : Ω | ε ≤ ‖g N x‖} =
      {x : Ω | ENNReal.ofReal ε ≤ ENNReal.ofReal (‖g N x‖)} := by
    intro N
    ext x
    exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg (g N x))).symm
  simpa [hset] using hmain

end MarkovChebyshev


section KernelPairingBounds

/-- The kernel pairing is the product-measure integral of the pointwise
product, whenever that product is integrable. -/
lemma smb_kernelPairing_eq_integral_prod {μ : Measure Phase} [SFinite μ]
    {P Q : Phase → Phase → ℝ}
    (hPQ : Integrable (fun p : Phase × Phase => P p.1 p.2 * Q p.1 p.2) (μ.prod μ)) :
    kernelPairing μ P Q =
      ∫ p : Phase × Phase, P p.1 p.2 * Q p.1 p.2 ∂(μ.prod μ) := by
  unfold kernelPairing
  exact (integral_prod (fun p : Phase × Phase => P p.1 p.2 * Q p.1 p.2) hPQ).symm

/-- Elementary `L¹ × L^∞` bound for the kernel pairing:
if `|P| ≤ C`, then `|⟨P,Q⟩| ≤ C ‖Q‖_{L¹(μ×μ)}`.  This is the exact form
used to pass from `|Pkernel| ≤ C d^{-1}` and `‖T - T^d‖_1 ≤ C' d` to the
first-integral bound. -/
lemma smb_abs_kernelPairing_le {μ : Measure Phase} [SFinite μ]
    {P Q : Phase → Phase → ℝ} {C : ℝ}
    (hP : ∀ z z' : Phase, |P z z'| ≤ C)
    (hPQ : Integrable (fun p : Phase × Phase => P p.1 p.2 * Q p.1 p.2) (μ.prod μ))
    (hQ : Integrable (fun p : Phase × Phase => |Q p.1 p.2|) (μ.prod μ)) :
    |kernelPairing μ P Q| ≤
      C * ∫ p : Phase × Phase, |Q p.1 p.2| ∂(μ.prod μ) := by
  rw [smb_kernelPairing_eq_integral_prod hPQ]
  calc
    |∫ p : Phase × Phase, P p.1 p.2 * Q p.1 p.2 ∂(μ.prod μ)|
        ≤ ∫ p : Phase × Phase, ‖P p.1 p.2 * Q p.1 p.2‖ ∂(μ.prod μ) := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm
              (f := fun p : Phase × Phase => P p.1 p.2 * Q p.1 p.2) (μ := μ.prod μ)
    _ = ∫ p : Phase × Phase, |P p.1 p.2| * |Q p.1 p.2| ∂(μ.prod μ) := by
          simp [Real.norm_eq_abs]
    _ ≤ ∫ p : Phase × Phase, C * |Q p.1 p.2| ∂(μ.prod μ) := by
          refine integral_mono ?_ (hQ.const_mul C) ?_
          · simpa [Real.norm_eq_abs, abs_mul] using (hPQ.abs)
          · exact fun p => mul_le_mul_of_nonneg_right (hP p.1 p.2) (abs_nonneg _)
    _ = C * ∫ p : Phase × Phase, |Q p.1 p.2| ∂(μ.prod μ) := by
          rw [integral_const_mul]


/-- A bounded jointly measurable kernel is integrable against the product of
a probability measure with itself. -/
lemma smb_integrable_kernel_prod_of_abs_le {μ : Measure Phase}
    [IsProbabilityMeasure μ] {K : Phase → Phase → ℝ} {C : ℝ}
    (hK_meas : Measurable (Function.uncurry K))
    (hK_bdd : ∀ z z' : Phase, |K z z'| ≤ C) :
    Integrable (fun p : Phase × Phase => K p.1 p.2) (μ.prod μ) := by
  refine Integrable.of_bound hK_meas.aestronglyMeasurable C ?_
  exact Filter.Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs]
    exact hK_bdd p.1 p.2


end KernelPairingBounds

section PairMoment

variable {N : ℕ} {μ : Measure Phase} [IsProbabilityMeasure μ] {P : Phase → Phase → ℝ}

/-- Integral of a single off-diagonal pair evaluation under a product law:
for `i ≠ j`, `∫ P(Z_i)(Z_j) dμ^{⊗N} = ∫∫ P dμ dμ`. -/
lemma smb_integral_pair_eval_of_ne (hP_meas : Measurable (Function.uncurry P))
    (hP_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ z z' : Phase, |P z z'| ≤ C)
    {i j : Fin N} (hij : i ≠ j) :
    ∫ Z : Config N, P (Z i) (Z j) ∂(Measure.pi fun _ : Fin N => μ) =
      ∫ z : Phase, ∫ z' : Phase, P z z' ∂μ ∂μ := by
  have hN : N ≠ 0 := by
    intro h
    subst h
    exact Fin.elim0 i
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  let α : Fin (m + 1) → Type := fun _ => Phase
  let e := MeasurableEquiv.piFinSuccAbove α i
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) i
  obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq (show j ≠ i from Ne.symm hij)
  let g : Phase × (Fin m → Phase) → ℝ := fun p => P p.1 (p.2 j')
  have hcomp : (fun Z : Config (m + 1) => P (Z i) (Z j)) = fun Z => g (e Z) := by
    funext Z
    simp [g, e, Fin.removeNth_apply, hj']
  have hF_int : Integrable (fun Z : Config (m + 1) => P (Z i) (Z j))
      (Measure.pi fun _ : Fin (m + 1) => μ) :=
    integrable_pair_eval hP_meas hP_bdd i j
  have hg_int : Integrable g (μ.prod (Measure.pi fun _ : Fin m => μ)) := by
    apply (hmp.integrable_comp_emb e.measurableEmbedding).mp
    simpa [Function.comp_def, hcomp, e] using hF_int
  have hF_sm : StronglyMeasurable (fun y : Phase => ∫ x : Phase, P x y ∂μ) :=
    (hP_meas.stronglyMeasurable).integral_prod_left'
  rw [hcomp, hmp.integral_comp' g, integral_prod_symm g hg_int]
  have hce := integral_comp_eval (μ := fun _ : Fin m => μ) (i := j')
    (f := fun y : Phase => ∫ x : Phase, P x y ∂μ) hF_sm.aestronglyMeasurable
  have hP_int : Integrable (fun p : Phase × Phase => P p.1 p.2) (μ.prod μ) := by
    rcases hP_bdd with ⟨C, _, hC⟩
    refine Integrable.of_bound hP_meas.aestronglyMeasurable C ?_
    exact Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs]
      exact hC p.1 p.2
  have hsym : (∫ y : Phase, ∫ x : Phase, P x y ∂μ ∂μ) =
      ∫ z : Phase, ∫ z' : Phase, P z z' ∂μ ∂μ := by
    rw [← integral_prod_symm (fun p : Phase × Phase => P p.1 p.2) hP_int]
    rw [integral_prod (fun p : Phase × Phase => P p.1 p.2) hP_int]
  exact hce.trans hsym

/-- First moment of the pair statistic `\B_N(P)` under the product law
`μ^{⊗N}`: for `N ≥ 1`,
`∫ B_N(P) dμ^{⊗N} = (N - 1)/2 · ∫∫ P dμ dμ`. -/
theorem smb_integral_pairKernelAverage
    (hN : 1 ≤ N) (hP_meas : Measurable (Function.uncurry P))
    (hP_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ z z' : Phase, |P z z'| ≤ C) :
    ∫ Z : Config N, pairKernelAverage P Z ∂(Measure.pi fun _ : Fin N => μ) =
      ((N : ℝ) - 1) / 2 * (∫ z : Phase, ∫ z' : Phase, P z z' ∂μ ∂μ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  let pairs : Finset (Fin (m + 1) × Fin (m + 1)) :=
    {p ∈ Finset.univ ×ˢ Finset.univ | p.1 < p.2}
  have hpairs_sum : ∀ Z : Config (m + 1),
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          if i < j then P (Z i) (Z j) else 0) =
        ∑ p ∈ pairs, P (Z p.1) (Z p.2) := by
    intro Z
    dsimp only [pairs]
    rw [Finset.sum_filter, Finset.sum_product]
  have hB : ∀ Z : Config (m + 1), pairKernelAverage P Z =
      ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ p ∈ pairs, P (Z p.1) (Z p.2) := by
    intro Z
    rw [pairKernelAverage, hpairs_sum Z]
  have hterm : ∀ p ∈ pairs,
      ∫ Z : Config (m + 1), P (Z p.1) (Z p.2)
          ∂(Measure.pi fun _ : Fin (m + 1) => μ) =
        ∫ z : Phase, ∫ z' : Phase, P z z' ∂μ ∂μ := by
    intro p hp
    have hp' : p.1 < p.2 := by simpa [pairs] using hp
    exact smb_integral_pair_eval_of_ne hP_meas hP_bdd (ne_of_lt hp')
  have hint_sum : Integrable
      (fun Z : Config (m + 1) => ∑ p ∈ pairs, P (Z p.1) (Z p.2))
      (Measure.pi fun _ : Fin (m + 1) => μ) :=
    integrable_finsetSum pairs (fun p _ => integrable_pair_eval hP_meas hP_bdd p.1 p.2)
  have hInt : ∫ Z : Config (m + 1), pairKernelAverage P Z
      ∂(Measure.pi fun _ : Fin (m + 1) => μ) =
      ((m + 1 : ℕ) : ℝ)⁻¹ *
        ∑ _p ∈ pairs, (∫ z : Phase, ∫ z' : Phase, P z z' ∂μ ∂μ) := by
    have hfun : (fun Z : Config (m + 1) => pairKernelAverage P Z) =
        fun Z => ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ p ∈ pairs, P (Z p.1) (Z p.2) :=
      funext hB
    rw [hfun, integral_const_mul,
      integral_finsetSum pairs (fun p _ => integrable_pair_eval hP_meas hP_bdd p.1 p.2)]
    congr 1
    exact Finset.sum_congr rfl (fun p hp => hterm p hp)
  have hsum_const : (∑ _p ∈ pairs,
      (∫ z : Phase, ∫ z' : Phase, P z z' ∂μ ∂μ)) =
      (pairs.card : ℝ) * (∫ z : Phase, ∫ z' : Phase, P z z' ∂μ ∂μ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (pairs.card : ℝ) = ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) / 2 := by
    have hc : pairs.card = (m + 1).choose 2 := by
      have h := Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin (m + 1))))
      simpa [pairs] using h
    rw [hc]
    have hcast : (((m + 1).choose 2 : ℕ) : ℝ) =
        ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) / 2 := by
      simpa using Nat.cast_choose_two (K := ℝ) (a := m + 1)
    rw [hcast]
    push_cast
    ring
  rw [hInt, hsum_const, hcard]
  have hsucc : ((m + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  push_cast
  field_simp
  ring


/-- Specialisation of `smb_integral_pairKernelAverage` to the frozen product law
`productLaw f t N = (f_t dz)^{⊗N}`. -/
lemma smb_integral_pairKernelAverage_productLaw
    {f : ℝ → Phase → ℝ} {t : ℝ} {N : ℕ} (hN : 1 ≤ N)
    [IsProbabilityMeasure (oneParticleMeasure (f t))]
    {P : Phase → Phase → ℝ} (hP_meas : Measurable (Function.uncurry P))
    (hP_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ z z' : Phase, |P z z'| ≤ C) :
    ∫ Z : Config N, pairKernelAverage P Z ∂(productLaw f t N) =
      ((N : ℝ) - 1) / 2 *
        (∫ z : Phase, ∫ z' : Phase, P z z' ∂(oneParticleMeasure (f t))
          ∂(oneParticleMeasure (f t))) := by
  simpa [productLaw, productMeasure] using
    smb_integral_pairKernelAverage (N := N) (μ := oneParticleMeasure (f t))
      hN hP_meas hP_bdd

/-- The same specialisation when the probability instance is stated for
`vlasovMeasure f t` (definitionally the same density measure). -/
lemma smb_integral_pairKernelAverage_vlasovMeasure
    {f : ℝ → Phase → ℝ} {t : ℝ} {N : ℕ} (hN : 1 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f t)]
    {P : Phase → Phase → ℝ} (hP_meas : Measurable (Function.uncurry P))
    (hP_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ z z' : Phase, |P z z'| ≤ C) :
    ∫ Z : Config N, pairKernelAverage P Z ∂(productLaw f t N) =
      ((N : ℝ) - 1) / 2 *
        (∫ z : Phase, ∫ z' : Phase, P z z' ∂(vlasovMeasure f t)
          ∂(vlasovMeasure f t)) := by
  haveI : IsProbabilityMeasure (oneParticleMeasure (f t)) := by
    simpa [smb_vlasovMeasure_eq_oneParticleMeasure] using
      (inferInstance : IsProbabilityMeasure (vlasovMeasure f t))
  simpa [smb_vlasovMeasure_eq_oneParticleMeasure] using
    smb_integral_pairKernelAverage_productLaw (f := f) (t := t) (N := N)
      hN hP_meas hP_bdd

end PairMoment


section IntegralBounds

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Interval-integral norm bound: if `|F s| ≤ C` on `[a,b]` and `F` is
interval integrable, then `|∫_{a}^{b} F| ≤ C (b-a)`.  This is the final
elementary step of `exactCoulomb_first_integral_bound`. -/
lemma smb_abs_intervalIntegral_le_mul_of_abs_le {F : ℝ → ℝ} {a b C : ℝ}
    (hab : a ≤ b)
    (hInt : IntervalIntegrable F volume a b)
    (hF : ∀ s ∈ Set.Icc a b, |F s| ≤ C) :
    |∫ s in a..b, F s| ≤ C * (b - a) := by
  calc
    |∫ s in a..b, F s|
        ≤ ∫ s in a..b, |F s| := intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ s in a..b, C := by
          refine intervalIntegral.integral_mono_on hab hInt.abs intervalIntegrable_const ?_
          exact hF
    _ = C * (b - a) := by
          rw [intervalIntegral.integral_const]
          simp [smul_eq_mul, mul_comm]

/-- The `[0,t]` form of the interval-integral bound:
`|∫_0^t F| ≤ C t` whenever `|F s| ≤ C` on `[0,t]` and `t ≥ 0`. -/
lemma smb_abs_intervalIntegral_zero_le_mul {F : ℝ → ℝ} {t C : ℝ}
    (ht : 0 ≤ t)
    (hInt : IntervalIntegrable F volume 0 t)
    (hF : ∀ s ∈ Set.Icc (0 : ℝ) t, |F s| ≤ C) :
    |∫ s in (0 : ℝ)..t, F s| ≤ C * t := by
  simpa using smb_abs_intervalIntegral_le_mul_of_abs_le (a := 0) (b := t) (F := F) ht hInt hF

/-- On a probability space, a bounded measurable real function is integrable. -/
lemma smb_integrable_of_abs_le {μ : Measure Ω} [IsFiniteMeasure μ] {g : Ω → ℝ} {C : ℝ}
    (hg : Measurable g) (hC : ∀ x, |g x| ≤ C) : Integrable g μ := by
  refine Integrable.of_bound hg.aestronglyMeasurable C ?_
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]
    exact hC x

end IntegralBounds

/-- **Generic first-integral closing bound.**  If a family of kernels `P s`
is uniformly bounded by `A`, the paired difference kernel `Q s` has
`L¹(μ × μ)` norm at most `B` on `[0,t]`, and the pairings are interval
integrable, then
`|∫_0^t ⟨P_s, Q_s⟩ ds| ≤ A B t`.
This is the exact final step of `exactCoulomb_first_integral_bound` once the
two frozen kernel estimates (`|P| ≤ C d^{-1}` and `‖Q‖_1 ≤ C' d`) are
supplied. -/
lemma smb_abs_integral_kernelPairing_zero_le_mul
    {μ : Measure Phase} [SFinite μ]
    {P Q : ℝ → Phase → Phase → ℝ} {t A B : ℝ}
    (ht : 0 ≤ t)
    (hP : ∀ s ∈ Set.Icc (0 : ℝ) t, ∀ z z' : Phase, |P s z z'| ≤ A)
    (hQ : ∀ s ∈ Set.Icc (0 : ℝ) t,
      Integrable (fun p : Phase × Phase => |Q s p.1 p.2|) (μ.prod μ) ∧
        ∫ p : Phase × Phase, |Q s p.1 p.2| ∂(μ.prod μ) ≤ B)
    (hPQ : ∀ s ∈ Set.Icc (0 : ℝ) t,
      Integrable (fun p : Phase × Phase => P s p.1 p.2 * Q s p.1 p.2) (μ.prod μ))
    (hInt : IntervalIntegrable (fun s => kernelPairing μ (P s) (Q s)) volume 0 t) :
    |∫ s in (0 : ℝ)..t, kernelPairing μ (P s) (Q s)| ≤ A * B * t := by
  have hF : ∀ s ∈ Set.Icc (0 : ℝ) t, |kernelPairing μ (P s) (Q s)| ≤ A * B := by
    intro s hs
    exact (smb_abs_kernelPairing_le (hP s hs) (hPQ s hs) (hQ s hs).1).trans
      (mul_le_mul_of_nonneg_left (hQ s hs).2 (le_trans (abs_nonneg _) (hP s hs 0 0)))
  calc
    |∫ s in (0 : ℝ)..t, kernelPairing μ (P s) (Q s)|
        ≤ A * B * t := by
          exact smb_abs_intervalIntegral_zero_le_mul ht hInt hF



section KernelCompositionBounds

/-- Pointwise `L¹ × L^∞` bound for a kernel composition:
if `|P| ≤ C` and every `Q`-row is integrable with `|Q|`-integral bounded by
`M`, then `|∫ w, P z w Q w z'| ≤ C M`.  This is the pointwise estimate used
for the quadratic kernels of the projection and backward error terms. -/
lemma smb_abs_kernelComposition_le {μ : Measure Phase} {P Q : Phase → Phase → ℝ} {C M : ℝ}
    (hC : 0 ≤ C)
    (hP : ∀ z w : Phase, |P z w| ≤ C)
    (hP_meas : Measurable (Function.uncurry P))
    (hQ_meas : ∀ z' : Phase, Measurable (fun w : Phase => Q w z'))
    (hQ_int : ∀ z' : Phase, Integrable (fun w : Phase => |Q w z'|) μ)
    (hQ_bound : ∀ z' : Phase, ∫ w : Phase, |Q w z'| ∂μ ≤ M) :
    ∀ z z' : Phase, |kernelComposition μ P Q z z'| ≤ C * M := by
  intro z z'
  have hIntP : Integrable (fun w : Phase => P z w * Q w z') μ := by
    have hdom : Integrable (fun w : Phase => C * |Q w z'|) μ :=
      (hQ_int z').const_mul C
    have hmeas : AEStronglyMeasurable (fun w : Phase => P z w * Q w z') μ := by
      have hcomp : Measurable (fun w : Phase => P z w) :=
        hP_meas.comp (measurable_const.prodMk measurable_id)
      exact (hcomp.mul (hQ_meas z')).aestronglyMeasurable
    refine hdom.mono' hmeas ?_
    exact Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hP z w) (abs_nonneg _)
  unfold kernelComposition
  calc
    |∫ w : Phase, P z w * Q w z' ∂μ|
        ≤ ∫ w : Phase, ‖P z w * Q w z'‖ ∂μ := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (f := fun w : Phase => P z w * Q w z') (μ := μ)
    _ = ∫ w : Phase, |P z w| * |Q w z'| ∂μ := by
          simp [Real.norm_eq_abs]
    _ ≤ ∫ w : Phase, C * |Q w z'| ∂μ := by
          refine integral_mono ?_ ((hQ_int z').const_mul C) ?_
          · simpa [Real.norm_eq_abs] using hIntP.abs
          · exact fun w => mul_le_mul_of_nonneg_right (hP z w) (abs_nonneg _)
    _ = C * ∫ w : Phase, |Q w z'| ∂μ := by rw [integral_const_mul]
    _ ≤ C * M := mul_le_mul_of_nonneg_left (hQ_bound z') hC

end KernelCompositionBounds

section GaussianLawProbability

/-- The law of the Gaussian limit pair is a probability measure. -/
lemma smb_isProbabilityMeasure_softGaussianLaw {β : ℝ → ℝ} {κ T M : ℝ}
    (L : SoftGaussianLimit β κ T M) :
    IsProbabilityMeasure (softGaussianLaw L) := by
  letI : MeasurableSpace L.Ω := L.mΩ
  haveI : IsProbabilityMeasure L.μ := L.prob
  unfold softGaussianLaw
  infer_instance

end GaussianLawProbability

end RieszChaos.ProofsB
