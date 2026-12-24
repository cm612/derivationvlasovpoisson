module

public import RieszChaos.Setting.Profile
public import RieszChaos.Setting.ParticleFlow
public import RieszChaos.Setting.Measures
public import RieszChaos.Setting.LinearisedNodes
public import RieszChaos.Setting.Empirical
public import RieszChaos.Infra.CentredL2
public import RieszChaos.Infra.Gaussian
public import RieszChaos.Infra.Isonormal
public import RieszChaos.Infra.TraceLog
public import RieszChaos.Infra.SecondChaos
public import RieszChaos.Infra.Asymptotics
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Shared process data

Time intervals, isonormal data, admissible tests, linearised propagator data,
and the basic empirical field accessors used by `FieldPath` and the headline
process/zero-density statements.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology InnerProduct InnerProductSpace ENNReal

set_option linter.style.haveILetI false

namespace RieszChaos

/-! ## Auxiliary definitions for the time horizon and regularity -/

/-- The closed time interval `[0,T]` on which the process theorem is stated
(`Coulomb-subcritical-rev1.tex`, TeX 196–209). -/
abbrev processTimeInterval (T : ℝ) : Set ℝ := Set.Icc 0 T

/-- For `T > 0`, `[0,T] ⊆ [0,T+1] = profileTimeInterval T`, so every time
appearing in `theorem_process` lies in the profile interval of `eq:base`
(TeX 106–114, 196–209). -/
lemma mem_profileTimeInterval_of_mem_processTimeInterval {T t : ℝ}
    (ht : t ∈ processTimeInterval T) : t ∈ profileTimeInterval T := by
  refine ⟨ht.1, ?_⟩
  have hle : t ≤ T := ht.2
  linarith

/-- From the exponent range `1 < α ≤ maxSubcriticalAlpha` one derives the
Riesz exponent predicate `1 < α < 3` of TeX 75 internally: this is why
`IsRieszExponent α` is not an extra hypothesis of `theorem_process`
(TeX 74–76, 141, 196–199). -/
lemma isRieszExponent_of_le_maxSubcriticalAlpha {α : ℝ} (h1 : 1 < α)
    (hmax : α ≤ maxSubcriticalAlpha) : IsRieszExponent α := by
  refine ⟨h1, ?_⟩
  rw [maxSubcriticalAlpha_eq] at hmax
  norm_num at hmax ⊢
  linarith

/-- Under `BaseProfile`, the initial product law `G_0 = f_0^{⊗N}` is a
probability measure on `Config N` (TeX 85, 93, 106–114). -/
lemma isProbabilityMeasure_initialProductLaw_of_base {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) (N : ℕ) :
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

universe u

/-! ## Packaged isonormal process -/

/-- A packaged isonormal Gaussian process on a real Hilbert space `H`
(TeX 132–138 and 184–188): a probability space `(Ω, μ)` and a map
`W : H → Ω → ℝ` satisfying `IsonormalProcess μ W`.  Existence is already
proved in `RieszChaos.Infra.Isonormal` (`exists_isonormalProcess`); this
structure is only a packaging device so that the chosen isonormal process can
appear explicitly in the destination of `theorem_process` without becoming a
headline hypothesis. -/
structure IsonormalData (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  /-- The underlying probability space `Ω` (TeX 132–138, 184–188). -/
  Ω : Type u
  /-- Measurable structure on `Ω`. -/
  [mΩ : MeasurableSpace Ω]
  /-- The probability law of the isonormal process (TeX 132–138, 184–188). -/
  μ : Measure Ω
  /-- `μ` is a probability measure. -/
  [prob : IsProbabilityMeasure μ]
  /-- The isonormal field `W : H → Ω → ℝ` (TeX 184–188). -/
  W : H → Ω → ℝ
  /-- The defining isonormal-process property. -/
  isonormal : IsonormalProcess μ W

/-- Existence of a packaged isonormal data object, obtained from the proved
`exists_isonormalProcess` (TeX 132–138, 184–188).  This is not an open node:
the isonormal process is constructed in `RieszChaos.Infra.Isonormal`. -/
theorem exists_isonormalData (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    Nonempty (IsonormalData H) := by
  obtain ⟨Ω, mΩ, μ, hμ, W, hW⟩ := exists_isonormalProcess H
  exact ⟨{ Ω := Ω, mΩ := mΩ, μ := μ, prob := hμ, W := W, isonormal := hW }⟩

/-- The chosen isonormal data object on `H`, selected from the proved
`exists_isonormalData` (TeX 132–138, 184–188). -/
noncomputable def chosenIsonormalData (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    IsonormalData H :=
  Classical.choice (exists_isonormalData H)

/-! ## Admissible time-dependent tests -/

/-- The time derivative `∂_t φ_t(z)` along the closed interval `[0,T]`,
defined as the within-interval directional derivative in the time variable at
fixed phase point `z` (TeX 198–200: tests are continuous with continuous time
derivative). -/
noncomputable def timeDerivOn (T : ℝ) (a : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) : ℝ :=
  fderivWithin ℝ (fun s : ℝ => a s z) (processTimeInterval T) t (1 : ℝ)

/-- A time-dependent test function for `theorem_process` (TeX 198–200).

The physical representative `toFun t : Phase → ℝ` and its `L²(f_0 dz)` class
`toLp t ∈ L²(f_0 dz)` are both recorded, together with:

* explicit a.e. equality `toLp t =ᵐ toFun t`;
* zero average `∫ φ_t d(f_0 dz) = 0`, encoded via `integralCLM₂`;
* joint `C¹` regularity of `(t,z) ↦ φ_t(z)` on `[0,T] × Phase`;
* uniform `C_b¹` bounds on `φ_t` and on its time derivative `∂_t φ_t`
  (i.e. uniform bounds on the values and spatial gradients of both). -/
structure ProcessTest (f : ℝ → Phase → ℝ) (T : ℝ) where
  /-- Under `eq:base`, `f_0 dz` is finite; this instance lets the zero-average
  condition use `integralCLM₂` (TeX 85, 106–114, 134–135). -/
  [finiteMeasure : IsFiniteMeasure (vlasovMeasure f 0)]
  /-- The physical representative `(t,z) ↦ φ_t(z)` (TeX 198–200). -/
  toFun : ℝ → Phase → ℝ
  /-- The `L²(f_0 dz)` class of `φ_t` at each time (TeX 169–171, 198–200). -/
  toLp : ℝ → Lp ℝ 2 (vlasovMeasure f 0)
  /-- Explicit a.e. equality of the `L²` class from `centredL2` with the
  physical representative (TeX 169–171, 198–200). -/
  ae_eq_toLp : ∀ t ∈ processTimeInterval T, toLp t =ᵐ[vlasovMeasure f 0] toFun t
  /-- Zero average of each test representative via the integration functional
  `integralCLM₂` of `RieszChaos.Infra.CentredL2` (TeX 134–135, 198–200). -/
  zero_average : ∀ t ∈ processTimeInterval T,
    integralCLM₂ (vlasovMeasure f 0) (toLp t) = 0
  /-- Joint `C¹` regularity in time and phase on `[0,T] × Phase`
  (TeX 198–200). -/
  contDiff : ContDiffOn ℝ 1 (fun p : ℝ × Phase => toFun p.1 p.2)
    (processTimeInterval T ×ˢ (Set.univ : Set Phase))
  /-- Uniform bound on the values of `φ_t` (TeX 198–200: `C_b¹` bound). -/
  bound_value : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ processTimeInterval T, ∀ z : Phase,
    |toFun t z| ≤ C
  /-- Uniform bound on the spatial gradient of `φ_t` (TeX 198–200: `C_b¹`
  bound). -/
  bound_spatial_deriv : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ processTimeInterval T, ∀ z : Phase,
    ‖fderiv ℝ (toFun t) z‖ ≤ C
  /-- The time derivative is itself `C¹` in the phase variables, so the
  `fderiv` bound below is not a junk-value condition (TeX 198–200). -/
  contDiff_time_deriv : ∀ t ∈ processTimeInterval T,
    ContDiff ℝ 1 (timeDerivOn T toFun t)
  /-- Uniform bound on the time derivative `∂_t φ_t` (TeX 198–200, 660–662:
  the tests and their time derivatives have uniformly bounded `C_b¹` norms). -/
  bound_time_deriv : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ processTimeInterval T, ∀ z : Phase,
    |timeDerivOn T toFun t z| ≤ C
  /-- Uniform bound on the spatial gradient of the time derivative `∂_t φ_t`
  (TeX 198–200, 660–662). -/
  bound_time_deriv_spatial : ∃ C : ℝ, 0 ≤ C ∧
    ∀ t ∈ processTimeInterval T, ∀ z : Phase,
      ‖fderiv ℝ (fun z' : Phase => timeDerivOn T toFun t z') z‖ ≤ C

/-- The zero test is an admissible `ProcessTest` (TeX 198–200), proving that
this hypothesis structure is non-vacuous. -/
theorem exists_processTest (f : ℝ → Phase → ℝ) (T : ℝ)
    [IsFiniteMeasure (vlasovMeasure f 0)] : Nonempty (ProcessTest f T) := by
  refine ⟨{
    toFun := fun _ _ => 0
    toLp := fun _ => 0
    ae_eq_toLp := by
      intro t ht
      filter_upwards [Lp.coeFn_zero ℝ 2 (vlasovMeasure f 0)] with x hx
      exact hx
    zero_average := by
      intro t ht
      rw [integralCLM₂_apply]
      have h := integral_congr_ae (Lp.coeFn_zero ℝ 2 (vlasovMeasure f 0))
      rw [h]
      simp
    contDiff := contDiffOn_const
    bound_value := ⟨0, le_rfl, by simp⟩
    bound_spatial_deriv := ⟨0, le_rfl, by simp⟩
    contDiff_time_deriv := by
      intro t ht
      have h : timeDerivOn T (fun _ _ => (0 : ℝ)) t = fun _ => 0 := by
        funext z
        simp [timeDerivOn]
      rw [h]
      exact contDiff_const
    bound_time_deriv := ⟨0, le_rfl, by simp [timeDerivOn]⟩
    bound_time_deriv_spatial := ⟨0, le_rfl, by simp [timeDerivOn]⟩ }⟩

/-! ## Packaged linearised Vlasov data -/

/-- Packaged data for the linearised Vlasov equation in its characteristics
frame (TeX 168–180, 184–194): the two-time characteristic family `Φ_{t,s}`,
the physical/pulled-back generator family `T_t`, and the bounded propagator
`U_{t,s}` with `U_t = U_{t,0}`, together with its action on constants and
averages. No spectral or Hilbert–Schmidt assertion is bundled here.

The propagator is stated on the full real space `Lp ℝ 2 (f_0 dz)`.  The fields
`fixesConstants` and `adjoint_fixesConstants` record that `U_t` and `U_t^*`
act as the identity on constants, which is the paper's constant extension from
`L²₀` (TeX 134–138, 169–171). Spectral resolutions of `A_t = U_t^*U_t-I`
are separate inputs to the Gaussian scalar terms, since that operator need
not be Hilbert–Schmidt at the Coulomb endpoint. -/
structure LinearisedData (α T : ℝ) (f : ℝ → Phase → ℝ) where
  /-- Under `eq:base`, `f_0 dz` is finite (indeed a probability measure), so
  the constant class lies in `L²(f_0 dz)` (TeX 85, 106–114, 134–135). -/
  [finiteMeasure : IsFiniteMeasure (vlasovMeasure f 0)]
  /-- Two-time characteristics `Φ_{t,s}` of `eq:vlasov` (TeX 88–92,
  168–171). -/
  Φ : ℝ → ℝ → Phase → Phase
  /-- The pulled-back linearised generator `T_t` as a bounded operator family
  on `L²(f_0 dz)` (TeX 172–180). -/
  Tfam : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))
  /-- The bounded two-parameter propagator `U_{t,s}` on `L²(f_0 dz)`
  (TeX 172–180). -/
  Ufam : ℝ → ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))
  /-- `Φ` is a Vlasov frame: characteristics with both pushforward and
  backward pushforward of `f_0 dz` (TeX 88–92, 168–178). -/
  frame : IsVlasovFrame α T f Φ
  /-- `U_{t,s}` is the linearised propagator with generator `T_t`
  represented by the pulled-back linearised kernels `T_t(Φ_{t,0}·, Φ_{t,0}·)`
  on `[0,T+1]` (TeX 172–180). -/
  T_continuous : ContinuousOn Tfam (profileTimeInterval T)
  propagator : IsLinearisedPropagator (profileTimeInterval T)
    (pulledBackKernel α f Φ) Tfam Ufam
  /-- `U_t = U_{t,0}` fixes constants (constant extension of the `L²₀`
  action, TeX 134–138, 169–171). -/
  fixesConstants : ∀ t ∈ profileTimeInterval T, FixesConstants (Ufam t 0)
  /-- `U_t^* = (U_{t,0})^*` fixes constants (TeX 134–138, 169–171). -/
  adjoint_fixesConstants : ∀ t ∈ profileTimeInterval T,
    FixesConstants ((Ufam t 0)†)
  /-- `U_t` preserves the average, so the centred `L²₀` frame is invariant
  (TeX 168–180). -/
  preserves_average : ∀ t ∈ profileTimeInterval T, ∀ x : Lp ℝ 2 (vlasovMeasure f 0),
    integralCLM₂ (vlasovMeasure f 0) (Ufam t 0 x) = integralCLM₂ (vlasovMeasure f 0) x
  /-- `U_t^*` preserves the average, needed for covariance and its restriction
  to `L²₀` (TeX 168–194). -/
  adjoint_preserves_average : ∀ t ∈ profileTimeInterval T, ∀ x : Lp ℝ 2 (vlasovMeasure f 0),
    integralCLM₂ (vlasovMeasure f 0) (((Ufam t 0)†) x) = integralCLM₂ (vlasovMeasure f 0) x


/-- A bounded operator on `L²(μ)` preserves the average if it preserves the
integral of every class.  This is the field-free predicate corresponding to the
`preserves_average` field of `LinearisedData`. -/
def PreservesAverage {μ : Measure Phase} [IsFiniteMeasure μ]
    (A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) : Prop :=
  ∀ x : Lp ℝ 2 μ, integralCLM₂ μ (A x) = integralCLM₂ μ x

/-- A bounded operator on `L²(μ)` kills the average if the integral of its
values vanishes for every class. -/
def KillsAverage {μ : Measure Phase} [IsFiniteMeasure μ]
    (A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) : Prop :=
  ∀ x : Lp ℝ 2 μ, integralCLM₂ μ (A x) = 0

/-- The constant class as an inner product: `⟪const c, x⟫ = c ∫ x`. -/
lemma inner_const_eq_mul_integralCLM₂ {μ : Measure Phase} [IsFiniteMeasure μ]
    (c : ℝ) (x : Lp ℝ 2 μ) :
    ⟪Lp.const 2 μ c, x⟫_ℝ = c * integralCLM₂ μ x := by
  rw [L2.inner_def, integralCLM₂_apply]
  have hfun : (fun z : Phase => ⟪(Lp.const 2 μ c : Phase → ℝ) z, (x : Phase → ℝ) z⟫_ℝ)
      =ᵐ[μ] fun z : Phase => c * (x : Phase → ℝ) z := by
    filter_upwards [Lp.coeFn_const (μ := μ) (p := 2) (c := c)] with z hz
    rw [show (Lp.const 2 μ c : Phase → ℝ) z = c by simpa using hz]
    simp [mul_comm]
  rw [integral_congr_ae hfun, integral_const_mul]

/-- If `A` preserves averages, then `A†` fixes constants. -/
lemma fixesConstants_adjoint_of_preservesAverage {μ : Measure Phase} [IsFiniteMeasure μ]
    {A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hA : PreservesAverage A) :
    FixesConstants (A†) := by
  intro c
  apply ext_inner_right ℝ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_left, inner_const_eq_mul_integralCLM₂,
    inner_const_eq_mul_integralCLM₂, hA x]

/-- `FixesConstants A` implies `PreservesAverage A†`. -/
lemma adjoint_preservesAverage_of_fixesConstants {μ : Measure Phase} [IsFiniteMeasure μ]
    {A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hA : FixesConstants A) :
    PreservesAverage (A†) := by
  intro x
  calc integralCLM₂ μ ((A†) x)
      = ⟪Lp.const 2 μ (1 : ℝ), (A†) x⟫_ℝ := by simp [integralCLM₂]
    _ = ⟪A (Lp.const 2 μ (1 : ℝ)), x⟫_ℝ := by
          rw [ContinuousLinearMap.adjoint_inner_right]
    _ = ⟪Lp.const 2 μ (1 : ℝ), x⟫_ℝ := by rw [hA (1 : ℝ)]
    _ = integralCLM₂ μ x := by simp [integralCLM₂]

/-- If a kernel represented by a bounded operator on `L²(μ)` is separately
centred and has an integrable column bound (in particular, is a Schur kernel),
then the represented operator kills the average: its range is orthogonal to
the constants. -/
lemma integralCLM₂_eq_zero_of_represents_of_schur {μ : Measure Phase}
    [IsFiniteMeasure μ] {K : Phase → Phase → ℝ} (hK : IsSchurKernel μ K)
    (hcent : IsSeparatelyCentredKernel μ K)
    {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hT : RepresentsIntegralOperator K T)
    (f : Lp ℝ 2 μ) :
    integralCLM₂ μ (T f) = 0 := by
  rw [integralCLM₂_apply]
  let g : Phase × Phase → ℝ := fun p => K p.1 p.2 * (f : Phase → ℝ) p.2
  have hf_asm : AEStronglyMeasurable (f : Phase → ℝ) μ := Lp.aestronglyMeasurable f
  have hf_comp : AEStronglyMeasurable
      (fun p : Phase × Phase => (f : Phase → ℝ) p.2) (μ.prod μ) := by
    have h := hf_asm.comp_quasiMeasurePreserving
      (MeasureTheory.Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ))
    simpa [Function.comp_def] using h
  have hg_asm : AEStronglyMeasurable g (μ.prod μ) := by
    have hKasm : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ) :=
      hK.measurable.aestronglyMeasurable
    have h := hKasm.mul hf_comp
    have h' : AEStronglyMeasurable
        (fun p : Phase × Phase => (Function.uncurry K) p * (f : Phase → ℝ) p.2) (μ.prod μ) := h
    simpa [g, Function.uncurry] using h'
  have hg_int : Integrable g (μ.prod μ) := by
    refine ⟨hg_asm, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    obtain ⟨C, hC⟩ := hK.column
    have hg_eNorm_meas : AEMeasurable (fun p : Phase × Phase => ‖g p‖ₑ) (μ.prod μ) :=
      hg_asm.eNorm
    have hKmeas_y : ∀ y : Phase, Measurable (fun x : Phase => ‖K x y‖ₑ) := by
      intro y
      have hmeas : Measurable (fun x : Phase => K x y) := by
        have h1 : Measurable (fun x : Phase => (x, y)) := measurable_id.prodMk measurable_const
        exact hK.measurable.comp h1
      exact hmeas.eNorm
    have hf_int : Integrable (f : Phase → ℝ) μ :=
      (Lp.memLp f).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hfin : ∫⁻ y : Phase, ‖(f : Phase → ℝ) y‖ₑ ∂μ < ∞ := hf_int.hasFiniteIntegral
    calc ∫⁻ p : Phase × Phase, ‖g p‖ₑ ∂(μ.prod μ)
        = ∫⁻ y : Phase, ∫⁻ x : Phase, ‖g (x, y)‖ₑ ∂μ ∂μ :=
            lintegral_prod_symm _ hg_eNorm_meas
      _ = ∫⁻ y : Phase, ∫⁻ x : Phase,
            ‖K x y‖ₑ * ‖(f : Phase → ℝ) y‖ₑ ∂μ ∂μ := by
            refine lintegral_congr_ae ?_
            filter_upwards with y
            refine lintegral_congr_ae ?_
            filter_upwards with x
            simp [g, eNorm_mul]
      _ = ∫⁻ y : Phase, (∫⁻ x : Phase, ‖K x y‖ₑ ∂μ) *
            ‖(f : Phase → ℝ) y‖ₑ ∂μ := by
            refine lintegral_congr_ae ?_
            filter_upwards with y
            exact lintegral_mul_const'' _ (hKmeas_y y).aemeasurable
      _ ≤ ∫⁻ y : Phase, (C : ℝ≥0∞) * ‖(f : Phase → ℝ) y‖ₑ ∂μ := by
            refine lintegral_mono_ae ?_
            filter_upwards [hC] with y hy
            exact mul_le_mul_left hy _
      _ = (C : ℝ≥0∞) * ∫⁻ y : Phase, ‖(f : Phase → ℝ) y‖ₑ ∂μ :=
            lintegral_const_mul' (C : ℝ≥0∞) (fun y => ‖(f : Phase → ℝ) y‖ₑ) ENNReal.coe_ne_top
      _ < ∞ := ENNReal.mul_lt_top ENNReal.coe_lt_top hfin
  have hzero : ∫ y : Phase, ∫ x : Phase, K x y * (f : Phase → ℝ) y ∂μ ∂μ = 0 := by
    have hstep : ∀ y : Phase,
        ∫ x : Phase, K x y * (f : Phase → ℝ) y ∂μ =
          (∫ x : Phase, K x y ∂μ) * (f : Phase → ℝ) y := by
      intro y
      exact integral_mul_const ((f : Phase → ℝ) y) (fun x : Phase => K x y)
    simp_rw [hstep]
    have hzero' : ∀ y : Phase, (∫ x : Phase, K x y ∂μ) * (f : Phase → ℝ) y = 0 := by
      intro y
      rw [hcent.2 y, zero_mul]
    simp [hzero']
  calc ∫ x : Phase, (T f : Phase → ℝ) x ∂μ
      = ∫ x : Phase, ∫ y : Phase, K x y * (f : Phase → ℝ) y ∂μ ∂μ :=
          integral_congr_ae (hT f)
    _ = ∫ p : Phase × Phase, g p ∂(μ.prod μ) := (integral_prod g hg_int).symm
    _ = ∫ y : Phase, ∫ x : Phase, K x y * (f : Phase → ℝ) y ∂μ ∂μ :=
          integral_prod_symm g hg_int
    _ = 0 := hzero

/-- If the generator kills constants and is norm-continuous on `[0,b]`, then
the propagator `U_{t,0}` fixes constants for every `t ∈ [0,b]`.  The proof
compares `U_{r,0} c` with the constant solution `c` of the forward integral
equation and applies Gronwall's inequality. -/
lemma fixesConstants_of_killsConstants {μ : Measure Phase} [IsFiniteMeasure μ]
    {b : ℝ} {K : ℝ → Phase → Phase → ℝ}
    {T : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    {U : ℝ → ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hU : IsLinearisedPropagator (Set.Icc 0 b) K T U)
    (hTcont : ContinuousOn T (Set.Icc 0 b))
    (hTkills : ∀ r ∈ Set.Icc 0 b, KillsConstants (T r))
    {t : ℝ} (ht : t ∈ Set.Icc 0 b) :
    FixesConstants (U t 0) := by
  intro c
  let x0 : Lp ℝ 2 μ := Lp.const 2 μ c
  have h0 : (0 : ℝ) ∈ Set.Icc 0 b := ⟨le_rfl, ht.1.trans ht.2⟩
  rcases eq_or_lt_of_le ht.1 with ht0 | htpos
  · subst ht0
    have hid := hU.identity 0 h0
    calc U 0 0 x0 = (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) x0 := by rw [hid]
      _ = x0 := rfl
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 b := Set.Icc_subset_Icc le_rfl ht.2
  have hcont_param : ContinuousOn (fun r : ℝ => T r (U r 0 x0)) (Set.Icc 0 t) := by
    have hUcont : ContinuousOn (fun r : ℝ => U r 0 x0) (Set.Icc 0 t) := by
      have hprim := intervalIntegral.continuousOn_primitive_interval'
        (hU.integrable 0 h0 t ht x0) Set.left_mem_uIcc
      rw [Set.uIcc_of_le ht.1] at hprim
      refine ((continuousOn_const (c := x0)).sub hprim).congr ?_
      intro r hr
      exact hU.integral_eq 0 h0 r (hsub hr) x0
    exact (hTcont.mono hsub).clm_apply hUcont
  let w : ℝ → Lp ℝ 2 μ := fun r =>
    (x0 - ∫ u in (0 : ℝ)..r, T u (U u 0 x0)) - x0
  have hwcont : ContinuousOn w (Set.Icc 0 t) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval'
      (hU.integrable 0 h0 t ht x0) Set.left_mem_uIcc
    rw [Set.uIcc_of_le ht.1] at hprim
    exact ((continuousOn_const.sub hprim).sub continuousOn_const)
  have hwderiv : ∀ r ∈ Set.Ico 0 t,
      HasDerivWithinAt w (-(T r) (U r 0 x0)) (Set.Ici r) r := by
    intro r hr
    have hrIcc : r ∈ Set.Icc 0 t := Set.Ico_subset_Icc_self hr
    have hrS : r ∈ Set.Icc 0 b := hsub hrIcc
    let _ : Fact (r ∈ Set.Icc 0 t) := ⟨hrIcc⟩
    have hderiv : HasDerivWithinAt (fun r : ℝ => x0 - ∫ u in (0 : ℝ)..r, T u (U u 0 x0))
        (-(T r) (U r 0 x0)) (Set.Ici r) r := by
      apply HasDerivWithinAt.mono_of_mem_nhdsWithin _
        (Icc_mem_nhdsGE_of_mem hr)
      exact (intervalIntegral.integral_hasDerivWithinAt_right
        (hU.integrable 0 h0 r hrS x0)
        (hcont_param.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r)
        (hcont_param.continuousWithinAt hrIcc)).const_sub x0
    exact hderiv.sub_const x0
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hTcont.mono hsub)
  let Kb : ℝ := max C 0
  have hKb : ∀ r ∈ Set.Icc 0 t, ‖T r‖ ≤ Kb := by
    intro r hr
    exact (hC r hr).trans (le_max_left _ _)
  have hwbound : ∀ r ∈ Set.Ico 0 t, ‖-(T r) (U r 0 x0)‖ ≤ Kb * ‖w r‖ := by
    intro r hr
    have hrIcc : r ∈ Set.Icc 0 t := Set.Ico_subset_Icc_self hr
    have hrS : r ∈ Set.Icc 0 b := hsub hrIcc
    have hw_eq : w r = U r 0 x0 - x0 := by
      simp only [w]
      rw [hU.integral_eq 0 h0 r hrS x0]
    calc ‖-(T r) (U r 0 x0)‖
        = ‖T r (U r 0 x0)‖ := norm_neg _
      _ = ‖T r ((U r 0 x0 - x0) + x0)‖ := by
            congr 2; abel
      _ = ‖T r (U r 0 x0 - x0) + T r x0‖ := by rw [map_add]
      _ = ‖T r (w r)‖ := by rw [← hw_eq, hTkills r hrS c, add_zero]
      _ ≤ ‖T r‖ * ‖w r‖ := (T r).le_opNorm _
      _ ≤ Kb * ‖w r‖ := mul_le_mul_of_nonneg_right (hKb r hrIcc) (norm_nonneg _)
  have hwzero : ∀ r ∈ Set.Icc 0 t, w r = 0 := by
    refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hwcont hwderiv ?_ hwbound
    simp [w]
  have hwt : w t = 0 := hwzero t ⟨ht.1, le_rfl⟩
  have hwt' : U t 0 x0 - x0 = 0 := by
    have hEq : w t = U t 0 x0 - x0 := by
      simp only [w]
      rw [hU.integral_eq 0 h0 t ht x0]
    rwa [hEq] at hwt
  exact sub_eq_zero.mp hwt'

/-- If the generator kills the average on `[0,b]`, then the propagator
`U_{t,0}` preserves the average for every `t ∈ [0,b]`. -/
lemma preservesAverage_of_killsAverage {μ : Measure Phase} [IsFiniteMeasure μ]
    {b : ℝ} {K : ℝ → Phase → Phase → ℝ}
    {T : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    {U : ℝ → ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hU : IsLinearisedPropagator (Set.Icc 0 b) K T U)
    (hTint : ∀ r ∈ Set.Icc 0 b, ∀ g : Lp ℝ 2 μ,
      integralCLM₂ μ (T r g) = 0)
    {t : ℝ} (ht : t ∈ Set.Icc 0 b) :
    PreservesAverage (U t 0) := by
  intro x
  have h0 : (0 : ℝ) ∈ Set.Icc 0 b := ⟨le_rfl, ht.1.trans ht.2⟩
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 b := Set.Icc_subset_Icc le_rfl ht.2
  have hint := hU.integrable 0 h0 t ht x
  have hzero : ∫ r in (0 : ℝ)..t, integralCLM₂ μ (T r (U r 0 x)) = 0 := by
    apply intervalIntegral.integral_zero_ae
    filter_upwards with r hr
    rw [Set.uIoc_of_le ht.1] at hr
    exact hTint r (hsub ⟨le_of_lt hr.1, hr.2⟩) (U r 0 x)
  have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm (integralCLM₂ μ) hint
  calc integralCLM₂ μ (U t 0 x)
      = integralCLM₂ μ (x - ∫ r in (0 : ℝ)..t, T r (U r 0 x)) := by
          rw [hU.integral_eq 0 h0 t ht x]
    _ = integralCLM₂ μ x - integralCLM₂ μ (∫ r in (0 : ℝ)..t, T r (U r 0 x)) := by
          rw [map_sub]
    _ = integralCLM₂ μ x - 0 := by rw [← hcomm, hzero]
    _ = integralCLM₂ μ x := sub_zero _

/-- All four constant-action fields of `LinearisedData`, for a fixed time
`t`, derived from propagator-only data `D` (which carries the kernel centring
and Schur fields) and the propagator integral equation. -/
theorem LinearisedPropagatorData.fixesConstants_and_adjoint
    {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedPropagatorData α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    FixesConstants (D.Ufam t 0) ∧ FixesConstants ((D.Ufam t 0)†) ∧
      PreservesAverage (D.Ufam t 0) ∧ PreservesAverage ((D.Ufam t 0)†) := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  have hcentred := D.kernel_centred
  have hschur := D.kernel_schur
  have hkill : ∀ r ∈ profileTimeInterval T, KillsConstants (D.Tfam r) := fun r hr =>
    RepresentsIntegralOperator.killsConstants (hcentred r hr) (D.propagator.represents r hr)
  have hint : ∀ r ∈ profileTimeInterval T, ∀ g : Lp ℝ 2 (vlasovMeasure f 0),
      integralCLM₂ (vlasovMeasure f 0) (D.Tfam r g) = 0 := by
    intro r hr g
    exact integralCLM₂_eq_zero_of_represents_of_schur (hschur r hr) (hcentred r hr)
      (D.propagator.represents r hr) g
  have hfix : FixesConstants (D.Ufam t 0) :=
    fixesConstants_of_killsConstants (b := T + 1) D.propagator D.T_continuous hkill ht
  have havg : PreservesAverage (D.Ufam t 0) :=
    preservesAverage_of_killsAverage (b := T + 1) D.propagator hint ht
  exact ⟨hfix, fixesConstants_adjoint_of_preservesAverage havg, havg,
    adjoint_preservesAverage_of_fixesConstants hfix⟩

/-- The constructor `LinearisedPropagatorData → LinearisedData`: it derives the
four constant-action fields from the propagator integral equation, kernel
centring and the finite Schur bounds carried by `D`. -/
noncomputable def LinearisedData.ofPropagatorData
    {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedPropagatorData α T f) :
    LinearisedData α T f where
  finiteMeasure := D.finiteMeasure
  Φ := D.Φ
  Tfam := D.Tfam
  Ufam := D.Ufam
  frame := D.frame
  T_continuous := D.T_continuous
  propagator := D.propagator
  fixesConstants := by
    intro t ht
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    have hcentred := D.kernel_centred
    exact fixesConstants_of_killsConstants (b := T + 1) D.propagator D.T_continuous
      (fun r hr => RepresentsIntegralOperator.killsConstants (hcentred r hr)
        (D.propagator.represents r hr)) ht
  adjoint_fixesConstants := by
    intro t ht
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    have hcentred := D.kernel_centred
    have hschur := D.kernel_schur
    have hTint : ∀ r ∈ profileTimeInterval T, ∀ g : Lp ℝ 2 (vlasovMeasure f 0),
        integralCLM₂ (vlasovMeasure f 0) (D.Tfam r g) = 0 := by
      intro r hr g
      exact integralCLM₂_eq_zero_of_represents_of_schur (hschur r hr) (hcentred r hr)
        (D.propagator.represents r hr) g
    exact fixesConstants_adjoint_of_preservesAverage
      (preservesAverage_of_killsAverage (b := T + 1) D.propagator hTint ht)
  preserves_average := by
    intro t ht
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    have hcentred := D.kernel_centred
    have hschur := D.kernel_schur
    have hTint : ∀ r ∈ profileTimeInterval T, ∀ g : Lp ℝ 2 (vlasovMeasure f 0),
        integralCLM₂ (vlasovMeasure f 0) (D.Tfam r g) = 0 := by
      intro r hr g
      exact integralCLM₂_eq_zero_of_represents_of_schur (hschur r hr) (hcentred r hr)
        (D.propagator.represents r hr) g
    exact preservesAverage_of_killsAverage (b := T + 1) D.propagator hTint ht
  adjoint_preserves_average := by
    intro t ht
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    have hcentred := D.kernel_centred
    exact adjoint_preservesAverage_of_fixesConstants
      (fixesConstants_of_killsConstants (b := T + 1) D.propagator D.T_continuous
        (fun r hr => RepresentsIntegralOperator.killsConstants (hcentred r hr)
          (D.propagator.represents r hr)) ht)

/-- Existence of linearised Vlasov data, obtained by applying
`LinearisedData.ofPropagatorData` to `exists_linearisedPropagatorData`.
The only remaining proof dependency is that propagator-existence node;
there is no separate existence proof hole for the constant/average fields. -/
theorem exists_linearisedData {T : ℝ} {f : ℝ → Phase → ℝ} {α : ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f) :
    Nonempty (LinearisedData α T f) := by
  have hα : IsRieszExponent α := isRieszExponent_of_le_maxSubcriticalAlpha hα1 hαmax
  obtain ⟨D⟩ := exists_linearisedPropagatorData hα hbase
  exact ⟨LinearisedData.ofPropagatorData D⟩

/-- **Open operator node (the covariance defect, stated once).** Under the
hypotheses of `theo:main`, `A_t = U_t^*U_t-I` is Hilbert–Schmidt,
self-adjoint, and `I + A_t = U_t^*U_t` is strictly positive. -/
theorem A_t_hilbertSchmidt_selfAdjoint_positive {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (D : LinearisedData α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    IsHilbertSchmidt (A_t D.Ufam t) ∧ IsSelfAdjoint (A_t D.Ufam t) ∧
      IsStrictlyPositive (1 + A_t D.Ufam t) := by
  sorry

/-- Spectral resolutions are supplied separately from `LinearisedData` by
`A_t_hilbertSchmidt_selfAdjoint_positive` and the generic spectral theorem. -/
theorem exists_A_t_spectralResolution {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (D : LinearisedData α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Nonempty (HasSpectralResolution (A_t D.Ufam t)) := by
  obtain ⟨hHS, hsa, hpos⟩ := A_t_hilbertSchmidt_selfAdjoint_positive
    hα1 hαmax hbase hstrong D ht
  exact exists_hasSpectralResolution _ hHS hsa hpos

/-- The time-`t` empirical field value along a flow family,
`X_{N,t}(a)(Z) = N^{-1/2} ∑_i a(Φ_{0,t}(S_t Z)_i)`, written through the
existing `pulledBackEmpiricalField` interface of `RieszChaos.Setting.Empirical`
with `Φ_{0,t} = backwardCharacteristic Φ t` (TeX 168–171, 181–182). -/
noncomputable def processFieldAt {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f) {N : ℕ} (S : ℝ → Config N → Config N)
    (t : ℝ) (a : Phase → ℝ) (Z : Config N) : ℝ :=
  pulledBackEmpiricalField (backwardCharacteristic D.Φ) t a (S t Z)

/-- The `Λ_{N,t}` path log-likelihood
`∑_i (log f_in(z_i(0)) − log f_t(z_i(t)))` of `eq:log` (TeX 97–100),
evaluated by the existing `pathLogRatio` interface of
`RieszChaos.Setting.Measures`. -/
noncomputable def processLambdaAt {N : ℕ} (S : ℝ → Config N → Config N)
    (f : ℝ → Phase → ℝ) (t : ℝ) (Z : Config N) : ℝ :=
  pathLogRatio S f (f 0) t Z

/-- The adjoint-propagated test class `U_t^* φ_t = (U_{t,0})^*(φ_t)` in
`L²(f_0 dz)` (TeX 169–171, 184–194, 207–208). -/
noncomputable def adjointTestClass {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f) (φ : ProcessTest f T) (t : ℝ) :
    Lp ℝ 2 (vlasovMeasure f 0) :=
  ((U_t D.Ufam t)†) (φ.toLp t)


end RieszChaos
