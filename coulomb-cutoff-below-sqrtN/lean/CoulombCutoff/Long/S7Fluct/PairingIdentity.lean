module

public import CoulombCutoff.Long.S7Fluct.Adjoint
public import CoulombCutoff.Long.S7Fluct.ShearAux
public import CoulombCutoff.Long.S7Fluct.ConvergenceAux
public import Mathlib.Analysis.Fourier.Inversion

/-!
# `𝒴_N(t)` represents the duality definition (rev3 L302-310)

Proves `hNegPairing_linFluctElement` (moved verbatim from `Long/S1Intro/FluctDefs.lean`, its only
consumer being `Long/S7Fluct/OneParticle.lean`; B.1.13): the element `linFluctElement` of
`H^{-r}(ℝ⁶)` built from the Fourier transform `ξ ↦ ⟨𝒴_N(t), e^{-i⟨ξ,·⟩}⟩` pairs with a smooth
compactly supported real test function `φ` to `⟨𝒴_N(t), φ⟩ = ⟨𝒵_N(0), b_0^{t,φ}⟩`.

Route: `hNegPairing u φ = (2π)^{-6} Re ∫ û conj(φ̂) dξ` (definition, on the Fourier side), with
`û = linFluctFourier` `volume`-a.e. once `linFluctFourier ∈ L²((1 + |ξ|²)^{-r} dξ)`
(`linFluctFourier_memLp`, which is `memLp_linFluctFourier` of `ShearAux.lean`; `hNegWeight r` and
`volume` have the same null sets), and the Fourier side identity
`linFluctPairing_eq_fourier_integral`.

Lean route for `linFluctPairing_eq_fourier_integral` (differs from the superposition argument in
its docstring): (i) real Fourier inversion for `φ ∈ C_c^∞(ℝ⁶)`,
`φ(w) = (2π)^{-6} ∫ (Re φ̂(ξ) cos⟨ξ,w⟩ - Im φ̂(ξ) sin⟨ξ,w⟩) dξ` (`phaseFourier_inversion_re`, from
Mathlib's `Integrable.fourierInv_fourier_eq` on `WithLp 2 (Pos × Pos)`), with `φ̂ ∈ L¹`
(`integrable_phaseFourier`, from `phaseFourier_decay`);
(ii) integrated against a finite measure by Fubini (`integral_eq_phaseFourier_integral`);
(iii) applied to the two measures of the representation `b_0^{t,ζ}(z) = ∫ ζ dμ⁺_z - ∫ ζ dμ⁻_z`
(`adjoint_signed_kernel`, rev3 L2258-2263), which gives for every `z`
`b_0^{t,φ}(z) = (2π)^{-6} ∫ (Re φ̂ b_0^{t,cos⟨ξ,·⟩}(z) - Im φ̂ b_0^{t,sin⟨ξ,·⟩}(z)) dξ`
(`adjoint_zero_eq_phaseFourier_integral`); (iv) summed over the particles and integrated against
`f_0 dz`, Fubini in `(ξ, z)` (joint measurability from separate continuity,
`measurable_uncurry_of_continuous_of_measurable`; bound `2 C |φ̂(ξ)|` from
`IsAdjointFamily.abs_le`). Uniqueness of the adjoint solutions enters only through
`adjoint_signed_kernel` and `IsAdjointFamily.abs_le`.

Differs from the paper: the paper defines `𝒴_N(t)` by duality and does not separate these steps.

Main declarations: `linFluctFourier_memLp`, `phaseFourier_inversion_re`,
`integral_eq_phaseFourier_integral`, `adjoint_zero_eq_phaseFourier_integral`,
`linFluctPairing_eq_fourier_integral`, `hNegPairing_linFluctElement`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **`𝒴_N(t)` lies in `H^{-r}`** (B.1.13 leaf; risk M-H): for `r > 3`, the Fourier transform
`ξ ↦ ⟨𝒴_N(t), cos⟨ξ,·⟩⟩ - i ⟨𝒴_N(t), sin⟨ξ,·⟩⟩` is in `L²((1 + |ξ|²)^{-r} dξ)`. Informal proof:
by `adjoint_bounds` and `adjoint_unique`, `b_0^{t,cos⟨ξ,·⟩}` coincides with the solution of
`adjoint_bounds`, so `|b_0^{t,cos⟨ξ,·⟩}| ≤ C` uniformly in `ξ` (sup bound `C · M`, `M = 1`), and
likewise for `sin`; hence `|linFluctFourier ξ| ≤ 4 C √N`. Measurability in `ξ`: by uniqueness
`b_0^{t,ζ}(z)` depends only on `ζ`, and it depends continuously on `ζ ∈ C²_b` (linearity and the
`C²_b` estimate of `adjoint_bounds` for differences, localised: `cos⟨ξ',·⟩ → cos⟨ξ,·⟩` locally
uniformly with derivatives, plus finite speed of the characteristics on `[0, T]`), so
`ξ ↦ linFluctFourier ξ` is continuous. Finally `∫ (1 + |ξ|²)^{-r} dξ < ∞` on `ℝ⁶` for `r > 3`.
Lean proof: this is `memLp_linFluctFourier` (`ShearAux.lean`; continuity in `ξ` there comes from
`adjoint_signed_kernel`). -/
theorem linFluctFourier_memLp {r : ℝ} (hr : 3 < r) {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ))
    {T : ℝ} (hT : 0 < T) {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hfin : IsLongDatum W n fin)
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin)
    {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ} (hb : IsAdjointFamily ω f T b)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {N : ℕ} (Z₀ : Config N) :
    MemLp (linFluctFourier f b t Z₀) 2 (hNegWeight r) :=
  memLp_linFluctFourier hr hω hT hfin hf hf0 hb ht Z₀

/-- `φ̂ ∈ L¹(ℝ⁶)` for `φ ∈ C_c^∞(ℝ⁶)` (B.1.13 helper): `|φ̂(ξ)| ≤ C (1 + |ξ|²)^{-4}`
(`phaseFourier_decay`), integrable on `ℝ⁶` (`isFiniteMeasure_hNegWeight`, `r = 4 > 3`). -/
theorem integrable_phaseFourier {φ : Phase → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ) :
    Integrable (phaseFourier φ) := by
  obtain ⟨C, hC⟩ := phaseFourier_decay hφ hφc 4
  have hfin := isFiniteMeasure_hNegWeight (r := 4) (by norm_num)
  have hgm : Measurable (fun ξ : Phase => (1 + phaseNormSq ξ) ^ (-(4 : ℝ))) := by
    unfold phaseNormSq; fun_prop
  have hpos : ∀ ξ : Phase, 0 < 1 + phaseNormSq ξ := fun ξ => by
    unfold phaseNormSq; positivity
  have hg : Integrable (fun ξ : Phase => (1 + phaseNormSq ξ) ^ (-(4 : ℝ))) := by
    refine ⟨hgm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ξ => (Real.rpow_pos_of_pos (hpos ξ) _).le)]
    have h := hfin.measure_univ_lt_top
    rwa [hNegWeight, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  refine (hg.const_mul C).mono' (continuous_phaseFourier hφ.continuous hφc).aestronglyMeasurable
    (ae_of_all _ fun ξ => ?_)
  have h1 := hC ξ
  have hp4 : (0 : ℝ) < (1 + phaseNormSq ξ) ^ 4 := pow_pos (hpos ξ) 4
  rw [Real.rpow_neg (hpos ξ).le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    ← div_eq_mul_inv, le_div_iff₀ hp4]
  exact h1

open scoped FourierTransform in
/-- **Real Fourier inversion on `ℝ⁶`** (B.1.13 helper). For `φ` smooth, compactly
supported and real, `φ(w) = (2π)^{-6} ∫ (Re φ̂(ξ) cos⟨ξ,w⟩ - Im φ̂(ξ) sin⟨ξ,w⟩) dξ`, `φ̂` the
`phaseFourier` convention `∫ e^{-i⟨ξ,z⟩} φ(z) dz`. Informal proof: complex inversion
`φ(w) = (2π)^{-6} ∫ e^{i⟨ξ,w⟩} φ̂(ξ) dξ`, then real parts (`φ` real,
`Re(e^{iθ} a) = cos θ Re a - sin θ Im a`, `φ̂ ∈ L¹` by `integrable_phaseFourier`). The complex
inversion is Mathlib's `MeasureTheory.Integrable.fourierInv_fourier_eq` on the inner product space
`V = WithLp 2 (Pos × Pos)` (inner product `⟨ξ_x, z_x⟩ + ⟨ξ_v, z_v⟩`), transported along the
volume-preserving `WithLp.toLp 2` (`WithLp.volume_preserving_toLp`), with
`φ̂(ξ) = 𝓕 g (toLp ((2π)⁻¹ • ξ))` for `g = φ ∘ ofLp` (`𝓕` uses `e^{-2πi⟨·,·⟩}`) and the change
of variables `ξ = 2π η` (`MeasureTheory.Measure.integral_comp_smul`, `finrank ℝ Phase = 6`);
`𝓕 g ∈ L¹` from `integrable_phaseFourier` by the same two transports. -/
theorem phaseFourier_inversion_re {φ : Phase → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ) (w : Phase) :
    φ w = (2 * Real.pi) ^ (-(6 : ℝ)) *
      ∫ ξ, ((phaseFourier φ ξ).re * cosTest ξ w - (phaseFourier φ ξ).im * sinTest ξ w) := by
  have hvol : (volume : Measure Phase).IsAddHaarMeasure :=
    inferInstanceAs (Measure.prod (volume : Measure Pos) (volume : Measure Pos)).IsAddHaarMeasure
  have hdim : Module.finrank ℝ Phase = 6 := by
    simp [Module.finrank_prod, finrank_euclideanSpace]
  have hP : MeasurePreserving (WithLp.toLp 2 : Phase → WithLp 2 (Pos × Pos)) :=
    WithLp.volume_preserving_toLp Pos Pos
  have hE : MeasurableEmbedding (WithLp.toLp 2 : Phase → WithLp 2 (Pos × Pos)) :=
    (MeasurableEquiv.toLp 2 (Pos × Pos)).measurableEmbedding
  have hQ : MeasurePreserving (WithLp.ofLp : WithLp 2 (Pos × Pos) → Phase) :=
    WithLp.volume_preserving_ofLp Pos Pos
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  set g : WithLp 2 (Pos × Pos) → ℂ := fun v => (φ (WithLp.ofLp v) : ℂ) with hg
  have hFint := integrable_phaseFourier hφ hφc
  have hFg : ∀ u : WithLp 2 (Pos × Pos),
      𝓕 g u = phaseFourier φ ((2 * Real.pi) • WithLp.ofLp u) := by
    intro u
    rw [Real.fourier_eq, ← hP.integral_comp hE]
    unfold phaseFourier
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [hg, WithLp.prod_inner_apply, phaseChar, Circle.smul_def,
      Real.fourierChar_apply, smul_eq_mul, Prod.smul_fst, Prod.smul_snd, real_inner_smul_left]
    congr 1
    rw [real_inner_comm z.1, real_inner_comm z.2]
    push_cast
    ring_nf
  have hgc : Continuous g := by
    simp only [hg]
    fun_prop
  have hFgint : Integrable (𝓕 g) := by
    have h1 : Integrable (fun ξ : Phase => phaseFourier φ ((2 * Real.pi) • ξ)) :=
      hFint.comp_smul hpi.ne'
    have e : 𝓕 g = (fun ξ : Phase => phaseFourier φ ((2 * Real.pi) • ξ)) ∘ WithLp.ofLp :=
      funext hFg
    rw [e]
    exact (hQ.integrable_comp h1.aestronglyMeasurable).2 h1
  have hgint : Integrable g := by
    have h1 : Integrable (fun z : Phase => (φ z : ℂ)) :=
      (hφ.continuous.integrable_of_hasCompactSupport hφc).ofReal
    exact (hQ.integrable_comp h1.aestronglyMeasurable).2 h1
  have hinv := hgint.fourierInv_fourier_eq hFgint (v := WithLp.toLp 2 w) hgc.continuousAt
  rw [Real.fourierInv_eq, ← hP.integral_comp hE] at hinv
  simp only [hFg] at hinv
  set H : Phase → ℂ := fun η => 𝐞 (inner ℝ (WithLp.toLp 2 η) (WithLp.toLp 2 w)) •
    phaseFourier φ ((2 * Real.pi) • η) with hH
  have hcv := Measure.integral_comp_smul (volume : Measure Phase) H (2 * Real.pi)⁻¹
  rw [hdim] at hcv
  set E : Phase → ℂ := fun ξ =>
    Complex.exp (((inner ℝ ξ.1 w.1 + inner ℝ ξ.2 w.2 : ℝ) : ℂ) * Complex.I) with hEdef
  have hHξ : ∀ ξ, H ((2 * Real.pi)⁻¹ • ξ) = E ξ * phaseFourier φ ξ := by
    intro ξ
    simp only [hH, hEdef, smul_smul, mul_inv_cancel₀ hpi.ne', one_smul, Circle.smul_def,
      Real.fourierChar_apply, WithLp.prod_inner_apply, Prod.smul_fst,
      Prod.smul_snd, real_inner_smul_left, smul_eq_mul]
    congr 2
    push_cast
    field_simp
  have hinv' : ∫ η, H η = (φ w : ℂ) := hinv
  have hk : (2 * Real.pi) ^ (-(6 : ℝ)) * |((2 * Real.pi)⁻¹ ^ 6)⁻¹| = 1 := by
    rw [inv_pow, inv_inv, abs_of_pos (by positivity), Real.rpow_neg hpi.le,
      show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact inv_mul_cancel₀ (by positivity)
  have hcomplex : (φ w : ℂ) =
      (((2 * Real.pi) ^ (-(6 : ℝ)) : ℝ) : ℂ) * ∫ ξ, E ξ * phaseFourier φ ξ := by
    rw [← hinv']
    simp_rw [← hHξ]
    rw [hcv, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, hk, Complex.ofReal_one,
      one_mul]
  have hFc := continuous_phaseFourier hφ.continuous hφc
  have hEc : Continuous E := by
    simp only [hEdef]
    fun_prop
  have hEint : Integrable (fun ξ => E ξ * phaseFourier φ ξ) := by
    refine hFint.norm.mono' (hEc.mul hFc).aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
    rw [norm_mul, hEdef, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hre : ∀ ξ, (E ξ * phaseFourier φ ξ).re =
      (phaseFourier φ ξ).re * cosTest ξ w - (phaseFourier φ ξ).im * sinTest ξ w := by
    intro ξ
    simp only [hEdef, cosTest, sinTest, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    ring
  have h := congrArg Complex.re hcomplex
  rw [Complex.ofReal_re, Complex.re_ofReal_mul] at h
  have h2 := integral_re hEint
  simp only [RCLike.re_to_complex] at h2
  rw [h, ← h2]
  simp_rw [hre]

/-- A smooth compactly supported test lies in a `C²_b` ball (B.1.13 helper; same statement as
`isC2Bounded_of_contDiff_hasCompactSupport` of `OneParticle.lean`, which is downstream). -/
theorem exists_isC2Bounded_of_testFunction {ψ : Phase → ℝ}
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hψc : HasCompactSupport ψ) :
    ∃ Λ : ℝ, IsC2Bounded Λ ψ := by
  have hb : ∀ k : ℕ, ∃ C, ∀ z, ‖iteratedFDeriv ℝ k ψ z‖ ≤ C := fun k =>
    (hψc.iteratedFDeriv k).exists_bound_of_continuous
      (hψ.continuous_iteratedFDeriv (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)))
  obtain ⟨C0, h0⟩ := hb 0
  obtain ⟨C1, h1⟩ := hb 1
  obtain ⟨C2, h2⟩ := hb 2
  refine ⟨max C0 (max C1 C2), hψ.of_le (WithTop.coe_le_coe.2 (le_top : ((2 : ℕ) : ℕ∞) ≤ ⊤)),
    fun k hk z => ?_⟩
  interval_cases k
  · exact (h0 z).trans (le_max_left _ _)
  · exact (h1 z).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (h2 z).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- `cos⟨ξ,·⟩` is integrable against a finite measure (B.1.13 helper). -/
theorem integrable_cosTest (m : Measure Phase) [IsFiniteMeasure m] (ξ : Phase) :
    Integrable (cosTest ξ) m :=
  (integrable_const (1 : ℝ)).mono'
    (continuous_cosTest_uncurry.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact abs_cosTest_le_one ξ w)

/-- `sin⟨ξ,·⟩` is integrable against a finite measure (B.1.13 helper). -/
theorem integrable_sinTest (m : Measure Phase) [IsFiniteMeasure m] (ξ : Phase) :
    Integrable (sinTest ξ) m :=
  (integrable_const (1 : ℝ)).mono'
    (continuous_sinTest_uncurry.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact abs_sinTest_le_one ξ w)

/-- Joint integrability of `(w, ξ) ↦ Re φ̂(ξ) cos⟨ξ,w⟩ - Im φ̂(ξ) sin⟨ξ,w⟩` for `m ⊗ dξ`, `m`
finite (B.1.13 helper; bound `2 |φ̂(ξ)|`). -/
theorem integrable_phaseFourier_cosSin_prod {φ : Phase → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ)
    (m : Measure Phase) [IsFiniteMeasure m] :
    Integrable (fun p : Phase × Phase => (phaseFourier φ p.2).re * cosTest p.2 p.1 -
      (phaseFourier φ p.2).im * sinTest p.2 p.1) (m.prod volume) := by
  have hF := integrable_phaseFourier hφ hφc
  have hc := continuous_phaseFourier hφ.continuous hφc
  have hbound : Integrable (fun p : Phase × Phase => (1 : ℝ) * (2 * ‖phaseFourier φ p.2‖))
      (m.prod volume) :=
    (integrable_const (1 : ℝ)).mul_prod (hF.norm.const_mul 2)
  refine hbound.mono' ?_ (ae_of_all _ fun p => ?_)
  · have h1 := continuous_cosTest_uncurry.comp (continuous_snd.prodMk continuous_fst)
    have h2 := continuous_sinTest_uncurry.comp (continuous_snd.prodMk continuous_fst)
    exact (((Complex.continuous_re.comp (hc.comp continuous_snd)).mul h1).sub
      ((Complex.continuous_im.comp (hc.comp continuous_snd)).mul h2)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, one_mul]
    have h1 := abs_cosTest_le_one p.2 p.1
    have h2 := abs_sinTest_le_one p.2 p.1
    have h3 := Complex.abs_re_le_norm (phaseFourier φ p.2)
    have h4 := Complex.abs_im_le_norm (phaseFourier φ p.2)
    have h5 := norm_nonneg (phaseFourier φ p.2)
    calc |(phaseFourier φ p.2).re * cosTest p.2 p.1 - (phaseFourier φ p.2).im * sinTest p.2 p.1|
        ≤ |(phaseFourier φ p.2).re * cosTest p.2 p.1| +
          |(phaseFourier φ p.2).im * sinTest p.2 p.1| := abs_sub _ _
      _ ≤ ‖phaseFourier φ p.2‖ * 1 + ‖phaseFourier φ p.2‖ * 1 := by
          rw [abs_mul, abs_mul]
          exact add_le_add (mul_le_mul h3 h1 (abs_nonneg _) h5)
            (mul_le_mul h4 h2 (abs_nonneg _) h5)
      _ = 2 * ‖phaseFourier φ p.2‖ := by ring

/-- Linearity of the `w`-integral of the inversion integrand against a finite measure (B.1.13
helper). -/
theorem integral_phaseFourier_cosSin {φ : Phase → ℝ} (m : Measure Phase) [IsFiniteMeasure m]
    (ξ : Phase) :
    ∫ w, ((phaseFourier φ ξ).re * cosTest ξ w - (phaseFourier φ ξ).im * sinTest ξ w) ∂m =
      (phaseFourier φ ξ).re * ∫ w, cosTest ξ w ∂m -
        (phaseFourier φ ξ).im * ∫ w, sinTest ξ w ∂m := by
  rw [integral_sub ((integrable_cosTest m ξ).const_mul _) ((integrable_sinTest m ξ).const_mul _),
    integral_const_mul, integral_const_mul]

/-- `ξ ↦ Re φ̂(ξ) ∫ cos⟨ξ,·⟩ dm - Im φ̂(ξ) ∫ sin⟨ξ,·⟩ dm` is integrable, `m` finite (B.1.13
helper). -/
theorem integrable_phaseFourier_cosSin {φ : Phase → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ)
    (m : Measure Phase) [IsFiniteMeasure m] :
    Integrable (fun ξ => (phaseFourier φ ξ).re * ∫ w, cosTest ξ w ∂m -
      (phaseFourier φ ξ).im * ∫ w, sinTest ξ w ∂m) := by
  have h := (integrable_phaseFourier_cosSin_prod hφ hφc m).integral_prod_right
  refine h.congr (ae_of_all _ fun ξ => ?_)
  exact integral_phaseFourier_cosSin m ξ

/-- **Fourier inversion against a finite measure** (B.1.13): for `m` finite and `φ ∈ C_c^∞`,
`∫ φ dm = (2π)^{-6} ∫ (Re φ̂(ξ) ∫ cos⟨ξ,·⟩ dm - Im φ̂(ξ) ∫ sin⟨ξ,·⟩ dm) dξ`
(`phaseFourier_inversion_re` and Fubini). -/
theorem integral_eq_phaseFourier_integral {φ : Phase → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ)
    (m : Measure Phase) [IsFiniteMeasure m] :
    ∫ w, φ w ∂m = (2 * Real.pi) ^ (-(6 : ℝ)) *
      ∫ ξ, ((phaseFourier φ ξ).re * ∫ w, cosTest ξ w ∂m -
        (phaseFourier φ ξ).im * ∫ w, sinTest ξ w ∂m) := by
  have hP := integrable_phaseFourier_cosSin_prod hφ hφc m
  calc ∫ w, φ w ∂m = ∫ w, ((2 * Real.pi) ^ (-(6 : ℝ)) *
        ∫ ξ, ((phaseFourier φ ξ).re * cosTest ξ w - (phaseFourier φ ξ).im * sinTest ξ w)) ∂m :=
        integral_congr_ae (ae_of_all _ fun w => phaseFourier_inversion_re hφ hφc w)
    _ = (2 * Real.pi) ^ (-(6 : ℝ)) * ∫ w,
        (∫ ξ, ((phaseFourier φ ξ).re * cosTest ξ w - (phaseFourier φ ξ).im * sinTest ξ w)) ∂m :=
        integral_const_mul _ _
    _ = (2 * Real.pi) ^ (-(6 : ℝ)) * ∫ ξ,
        ∫ w, ((phaseFourier φ ξ).re * cosTest ξ w - (phaseFourier φ ξ).im * sinTest ξ w) ∂m := by
        rw [integral_integral_swap (f := fun w ξ => (phaseFourier φ ξ).re * cosTest ξ w -
          (phaseFourier φ ξ).im * sinTest ξ w) hP]
    _ = _ := by
        congr 1
        exact integral_congr_ae (ae_of_all _ fun ξ => integral_phaseFourier_cosSin m ξ)

/-- **The adjoint solution at `s = 0` on the Fourier side** (B.1.13, rev3 L2258-2263): for every
`z`, `b_0^{t,φ}(z) = (2π)^{-6} ∫ (Re φ̂(ξ) b_0^{t,cos⟨ξ,·⟩}(z) - Im φ̂(ξ) b_0^{t,sin⟨ξ,·⟩}(z)) dξ`,
from the finite-measure representation `adjoint_signed_kernel` and
`integral_eq_phaseFourier_integral` for its two measures. -/
theorem adjoint_zero_eq_phaseFourier_integral {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ))
    {T : ℝ} (hT : 0 < T) {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hfin : IsLongDatum W n fin)
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin)
    {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ} (hb : IsAdjointFamily ω f T b)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {φ : Phase → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ) (z : Phase) :
    b t φ 0 z = (2 * Real.pi) ^ (-(6 : ℝ)) *
      ∫ ξ, ((phaseFourier φ ξ).re * b t (cosTest ξ) 0 z -
        (phaseFourier φ ξ).im * b t (sinTest ξ) 0 z) := by
  obtain ⟨C, -, hK⟩ := adjoint_signed_kernel ω hω T hT W n fin hfin
  obtain ⟨μp, μn, hp, hn, -, hrep⟩ := hK f hf hf0 b hb t ht z
  rw [hrep φ (exists_isC2Bounded_of_testFunction hφ hφc),
    integral_eq_phaseFourier_integral hφ hφc μp, integral_eq_phaseFourier_integral hφ hφc μn,
    ← mul_sub, ← integral_sub (integrable_phaseFourier_cosSin hφ hφc μp)
      (integrable_phaseFourier_cosSin hφ hφc μn)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp only [hrep _ (isC2Bounded_cosTest ξ), hrep _ (isC2Bounded_sinTest ξ)]
  ring

/-- **Duality on the Fourier side** (B.1.13 leaf; risk H): for a smooth compactly supported real
`φ`, `(2π)^{-6} Re ∫ 𝒴̂(ξ) conj(φ̂(ξ)) dξ = ⟨𝒵_N(0), b_0^{t,φ}⟩`. Informal proof: with
`a(ξ) = ⟨𝒴_N(t), cos⟨ξ,·⟩⟩`, `c(ξ) = ⟨𝒴_N(t), sin⟨ξ,·⟩⟩` real and
`φ̂ = ∫ (cos - i sin) φ`, the integrand has real part `a Re φ̂ - c Im φ̂`. Fourier inversion for
`φ ∈ C_c^∞(ℝ⁶)`: `φ = (2π)^{-6} ∫ (Re φ̂(ξ) cos⟨ξ,·⟩ - Im φ̂(ξ) sin⟨ξ,·⟩) dξ`, with `φ̂` Schwartz.
Superposition: `s ↦ (2π)^{-6} ∫ (Re φ̂(ξ) b_s^{t,cos⟨ξ,·⟩} - Im φ̂(ξ) b_s^{t,sin⟨ξ,·⟩}) dξ` solves
`eq:adjoint` with final datum `φ` and `C²_b` bounds (differentiation under the integral, using the
`C²_b` bound `C (1 + |ξ|)²` of `adjoint_bounds` and the decay of `φ̂`), so it is `b_s^{t,φ}`
(`adjoint_unique`) on `(-1, T+1) ∋ 0`. Then `⟨𝒵_N(0), ·⟩` (finite sum and an integral against
`f_0`) commutes with the `ξ`-integral (Fubini; all bounds uniform in `ξ`). Lean route (module
docstring): superposition is replaced by the finite-measure representation
`adjoint_signed_kernel` (`adjoint_zero_eq_phaseFourier_integral`), then Fubini in `(ξ, z)`, with
the Fourier inversion `phaseFourier_inversion_re`. -/
theorem linFluctPairing_eq_fourier_integral {r : ℝ} (hr : 3 < r) {ω : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ))
    {T : ℝ} (hT : 0 < T) {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hfin : IsLongDatum W n fin)
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin)
    {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ} (hb : IsAdjointFamily ω f T b)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {φ : Phase → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ) {N : ℕ}
    (Z₀ : Config N) :
    (2 * Real.pi) ^ (-(6 : ℝ)) *
        (∫ ξ, linFluctFourier f b t Z₀ ξ * (starRingEnd ℂ) (phaseFourier φ ξ)).re =
      linFluctPairing f b t φ Z₀ := by
  obtain ⟨C, -, hbd⟩ := hb.abs_le hω hT hfin hf hf0
  have : IsFiniteMeasure (vlasovMeasure f 0) := isFiniteMeasure_vlasovMeasure (hf.integrable 0)
  have hF := integrable_phaseFourier hφ hφc
  have hFc := continuous_phaseFourier hφ.continuous hφc
  set μ0 := vlasovMeasure f 0 with hμ0
  set A : Phase → ℝ := fun ξ => (phaseFourier φ ξ).re with hA
  set B : Phase → ℝ := fun ξ => (phaseFourier φ ξ).im with hB
  set K : Phase → Phase → ℝ := fun ξ z => A ξ * b t (cosTest ξ) 0 z - B ξ * b t (sinTest ξ) 0 z
    with hKdef
  have hbc : ∀ ξ z, |b t (cosTest ξ) 0 z| ≤ C := fun ξ z => by
    simpa using hbd t ht _ (isC2Bounded_cosTest ξ) 1 (abs_cosTest_le_one ξ) z
  have hbs : ∀ ξ z, |b t (sinTest ξ) 0 z| ≤ C := fun ξ z => by
    simpa using hbd t ht _ (isC2Bounded_sinTest ξ) 1 (abs_sinTest_le_one ξ) z
  have hKb : ∀ ξ z, ‖K ξ z‖ ≤ 2 * C * ‖phaseFourier φ ξ‖ := by
    intro ξ z
    have h3 := Complex.abs_re_le_norm (phaseFourier φ ξ)
    have h4 := Complex.abs_im_le_norm (phaseFourier φ ξ)
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hbc ξ z)
    rw [Real.norm_eq_abs]
    calc |K ξ z| ≤ |A ξ * b t (cosTest ξ) 0 z| + |B ξ * b t (sinTest ξ) 0 z| := abs_sub _ _
      _ ≤ ‖phaseFourier φ ξ‖ * C + ‖phaseFourier φ ξ‖ * C := by
          rw [abs_mul, abs_mul]
          exact add_le_add (mul_le_mul h3 (hbc ξ z) (abs_nonneg _) (norm_nonneg _))
            (mul_le_mul h4 (hbs ξ z) (abs_nonneg _) (norm_nonneg _))
      _ = 2 * C * ‖phaseFourier φ ξ‖ := by ring
  have hcosc : ∀ z, Continuous fun ξ => b t (cosTest ξ) 0 z :=
    hb.continuous_freq hω hT hfin hf hf0 ht isC2Bounded_cosTest abs_cosTest_le_one
      continuous_cosTest_uncurry
  have hsinc : ∀ z, Continuous fun ξ => b t (sinTest ξ) 0 z :=
    hb.continuous_freq hω hT hfin hf hf0 ht isC2Bounded_sinTest abs_sinTest_le_one
      continuous_sinTest_uncurry
  have hAc : Continuous A := Complex.continuous_re.comp hFc
  have hBc : Continuous B := Complex.continuous_im.comp hFc
  have hKξ : ∀ z, Continuous fun ξ => K ξ z := fun z =>
    (hAc.mul (hcosc z)).sub (hBc.mul (hsinc z))
  have hKz : ∀ ξ, Continuous (K ξ) := fun ξ =>
    (continuous_const.mul (hb.continuous_zero ht (isC2Bounded_cosTest ξ))).sub
      (continuous_const.mul (hb.continuous_zero ht (isC2Bounded_sinTest ξ)))
  have hKm : Measurable (Function.uncurry K) :=
    measurable_uncurry_of_continuous_of_measurable hKξ (fun ξ => (hKz ξ).measurable)
  have hKint : Integrable (Function.uncurry K) ((volume : Measure Phase).prod μ0) := by
    refine ((hF.norm.const_mul (2 * C)).mul_prod (integrable_const (1 : ℝ))).mono'
      hKm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [mul_one]
    exact hKb p.1 p.2
  have hKξint : ∀ z, Integrable (fun ξ => K ξ z) := fun z =>
    (hF.norm.const_mul (2 * C)).mono' (hKξ z).aestronglyMeasurable (ae_of_all _ fun ξ => hKb ξ z)
  have hKμint : Integrable (fun ξ => ∫ z, K ξ z ∂μ0) := hKint.integral_prod_left
  have hbcint : ∀ ξ, Integrable (b t (cosTest ξ) 0) μ0 := fun ξ =>
    (integrable_const C).mono' (hb.continuous_zero ht (isC2Bounded_cosTest ξ)).aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hbc ξ z)
  have hbsint : ∀ ξ, Integrable (b t (sinTest ξ) 0) μ0 := fun ξ =>
    (integrable_const C).mono' (hb.continuous_zero ht (isC2Bounded_sinTest ξ)).aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hbs ξ z)
  have hKzint : ∀ ξ, ∫ z, K ξ z ∂μ0 =
      A ξ * ∫ z, b t (cosTest ξ) 0 z ∂μ0 - B ξ * ∫ z, b t (sinTest ξ) 0 z ∂μ0 := fun ξ => by
    rw [integral_sub ((hbcint ξ).const_mul _) ((hbsint ξ).const_mul _), integral_const_mul,
      integral_const_mul]
  have hzK : ∀ z, b t φ 0 z = (2 * Real.pi) ^ (-(6 : ℝ)) * ∫ ξ, K ξ z := fun z =>
    adjoint_zero_eq_phaseFourier_integral hω hT hfin hf hf0 hb ht hφ hφc z
  obtain ⟨BY, hBY⟩ := linFluctFourier_bounded_uniform hω hT hfin hf hf0 hb N
  have hYc := continuous_linFluctFourier_freq hω hT hfin hf hf0 hb ht Z₀
  have hYint : Integrable
      (fun ξ => linFluctFourier f b t Z₀ ξ * (starRingEnd ℂ) (phaseFourier φ ξ)) := by
    refine (hF.norm.const_mul BY).mono'
      (hYc.mul (Complex.continuous_conj.comp hFc)).aestronglyMeasurable
      (ae_of_all _ fun ξ => ?_)
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right (hBY t ht Z₀ ξ) (norm_nonneg _)
  have hre : ∀ ξ, (linFluctFourier f b t Z₀ ξ * (starRingEnd ℂ) (phaseFourier φ ξ)).re =
      (N : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ i, (K ξ (Z₀ i) - ∫ z, K ξ z ∂μ0) := by
    intro ξ
    have hsum : ∑ i, (K ξ (Z₀ i) - ∫ z, K ξ z ∂μ0) =
        A ξ * ∑ i, (b t (cosTest ξ) 0 (Z₀ i) - ∫ z, b t (cosTest ξ) 0 z ∂μ0) -
          B ξ * ∑ i, (b t (sinTest ξ) 0 (Z₀ i) - ∫ z, b t (sinTest ξ) 0 z ∂μ0) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hKzint]
      simp only [hKdef]
      ring
    rw [hsum]
    simp only [linFluctFourier, linFluctPairing, fluctPairing, fluctSum, Complex.mul_re,
      Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.mul_im, Complex.conj_re, Complex.conj_im, hA, hB, ← hμ0]
    ring
  have hsplit : ∀ i, ∫ ξ, (K ξ (Z₀ i) - ∫ z, K ξ z ∂μ0) =
      (∫ ξ, K ξ (Z₀ i)) - ∫ z, (∫ ξ, K ξ z) ∂μ0 := by
    intro i
    rw [integral_sub (hKξint (Z₀ i)) hKμint, integral_integral_swap hKint]
  have hint_i : ∀ i ∈ Finset.univ, Integrable (fun ξ => K ξ (Z₀ i) - ∫ z, K ξ z ∂μ0) :=
    fun i _ => (hKξint (Z₀ i)).sub hKμint
  have hY : (∫ ξ, linFluctFourier f b t Z₀ ξ * (starRingEnd ℂ) (phaseFourier φ ξ)).re =
      (N : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ i, ((∫ ξ, K ξ (Z₀ i)) - ∫ z, (∫ ξ, K ξ z) ∂μ0) := by
    have h := integral_re hYint
    simp only [RCLike.re_to_complex] at h
    rw [← h]
    simp_rw [hre]
    rw [integral_const_mul, integral_finsetSum _ hint_i]
    simp_rw [hsplit]
  rw [hY]
  simp only [linFluctPairing, fluctPairing, fluctSum, ← hμ0]
  simp_rw [hzK]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul]
  ring

/-- rev3 L302-310 ("We define the latter by duality"; B.1.13): `linFluctElement` represents
`𝒴_N(t)`, i.e. its pairing with a smooth compactly supported real test function `φ` is
`⟨𝒴_N(t), φ⟩ = ⟨𝒵_N(0), b_0^{t,φ}⟩`, for `r > 3`, `t ∈ [0, T]`, a long datum and its classical
solution (linearity and uniqueness of the adjoint solutions, Fourier inversion). -/
theorem hNegPairing_linFluctElement {r : ℝ} (hr : 3 < r) {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ))
    {T : ℝ} (hT : 0 < T) {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hfin : IsLongDatum W n fin)
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin)
    {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ} (hb : IsAdjointFamily ω f T b)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {φ : Phase → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ) {N : ℕ}
    (Z₀ : Config N) :
    hNegPairing r (linFluctElement r f b t Z₀) φ = linFluctPairing f b t φ Z₀ := by
  have hmem := linFluctFourier_memLp hr hω hT hfin hf hf0 hb ht Z₀
  rw [← linFluctPairing_eq_fourier_integral hr hω hT hfin hf hf0 hb ht hφ hφc Z₀]
  have hae : (linFluctElement r f b t Z₀ : Phase → ℂ) =ᵐ[volume] linFluctFourier f b t Z₀ := by
    have hac : (volume : Measure Phase) ≪ hNegWeight r := by
      unfold hNegWeight
      have hc : Continuous fun ξ : Phase => 1 + phaseNormSq ξ := by
        unfold phaseNormSq
        fun_prop
      refine withDensity_absolutelyContinuous'
        (hc.measurable.pow_const (-r)).ennreal_ofReal.aemeasurable (ae_of_all _ fun ξ => ?_)
      have hpos : 0 < (1 + phaseNormSq ξ) ^ (-r) := by
        unfold phaseNormSq
        positivity
      exact (ENNReal.ofReal_pos.2 hpos).ne'
    have h := hmem.coeFn_toLp
    unfold linFluctElement
    rw [dite_eq_left hmem]
    exact hac.ae_le h
  unfold hNegPairing
  congr 2
  exact integral_congr_ae (hae.mono fun ξ hξ => by simp only [hξ])

end CoulombCutoff
