module

public import CoulombCutoff.Long.S7Fluct.PairingIdentity

/-!
# The fluctuation element pairs with a test function as its fluctuation sum (B.I7.1)

Proves `hNegPairing_fluctElement` (consistency of `hNegPairing`, Infra/Fluct/Sobolev.lean, with the
fluctuation sum), placed after `PairingIdentity`, where the Fourier inversion lemmas are available.
The pairing is computed on the Fourier side: each Dirac term `e^{-i⟨ξ,z_i⟩}` and the mean term
`∫ e^{-i⟨ξ,z⟩} dμ_t` are paired with `φ̂` by `phaseFourier_inversion_re` and
`integral_eq_phaseFourier_integral`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The character `e^{-i⟨ξ,a⟩}` has modulus at most one (B.I7.1). -/
lemma norm_phaseChar_le_one (ξ a : Phase) : ‖phaseChar ξ a‖ ≤ 1 := by
  unfold phaseChar
  rw [Complex.norm_exp]
  simp

/-- The character is continuous in the frequency variable `ξ` (B.I7.1). -/
lemma continuous_phaseChar_freq (a : Phase) : Continuous fun ξ : Phase => phaseChar ξ a := by
  unfold phaseChar
  fun_prop

/-- The character is continuous in the space variable `z` (B.I7.1). -/
lemma continuous_phaseChar_space (ξ : Phase) : Continuous fun z : Phase => phaseChar ξ z := by
  unfold phaseChar
  fun_prop

/-- Real part of the character is `cos⟨ξ,a⟩` (B.I7.1). -/
lemma re_phaseChar (ξ a : Phase) : (phaseChar ξ a).re = cosTest ξ a := by
  unfold phaseChar cosTest
  rw [Complex.exp_re]
  simp
  rw [show -inner ℝ ξ.2 a.2 + -inner ℝ ξ.1 a.1 = -(inner ℝ ξ.1 a.1 + inner ℝ ξ.2 a.2) by ring,
    Real.cos_neg]

/-- Imaginary part of the character is `-sin⟨ξ,a⟩` (B.I7.1). -/
lemma im_phaseChar (ξ a : Phase) : (phaseChar ξ a).im = -sinTest ξ a := by
  unfold phaseChar sinTest
  rw [Complex.exp_im]
  simp
  rw [show -inner ℝ ξ.2 a.2 + -inner ℝ ξ.1 a.1 = -(inner ℝ ξ.1 a.1 + inner ℝ ξ.2 a.2) by ring,
    Real.sin_neg]

/-- The real part of `e^{-i⟨ξ,a⟩} · conj B` is `Re B · cos⟨ξ,a⟩ - Im B · sin⟨ξ,a⟩`. -/
lemma re_phaseChar_mul_conj (ξ a : Phase) (B : ℂ) :
    (phaseChar ξ a * (starRingEnd ℂ) B).re = B.re * cosTest ξ a - B.im * sinTest ξ a := by
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, re_phaseChar, im_phaseChar]
  ring

/-- The character is integrable against a finite measure (B.I7.1). -/
lemma integrable_phaseChar (μ : Measure Phase) [IsFiniteMeasure μ] (ξ : Phase) :
    Integrable (fun z => phaseChar ξ z) μ :=
  Integrable.mono' (integrable_const (1 : ℝ))
    (continuous_phaseChar_space ξ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => norm_phaseChar_le_one ξ z)

/-- Real part of the mean `∫ e^{-i⟨ξ,z⟩} dμ` is `∫ cos⟨ξ,z⟩ dμ` (B.I7.1). -/
lemma re_integral_phaseChar (μ : Measure Phase) [IsFiniteMeasure μ] (ξ : Phase) :
    (∫ z, phaseChar ξ z ∂μ).re = ∫ z, cosTest ξ z ∂μ := by
  have h := integral_re (𝕜 := ℂ) (integrable_phaseChar μ ξ)
  simp only [RCLike.re_to_complex, re_phaseChar] at h
  exact h.symm

/-- Imaginary part of the mean is `-∫ sin⟨ξ,z⟩ dμ` (B.I7.1). -/
lemma im_integral_phaseChar (μ : Measure Phase) [IsFiniteMeasure μ] (ξ : Phase) :
    (∫ z, phaseChar ξ z ∂μ).im = -∫ z, sinTest ξ z ∂μ := by
  have h := integral_im (𝕜 := ℂ) (integrable_phaseChar μ ξ)
  simp only [RCLike.im_to_complex, im_phaseChar, integral_neg] at h
  exact h.symm

/-- Real part of `(∫ e^{-i⟨ξ,z⟩} dμ) · conj B` (B.I7.1). -/
lemma re_mean_mul_conj (μ : Measure Phase) [IsFiniteMeasure μ] (ξ : Phase) (B : ℂ) :
    ((∫ z, phaseChar ξ z ∂μ) * (starRingEnd ℂ) B).re =
      B.re * ∫ z, cosTest ξ z ∂μ - B.im * ∫ z, sinTest ξ z ∂μ := by
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, re_integral_phaseChar,
    im_integral_phaseChar]
  ring

/-- Fourier inversion for a Dirac mass: `(2π)^{-6} ∫ Re(e^{-i⟨ξ,a⟩} conj φ̂(ξ)) dξ = φ(a)`
(B.I7.1; `phaseFourier_inversion_re`). -/
lemma dirac_re {φ : Phase → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hφc : HasCompactSupport φ) (a : Phase) :
    (2 * Real.pi) ^ (-(6 : ℝ)) *
      ∫ ξ, (phaseChar ξ a * (starRingEnd ℂ) (phaseFourier φ ξ)).re = φ a := by
  simp only [re_phaseChar_mul_conj]
  exact (phaseFourier_inversion_re hφ hφc a).symm

/-- Fourier inversion against a finite measure, on the Fourier side (B.I7.1;
`integral_eq_phaseFourier_integral`). -/
lemma mean_re {φ : Phase → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hφc : HasCompactSupport φ) (μ : Measure Phase) [IsFiniteMeasure μ] :
    (2 * Real.pi) ^ (-(6 : ℝ)) *
      ∫ ξ, ((∫ z, phaseChar ξ z ∂μ) * (starRingEnd ℂ) (phaseFourier φ ξ)).re =
        ∫ w, φ w ∂μ := by
  simp only [re_mean_mul_conj]
  exact (integral_eq_phaseFourier_integral hφ hφc μ).symm

/-- The mean `ξ ↦ ∫ e^{-i⟨ξ,z⟩} dμ` is continuous (B.I7.1). -/
lemma continuous_mean_phaseChar (μ : Measure Phase) [IsFiniteMeasure μ] :
    Continuous fun ξ : Phase => ∫ z, phaseChar ξ z ∂μ :=
  continuous_of_dominated (fun ξ => (continuous_phaseChar_space ξ).aestronglyMeasurable)
    (fun ξ => Filter.Eventually.of_forall fun z => norm_phaseChar_le_one ξ z)
    (integrable_const (1 : ℝ))
    (Filter.Eventually.of_forall fun z => continuous_phaseChar_freq z)

/-- `φ̂` is integrable, and so is its conjugate (B.I7.1). -/
lemma integrable_conj_phaseFourier {φ : Phase → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hφc : HasCompactSupport φ) :
    Integrable (fun ξ => (starRingEnd ℂ) (phaseFourier φ ξ)) :=
  Integrable.mono' (integrable_phaseFourier hφ hφc).norm
    (Complex.continuous_conj.comp_aestronglyMeasurable
      (integrable_phaseFourier hφ hφc).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ξ => by simp)


/-- The mean of the character is bounded by the mass of `μ` (B.I7.1). -/
lemma norm_mean_phaseChar_le (μ : Measure Phase) [IsFiniteMeasure μ] (ξ : Phase) :
    ‖∫ z, phaseChar ξ z ∂μ‖ ≤ μ.real Set.univ := by
  have h := norm_integral_le_of_norm_le_const (μ := μ)
    (Filter.Eventually.of_forall fun z => norm_phaseChar_le_one ξ z)
  simpa using h

/-- The Fourier transform of `𝒵_N(t)` is `N^{-1/2} ∑_i (e^{-i⟨ξ,z_i⟩} - μ̂_t(ξ))`, written with
`phaseChar` (B.I7.1). -/
lemma ep_fluctFourier_eq (f : ℝ → Phase → ℝ) {N : ℕ} (t : ℝ) (Z : Config N) (ξ : Phase) :
    fluctFourier f t Z ξ = (((N : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      ∑ i, (phaseChar ξ (Z i) - ∫ z, phaseChar ξ z ∂(vlasovMeasure f t)) :=
  rfl

/-- The `L²(hNegWeight r)` membership of the Fourier transform of `𝒵_N(t)` for `r > 3` (B.I7.1). -/
lemma memLp_fluctFourier_proved {r : ℝ} (hr : 3 < r) (f : ℝ → Phase → ℝ) (t : ℝ)
    (hfi : Integrable (f t)) {N : ℕ} (Z : Config N) :
    MemLp (fluctFourier f t Z) 2 (hNegWeight r) := by
  haveI : IsFiniteMeasure (vlasovMeasure f t) :=
    isFiniteMeasure_withDensity_ofReal hfi.hasFiniteIntegral
  haveI := isFiniteMeasure_hNegWeight hr
  have hFbound : ∀ ξ : Phase, ‖fluctFourier f t Z ξ‖ ≤
      (N : ℝ) ^ (-(1 / 2 : ℝ)) * ((N : ℝ) * (1 + (vlasovMeasure f t).real Set.univ)) := by
    intro ξ
    rw [ep_fluctFourier_eq, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖phaseChar ξ (Z i) - ∫ z, phaseChar ξ z ∂(vlasovMeasure f t)‖
        ≤ ∑ _i : Fin N, (1 + (vlasovMeasure f t).real Set.univ) := Finset.sum_le_sum fun i _ =>
          (norm_sub_le _ _).trans (add_le_add (norm_phaseChar_le_one _ _)
            (norm_mean_phaseChar_le _ ξ))
      _ = (N : ℝ) * (1 + (vlasovMeasure f t).real Set.univ) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hFc : Continuous (fluctFourier f t Z) := by
    have hfun : fluctFourier f t Z = fun ξ => (((N : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ∑ i, (phaseChar ξ (Z i) - ∫ z, phaseChar ξ z ∂(vlasovMeasure f t)) :=
      funext (ep_fluctFourier_eq f t Z)
    rw [hfun]
    exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
      (continuous_phaseChar_freq (Z i)).sub (continuous_mean_phaseChar _))
  exact MemLp.of_bound hFc.aestronglyMeasurable _ (Filter.Eventually.of_forall hFbound)

/-- **Consistency of `hNegPairing` with the fluctuation field** (
B.I7.1; Fourier inversion): for `r > 3`, a smooth compactly supported
real `φ` and `f_t ≥ 0` integrable, `⟨𝒵_N(t), φ⟩ = N^{-1/2} ∑_i (φ(z_i) - ∫ φ f_t dz)`
(`fluctPairing`), where `𝒵_N(t)` is `fluctElement` (rev3 Theorem 4, L310-311). -/
theorem hNegPairing_fluctElement {r : ℝ} (hr : 3 < r) (f : ℝ → Phase → ℝ) (t : ℝ)
    (hf0 : ∀ z, 0 ≤ f t z) (hfi : Integrable (f t)) {φ : Phase → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ) {N : ℕ}
    (Z : Config N) :
    hNegPairing r (fluctElement r f t Z) φ = fluctPairing f φ t Z := by
  haveI : IsFiniteMeasure (vlasovMeasure f t) :=
    isFiniteMeasure_withDensity_ofReal hfi.hasFiniteIntegral
  have hmem := memLp_fluctFourier_proved hr f t hfi Z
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
  have hae : (fluctElement r f t Z : Phase → ℂ) =ᵐ[volume] fluctFourier f t Z := by
    unfold fluctElement
    rw [dite_eq_left hmem]
    exact hac.ae_le hmem.coeFn_toLp
  have hint_eq : ∫ ξ, (fluctElement r f t Z : Phase → ℂ) ξ *
      (starRingEnd ℂ) (phaseFourier φ ξ) =
      ∫ ξ, fluctFourier f t Z ξ * (starRingEnd ℂ) (phaseFourier φ ξ) :=
    integral_congr_ae (hae.mono fun ξ hξ => by simp only [hξ])
  have hsplit : ∀ ξ : Phase, fluctFourier f t Z ξ * (starRingEnd ℂ) (phaseFourier φ ξ) =
      (((N : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ∑ i,
        (phaseChar ξ (Z i) * (starRingEnd ℂ) (phaseFourier φ ξ) -
          (∫ z, phaseChar ξ z ∂(vlasovMeasure f t)) * (starRingEnd ℂ) (phaseFourier φ ξ)) := by
    intro ξ
    rw [ep_fluctFourier_eq, mul_assoc, Finset.sum_mul]
    simp only [sub_mul]
  have hints : ∀ i : Fin N, Integrable fun ξ : Phase =>
      phaseChar ξ (Z i) * (starRingEnd ℂ) (phaseFourier φ ξ) := fun i =>
    (integrable_conj_phaseFourier hφ hφc).bdd_mul
      (continuous_phaseChar_freq (Z i)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => norm_phaseChar_le_one ξ (Z i))
  have hintH : Integrable fun ξ : Phase =>
      (∫ z, phaseChar ξ z ∂(vlasovMeasure f t)) * (starRingEnd ℂ) (phaseFourier φ ξ) :=
    (integrable_conj_phaseFourier hφ hφc).bdd_mul
      (continuous_mean_phaseChar _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => norm_mean_phaseChar_le _ ξ)
  have hint_split : ∫ ξ, fluctFourier f t Z ξ * (starRingEnd ℂ) (phaseFourier φ ξ) =
      (((N : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ∑ i,
        ((∫ ξ, phaseChar ξ (Z i) * (starRingEnd ℂ) (phaseFourier φ ξ)) -
          ∫ ξ, (∫ z, phaseChar ξ z ∂(vlasovMeasure f t)) * (starRingEnd ℂ) (phaseFourier φ ξ)) := by
    simp_rw [hsplit]
    rw [integral_const_mul, integral_finsetSum]
    · congr 1
      exact Finset.sum_congr rfl fun i _ => integral_sub (hints i) hintH
    · intro i _
      exact (hints i).sub hintH
  have hG : ∀ i : Fin N, (∫ ξ, phaseChar ξ (Z i) * (starRingEnd ℂ) (phaseFourier φ ξ)).re =
      ∫ ξ, (phaseChar ξ (Z i) * (starRingEnd ℂ) (phaseFourier φ ξ)).re := fun i => by
    have h := integral_re (𝕜 := ℂ) (hints i)
    simp only [RCLike.re_to_complex] at h
    exact h.symm
  have hH : (∫ ξ, (∫ z, phaseChar ξ z ∂(vlasovMeasure f t)) *
      (starRingEnd ℂ) (phaseFourier φ ξ)).re =
      ∫ ξ, ((∫ z, phaseChar ξ z ∂(vlasovMeasure f t)) * (starRingEnd ℂ) (phaseFourier φ ξ)).re := by
    have h := integral_re (𝕜 := ℂ) hintH
    simp only [RCLike.re_to_complex] at h
    exact h.symm
  have hterm : ∀ i : Fin N,
      (2 * Real.pi) ^ (-(6 : ℝ)) *
        ((∫ ξ, (phaseChar ξ (Z i) * (starRingEnd ℂ) (phaseFourier φ ξ)).re) -
        ∫ ξ, ((∫ z, phaseChar ξ z ∂(vlasovMeasure f t)) * (starRingEnd ℂ) (phaseFourier φ ξ)).re) =
      φ (Z i) - ∫ w, φ w ∂(vlasovMeasure f t) := by
    intro i
    rw [mul_sub, dirac_re hφ hφc (Z i), mean_re hφ hφc (vlasovMeasure f t)]
  unfold hNegPairing
  rw [hint_eq, hint_split, Complex.re_ofReal_mul, Complex.re_sum]
  simp only [Complex.sub_re, hG, hH]
  rw [show ∀ S : ℝ, (2 * Real.pi) ^ (-(6 : ℝ)) * (((N : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) * S) =
      ((N : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) * ((2 * Real.pi) ^ (-(6 : ℝ)) * S) from fun S => by ring]
  rw [Finset.mul_sum]
  simp only [hterm]
  simp only [fluctPairing, fluctSum]

end CoulombCutoff
