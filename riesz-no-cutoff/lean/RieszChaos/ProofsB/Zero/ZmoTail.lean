module
public import RieszChaos.ProofsB.Zero.ZmoInt

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter

namespace RieszChaos.Zmo

lemma zmoI14_nonneg : 0 ≤ zmoI14 :=
  integral_nonneg (fun z => Real.rpow_nonneg (by linarith [norm_nonneg z]) _)

lemma zmoI8_nonneg : 0 ≤ zmoI8 :=
  integral_nonneg (fun z => Real.rpow_nonneg (by linarith [norm_nonneg z]) _)

/-- Pointwise bound `F ‖ψ‖^p ≤ C^p F^(1 - λ p)` from `‖ψ‖ ≤ C F^(-λ)`. -/
lemma zmo_pow_bound {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] {F : Phase → ℝ} {ψ : Phase → E}
    {C lam p : ℝ} (hF : ∀ z, 0 < F z) (hC0 : 0 ≤ C) (hp : 0 ≤ p)
    (hψb : ∀ z, ‖ψ z‖ ≤ C * F z ^ (-lam)) (z : Phase) :
    F z * ‖ψ z‖ ^ p ≤ C ^ p * F z ^ (1 - lam * p) := by
  have hFz := hF z
  have hn : ‖ψ z‖ ^ p ≤ (C * F z ^ (-lam)) ^ p :=
    Real.rpow_le_rpow (norm_nonneg _) (hψb z) hp
  have e : F z ^ (1 - lam * p) = F z * F z ^ (-lam * p) := by
    rw [show 1 - lam * p = 1 + (-lam * p) by ring, Real.rpow_add hFz, Real.rpow_one]
  have e2 : (F z ^ (-lam)) ^ p = F z ^ (-lam * p) := by
    rw [← Real.rpow_mul hFz.le]
  calc F z * ‖ψ z‖ ^ p ≤ F z * (C * F z ^ (-lam)) ^ p :=
        mul_le_mul_of_nonneg_left hn hFz.le
    _ = F z * (C ^ p * (F z ^ (-lam)) ^ p) := by
        rw [Real.mul_rpow hC0 (Real.rpow_nonneg hFz.le _)]
    _ = C ^ p * F z ^ (1 - lam * p) := by rw [e, e2]; ring

/-- Part (2): `∫ F ‖ψ‖^p ≤ C^p C(A)` and integrability. -/
lemma zmo_score_moment {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] {F : Phase → ℝ} {ψ : Phase → E}
    {A C lam p : ℝ} (hFm : Measurable F) (hF : ∀ z, 0 < F z) (hA0 : 0 ≤ A)
    (hA : ∀ z, (1 + ‖z‖) ^ (28:ℕ) * F z ≤ A) (hψm : Measurable ψ) (hC0 : 0 ≤ C)
    (hlam0 : 0 ≤ lam) (hp : 0 ≤ p) (hlp : lam * p ≤ 1 / 2)
    (hψb : ∀ z, ‖ψ z‖ ≤ C * F z ^ (-lam)) :
    Integrable (fun z => F z * ‖ψ z‖ ^ p) (volume : Measure Phase) ∧
      ∫ z, F z * ‖ψ z‖ ^ p ∂(volume : Measure Phase) ≤ C ^ p * (max A 1 * zmoI14) := by
  obtain ⟨hI, hJ⟩ := zmo_int hFm hF hA0 hA (mul_nonneg hlam0 hp) hlp
  have hpow : Integrable (fun z => C ^ p * F z ^ (1 - lam * p)) (volume : Measure Phase) :=
    hI.const_mul _
  have hnn : ∀ z, 0 ≤ F z * ‖ψ z‖ ^ p := fun z =>
    mul_nonneg (hF z).le (Real.rpow_nonneg (norm_nonneg _) _)
  constructor
  · refine Integrable.mono' hpow ?_ ?_
    · exact (hFm.mul (hψm.norm.pow_const p)).aestronglyMeasurable
    · refine ae_of_all _ (fun z => ?_)
      rw [Real.norm_of_nonneg (hnn z)]
      exact zmo_pow_bound hF hC0 hp hψb z
  · have h1 : ∫ z, F z * ‖ψ z‖ ^ p ∂(volume : Measure Phase)
        ≤ ∫ z, C ^ p * F z ^ (1 - lam * p) ∂(volume : Measure Phase) :=
      integral_mono_of_nonneg (ae_of_all _ hnn) hpow
        (ae_of_all _ (fun z => zmo_pow_bound hF hC0 hp hψb z))
    rw [integral_const_mul] at h1
    calc _ ≤ C ^ p * ∫ z, F z ^ (1 - lam * p) ∂(volume : Measure Phase) := h1
      _ ≤ C ^ p * (max A 1 * zmoI14) := mul_le_mul_of_nonneg_left hJ
          (Real.rpow_nonneg hC0 _)

/-- Part (2), weighted: `∫ (1+‖z‖)^j F ‖ψ‖^p ≤ C^p max(A,1) I_8` for `j ≤ 6`. -/
lemma zmo_score_moment_weight {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] {F : Phase → ℝ}
    {ψ : Phase → E} {A C lam p : ℝ} (hFm : Measurable F) (hF : ∀ z, 0 < F z)
    (hA0 : 0 ≤ A) (hA : ∀ z, (1 + ‖z‖) ^ (28:ℕ) * F z ≤ A) (hψm : Measurable ψ)
    (hC0 : 0 ≤ C) (hlam0 : 0 ≤ lam) (hp : 0 ≤ p) (hlp : lam * p ≤ 1 / 2)
    (hψb : ∀ z, ‖ψ z‖ ≤ C * F z ^ (-lam)) (j : ℕ) (hj : j ≤ 6) :
    Integrable (fun z => (1 + ‖z‖) ^ j * (F z * ‖ψ z‖ ^ p)) (volume : Measure Phase) ∧
      ∫ z, (1 + ‖z‖) ^ j * (F z * ‖ψ z‖ ^ p) ∂(volume : Measure Phase)
        ≤ C ^ p * (max A 1 * zmoI8) := by
  obtain ⟨hI, hJ⟩ := zmo_int_weight hFm hF hA0 hA (mul_nonneg hlam0 hp) hlp j hj
  have hpow : Integrable (fun z => C ^ p * ((1 + ‖z‖) ^ j * F z ^ (1 - lam * p)))
      (volume : Measure Phase) := hI.const_mul _
  have hnn : ∀ z, 0 ≤ (1 + ‖z‖) ^ j * (F z * ‖ψ z‖ ^ p) := fun z =>
    mul_nonneg (pow_nonneg (by linarith [norm_nonneg z]) _)
      (mul_nonneg (hF z).le (Real.rpow_nonneg (norm_nonneg _) _))
  have hbd : ∀ z, (1 + ‖z‖) ^ j * (F z * ‖ψ z‖ ^ p)
      ≤ C ^ p * ((1 + ‖z‖) ^ j * F z ^ (1 - lam * p)) := by
    intro z
    have := zmo_pow_bound hF hC0 hp hψb z
    have hw : (0:ℝ) ≤ (1 + ‖z‖) ^ j := pow_nonneg (by linarith [norm_nonneg z]) _
    calc (1 + ‖z‖) ^ j * (F z * ‖ψ z‖ ^ p) ≤ (1 + ‖z‖) ^ j * (C ^ p * F z ^ (1 - lam * p)) :=
          mul_le_mul_of_nonneg_left this hw
      _ = C ^ p * ((1 + ‖z‖) ^ j * F z ^ (1 - lam * p)) := by ring
  constructor
  · refine Integrable.mono' hpow ?_ ?_
    · exact ((Measurable.pow_const (by fun_prop) _).mul
        (hFm.mul (hψm.norm.pow_const p))).aestronglyMeasurable
    · refine ae_of_all _ (fun z => ?_)
      rw [Real.norm_of_nonneg (hnn z)]
      exact hbd z
  · have h1 : ∫ z, (1 + ‖z‖) ^ j * (F z * ‖ψ z‖ ^ p) ∂(volume : Measure Phase)
        ≤ ∫ z, C ^ p * ((1 + ‖z‖) ^ j * F z ^ (1 - lam * p)) ∂(volume : Measure Phase) :=
      integral_mono_of_nonneg (ae_of_all _ hnn) hpow (ae_of_all _ hbd)
    rw [integral_const_mul] at h1
    calc _ ≤ C ^ p * ∫ z, (1 + ‖z‖) ^ j * F z ^ (1 - lam * p) ∂(volume : Measure Phase) := h1
      _ ≤ C ^ p * (max A 1 * zmoI8) := mul_le_mul_of_nonneg_left hJ (Real.rpow_nonneg hC0 _)

/-- Density tail: `μ_F{F < s} ≤ s^(1/2) · max(A,1) · I_14`. -/
lemma zmo_density_tail {F : Phase → ℝ} {A s : ℝ} (hFm : Measurable F) (hF : ∀ z, 0 < F z)
    (hA0 : 0 ≤ A) (hA : ∀ z, (1 + ‖z‖) ^ (28:ℕ) * F z ≤ A) (hs : 0 ≤ s) :
    oneParticleMeasure F {z | F z < s} ≤
      ENNReal.ofReal (s ^ (1 / 2 : ℝ) * (max A 1 * zmoI14)) := by
  have hSm : MeasurableSet {z | F z < s} := measurableSet_lt hFm measurable_const
  obtain ⟨hI, hJ⟩ := zmo_int hFm hF hA0 hA (by norm_num : (0:ℝ) ≤ 1 / 2) (le_refl _)
  rw [show (1:ℝ) - 1 / 2 = 1 / 2 by norm_num] at hI hJ
  have hI' : Integrable (fun z => s ^ (1 / 2 : ℝ) * F z ^ (1 / 2 : ℝ)) (volume : Measure Phase) :=
    hI.const_mul _
  have hpt : ∀ z, {z | F z < s}.indicator (fun z => ENNReal.ofReal (F z)) z
      ≤ ENNReal.ofReal (s ^ (1 / 2 : ℝ) * F z ^ (1 / 2 : ℝ)) := by
    intro z
    by_cases hz : F z < s
    · rw [Set.indicator_of_mem (show z ∈ {z | F z < s} from hz)]
      apply ENNReal.ofReal_le_ofReal
      have h1 : F z ^ (1 / 2 : ℝ) ≤ s ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (hF z).le hz.le (by norm_num)
      have h2 : F z = F z ^ (1 / 2 : ℝ) * F z ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add (hF z)]; norm_num
      calc F z = F z ^ (1 / 2 : ℝ) * F z ^ (1 / 2 : ℝ) := h2
        _ ≤ s ^ (1 / 2 : ℝ) * F z ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (hF z).le _)
    · rw [Set.indicator_of_notMem (show z ∉ {z | F z < s} from hz)]
      exact bot_le
  calc oneParticleMeasure F {z | F z < s}
      = ∫⁻ z in {z | F z < s}, ENNReal.ofReal (F z) := by
        unfold oneParticleMeasure
        rw [withDensity_apply _ hSm]
    _ = ∫⁻ z, {z | F z < s}.indicator (fun z => ENNReal.ofReal (F z)) z :=
        (lintegral_indicator hSm _).symm
    _ ≤ ∫⁻ z, ENNReal.ofReal (s ^ (1 / 2 : ℝ) * F z ^ (1 / 2 : ℝ)) := lintegral_mono hpt
    _ = ENNReal.ofReal (∫ z, s ^ (1 / 2 : ℝ) * F z ^ (1 / 2 : ℝ) ∂(volume : Measure Phase)) :=
        (ofReal_integral_eq_lintegral_ofReal hI' (ae_of_all _ (fun z =>
          mul_nonneg (Real.rpow_nonneg hs _) (Real.rpow_nonneg (hF z).le _)))).symm
    _ ≤ ENNReal.ofReal (s ^ (1 / 2 : ℝ) * (max A 1 * zmoI14)) := by
        apply ENNReal.ofReal_le_ofReal
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hJ (Real.rpow_nonneg hs _)

end RieszChaos.Zmo
