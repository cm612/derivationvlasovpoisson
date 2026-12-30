module
public import RieszChaos.Setting.Measures
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set

namespace RieszChaos.Zmo

lemma zmo_finrank_phase : (Module.finrank ℝ Phase : ℝ) = 6 := by
  have h : Module.finrank ℝ Phase = 6 := by
    simp [Phase, Pos, Module.finrank_prod, finrank_euclideanSpace]
  rw [h]; norm_num

instance zmo_haar_phase : (volume : Measure Phase).IsAddHaarMeasure := by
  rw [MeasureTheory.Measure.volume_eq_prod]; infer_instance

lemma zmo_integrable_pow {r : ℝ} (hr : 6 < r) :
    Integrable (fun z : Phase => (1 + ‖z‖) ^ (-r)) (volume : Measure Phase) := by
  apply integrable_one_add_norm
  rw [zmo_finrank_phase]
  exact hr

lemma zmo_rpow_le_max {A a : ℝ} (hA0 : 0 ≤ A) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    A ^ a ≤ max A 1 := by
  rcases le_total A 1 with h | h
  · exact (Real.rpow_le_one hA0 h ha0).trans (le_max_right _ _)
  · have : A ^ a ≤ A ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le h ha1
    rw [Real.rpow_one] at this
    exact this.trans (le_max_left _ _)

/-- Pointwise majorant: `F^(1-q) ≤ max A 1 * (1+‖z‖)^(-14)` under the decay
`(1+‖z‖)^28 * F z ≤ A`, uniformly for `0 ≤ q ≤ 1/2`. -/
lemma zmo_majorant {F : Phase → ℝ} {A q : ℝ} (hA0 : 0 ≤ A)
    (hF : ∀ z, 0 < F z) (hA : ∀ z, (1 + ‖z‖) ^ (28:ℕ) * F z ≤ A)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) (z : Phase) :
    F z ^ (1 - q) ≤ max A 1 * (1 + ‖z‖) ^ (-(14:ℝ)) := by
  set r : ℝ := 1 + ‖z‖ with hrdef
  have hr1 : 1 ≤ r := by rw [hrdef]; linarith [norm_nonneg z]
  have hr0 : 0 ≤ r := by linarith
  set a : ℝ := 1 - q with hadef
  have ha0 : 0 ≤ a := by rw [hadef]; linarith
  have ha1 : a ≤ 1 := by rw [hadef]; linarith
  have ha2 : (1:ℝ) / 2 ≤ a := by rw [hadef]; linarith
  have hFz := hF z
  have hAz := hA z
  -- (r^28 F)^a ≤ A^a
  have h1 : ((r ^ (28:ℕ)) * F z) ^ a ≤ A ^ a :=
    Real.rpow_le_rpow (by positivity) (by simpa [hrdef] using hAz) ha0
  have h2 : ((r ^ (28:ℕ)) * F z) ^ a = r ^ ((28:ℝ) * a) * F z ^ a := by
    rw [Real.mul_rpow (by positivity) hFz.le]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0]
    norm_num
  have h3 : r ^ (14:ℝ) ≤ r ^ ((28:ℝ) * a) :=
    Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
  have h4 : F z ^ a * r ^ (14:ℝ) ≤ A ^ a := by
    have hFa : 0 ≤ F z ^ a := Real.rpow_nonneg hFz.le _
    have : F z ^ a * r ^ (14:ℝ) ≤ F z ^ a * r ^ ((28:ℝ) * a) :=
      mul_le_mul_of_nonneg_left h3 hFa
    nlinarith
  have hrpos : 0 < r ^ (14:ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hM : A ^ a ≤ max A 1 := zmo_rpow_le_max hA0 ha0 ha1
  have hneg : r ^ (-(14:ℝ)) = (r ^ (14:ℝ))⁻¹ := Real.rpow_neg hr0 _
  have hgoal : F z ^ a ≤ max A 1 * (r ^ (14:ℝ))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hrpos]
    nlinarith [h4, hM]
  have : (1 + ‖z‖) ^ (-(14:ℝ)) = (r ^ (14:ℝ))⁻¹ := by rw [hrdef, ← hneg]
  rw [this]
  exact hgoal

/-- Absolute constant `∫ (1+‖z‖)^(-14)`. -/
noncomputable def zmoI14 : ℝ := ∫ z : Phase, (1 + ‖z‖) ^ (-(14:ℝ)) ∂(volume : Measure Phase)

/-- Absolute constant `∫ (1+‖z‖)^(-8)`. -/
noncomputable def zmoI8 : ℝ := ∫ z : Phase, (1 + ‖z‖) ^ (-(8:ℝ)) ∂(volume : Measure Phase)

lemma zmo_integrable_14 :
    Integrable (fun z : Phase => (1 + ‖z‖) ^ (-(14:ℝ))) (volume : Measure Phase) :=
  zmo_integrable_pow (by norm_num)

lemma zmo_integrable_8 :
    Integrable (fun z : Phase => (1 + ‖z‖) ^ (-(8:ℝ))) (volume : Measure Phase) :=
  zmo_integrable_pow (by norm_num)

/-- Part (1): integrability of `F^(1-q)` and its explicit bound. -/
lemma zmo_int {F : Phase → ℝ} {A q : ℝ} (hFm : Measurable F) (hF0 : ∀ z, 0 < F z)
    (hA0 : 0 ≤ A) (hA : ∀ z, (1 + ‖z‖) ^ (28:ℕ) * F z ≤ A)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) :
    Integrable (fun z => F z ^ (1 - q)) (volume : Measure Phase) ∧
      ∫ z, F z ^ (1 - q) ∂(volume : Measure Phase) ≤ max A 1 * zmoI14 := by
  have hint := zmo_integrable_14.const_mul (max A 1)
  have hmaj : ∀ z, F z ^ (1 - q) ≤ max A 1 * (1 + ‖z‖) ^ (-(14:ℝ)) :=
    fun z => zmo_majorant hA0 hF0 hA hq0 hq1 z
  have hnn : ∀ z, 0 ≤ F z ^ (1 - q) := fun z => Real.rpow_nonneg (hF0 z).le _
  refine ⟨?_, ?_⟩
  · refine Integrable.mono' hint (hFm.pow_const _).aestronglyMeasurable ?_
    refine ae_of_all _ (fun z => ?_)
    rw [Real.norm_of_nonneg (hnn z)]
    exact hmaj z
  · have h1 : ∫ z, F z ^ (1 - q) ∂(volume : Measure Phase)
        ≤ ∫ z, max A 1 * (1 + ‖z‖) ^ (-(14:ℝ)) ∂(volume : Measure Phase) :=
      integral_mono_of_nonneg (ae_of_all _ hnn) hint (ae_of_all _ hmaj)
    rw [integral_const_mul] at h1
    exact h1

/-- Weighted bound: `(1+‖z‖)^j F^(1-q)` with `j ≤ 6`. -/
lemma zmo_weight_bound {F : Phase → ℝ} {A q : ℝ} (hA0 : 0 ≤ A)
    (hF : ∀ z, 0 < F z) (hA : ∀ z, (1 + ‖z‖) ^ (28:ℕ) * F z ≤ A)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) (j : ℕ) (hj : j ≤ 6) (z : Phase) :
    (1 + ‖z‖) ^ j * F z ^ (1 - q) ≤ max A 1 * (1 + ‖z‖) ^ (-(8:ℝ)) := by
  set r : ℝ := 1 + ‖z‖ with hrdef
  have hr1 : 1 ≤ r := by rw [hrdef]; linarith [norm_nonneg z]
  have hr0 : 0 < r := by linarith
  have hm := zmo_majorant hA0 hF hA hq0 hq1 z
  rw [← hrdef] at hm
  have hpj : r ^ j ≤ r ^ (6:ℕ) := pow_le_pow_right₀ hr1 hj
  have hc : r ^ (6:ℕ) * r ^ (-(14:ℝ)) = r ^ (-(8:ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr0]; norm_num
  have hrp : 0 < r ^ (-(14:ℝ)) := Real.rpow_pos_of_pos hr0 _
  calc (1 + ‖z‖) ^ j * F z ^ (1 - q) = r ^ j * F z ^ (1 - q) := by rw [hrdef]
    _ ≤ r ^ j * (max A 1 * r ^ (-(14:ℝ))) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
    _ = max A 1 * (r ^ j * r ^ (-(14:ℝ))) := by ring
    _ ≤ max A 1 * (r ^ (6:ℕ) * r ^ (-(14:ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpj hrp.le)
          (le_trans zero_le_one (le_max_right _ _))
    _ = max A 1 * (1 + ‖z‖) ^ (-(8:ℝ)) := by rw [hc, hrdef]

/-- Part (2) support: weighted integrability and bound. -/
lemma zmo_int_weight {F : Phase → ℝ} {A q : ℝ} (hFm : Measurable F) (hF0 : ∀ z, 0 < F z)
    (hA0 : 0 ≤ A) (hA : ∀ z, (1 + ‖z‖) ^ (28:ℕ) * F z ≤ A)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) (j : ℕ) (hj : j ≤ 6) :
    Integrable (fun z => (1 + ‖z‖) ^ j * F z ^ (1 - q)) (volume : Measure Phase) ∧
      ∫ z, (1 + ‖z‖) ^ j * F z ^ (1 - q) ∂(volume : Measure Phase) ≤ max A 1 * zmoI8 := by
  have hint := zmo_integrable_8.const_mul (max A 1)
  have hnn : ∀ z, 0 ≤ (1 + ‖z‖) ^ j * F z ^ (1 - q) := fun z =>
    mul_nonneg (pow_nonneg (by linarith [norm_nonneg z]) _) (Real.rpow_nonneg (hF0 z).le _)
  have hmaj := zmo_weight_bound hA0 hF0 hA hq0 hq1 j hj
  refine ⟨?_, ?_⟩
  · refine Integrable.mono' hint ?_ ?_
    · exact ((Measurable.pow_const (by fun_prop) _).mul (hFm.pow_const _)).aestronglyMeasurable
    · refine ae_of_all _ (fun z => ?_)
      rw [Real.norm_of_nonneg (hnn z)]
      exact hmaj z
  · have h1 : ∫ z, (1 + ‖z‖) ^ j * F z ^ (1 - q) ∂(volume : Measure Phase)
        ≤ ∫ z, max A 1 * (1 + ‖z‖) ^ (-(8:ℝ)) ∂(volume : Measure Phase) :=
      integral_mono_of_nonneg (ae_of_all _ hnn) hint (ae_of_all _ hmaj)
    rw [integral_const_mul] at h1
    exact h1

end RieszChaos.Zmo
