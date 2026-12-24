module
public import RepulsiveChaos.Likelihood.Outer.NearConfidence

/-! A08: convert exceptional lengths into integral error without
treating the stopped product law as an independent sample. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal

theorem outer_integral_exception {t M e : ℝ} (ht : 0 ≤ t) (hM : 0 ≤ M) (he : 0 ≤ e)
    (F H : ℝ → ℝ) (hF : IntegrableOn F (Icc 0 t) volume)
    (hH : IntegrableOn H (Icc 0 t) volume)
    (A : Set ℝ) (hA : MeasurableSet A) (hAs : A ⊆ Icc 0 t)
    (hvol : volume A ≤ ENNReal.ofReal e)
    (hH0 : ∀ u ∈ Icc 0 t, 0 ≤ H u)
    (hgood : ∀ u ∈ Icc 0 t, u ∉ A → |F u| ≤ H u)
    (hbad : ∀ u ∈ A, |F u| ≤ M) :
    |∫ u in Icc 0 t, F u| ≤ (∫ u in Icc 0 t, H u)+M*e := by
  let ν := volume.restrict (Icc 0 t)
  haveI : IsFiniteMeasure ν := ⟨by simp [ν,Real.volume_Icc]⟩
  have hI : Integrable (A.indicator fun _ : ℝ => M) ν :=
    (integrable_const M).indicator hA
  have hpt : ∀ᵐ u ∂ν, |F u| ≤ H u+A.indicator (fun _ => M) u := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with u hu
    by_cases h : u ∈ A
    · rw [indicator_of_mem h]
      linarith only [hbad u h,hH0 u hu]
    · rw [indicator_of_notMem h,add_zero]
      exact hgood u hu h
  have hνA : ν.real A ≤ e := by
    rw [measureReal_def,Measure.restrict_apply hA,Set.inter_eq_left.mpr hAs]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol).trans_eq (ENNReal.toReal_ofReal he)
  change |∫ u,F u ∂ν| ≤ (∫ u,H u ∂ν)+M*e
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ u, ‖F u‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ u,H u+A.indicator (fun _ => M) u ∂ν :=
      integral_mono_ae hF.norm (hH.add hI) (by filter_upwards [hpt] with u hu; exact hu)
    _ = (∫ u,H u ∂ν)+ν.real A*M := by
      rw [integral_add hH hI,integral_indicator_const _ hA]; rfl
    _ ≤ _ := add_le_add le_rfl ((mul_le_mul_of_nonneg_right hνA hM).trans_eq (mul_comm _ _))

/-- A small exceptional length and a derivative cap give an endpoint bound
using only the initial good time. No random-time product-law estimate. -/
theorem outer_primitive_endpoint {S e m M : ℝ} (he : 0 < e) (hM : 0 ≤ M)
    (P D : ℝ → ℝ) (A : Set ℝ)
    (hvol : volume A ≤ ENNReal.ofReal e)
    (hD : ∀ u ∈ Icc 0 S, HasDerivAt P (D u) u)
    (hcap : ∀ u ∈ Icc 0 S, |D u| ≤ M)
    (hzero : |P 0| ≤ m) (hgood : ∀ u ∈ Icc 0 S, u ∉ A → |P u| ≤ m) :
    ∀ t ∈ Icc 0 S, |P t| ≤ m+2*M*e := by
  intro t ht
  have hfind : ∃ s ∈ Icc 0 t, t-s ≤ 2*e ∧ |P s| ≤ m := by
    by_cases h : t ≤ 2*e
    · exact ⟨0,⟨le_rfl,ht.1⟩,by linarith,hzero⟩
    · have hnn : 0 ≤ t-2*e := by linarith
      have hnot : ¬ Icc (t-2*e) t ⊆ A := by
        intro hh
        have hv := (measure_mono hh).trans hvol
        rw [Real.volume_Icc,show t-(t-2*e) = 2*e by ring] at hv
        have h := (ENNReal.ofReal_le_ofReal_iff he.le).mp hv
        linarith
      obtain ⟨s,hs,hsA⟩ := not_subset.mp hnot
      exact ⟨s,⟨hnn.trans hs.1,hs.2⟩,by linarith [hs.1],hgood s ⟨hnn.trans hs.1,hs.2.trans ht.2⟩ hsA⟩
  obtain ⟨s,hs,hst,hPs⟩ := hfind
  have hbound := Convex.norm_image_sub_le_of_norm_deriv_le (f:=P) (C:=M)
    (fun v hv => (hD v hv).differentiableAt)
    (fun v hv => by rw [(hD v hv).deriv,Real.norm_eq_abs]; exact hcap v hv)
    (convex_Icc 0 S) (show s ∈ Icc 0 S from ⟨hs.1,hs.2.trans ht.2⟩) ht
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs.2)] at hbound
  have hh : |P t| ≤ |P t-P s|+|P s| := by simpa only [sub_add_cancel] using abs_add_le (P t-P s) (P s)
  calc _ ≤ M*(t-s)+m := hh.trans (add_le_add hbound hPs)
    _ ≤ _ := by nlinarith [mul_nonneg hM (sub_nonneg.mpr hst)]

/-- Integrate the (possibly only measurable) derivative of the primitive.
Endpoints are true closed-interval endpoints; no a.e. replacement of the
primitive identity. -/
theorem outer_integrated_chain {t : ℝ} (ht : 0 ≤ t)
    (P F B E : ℝ → ℝ)
    (hF : IntegrableOn F (Icc 0 t) volume)
    (hB : IntegrableOn B (Icc 0 t) volume)
    (hE : IntegrableOn E (Icc 0 t) volume)
    (hD : ∀ u ∈ Icc 0 t, HasDerivAt P (-F u+B u+E u) u) :
    |∫ u in Icc 0 t, F u| ≤ |P t|+|P 0|+
      |∫ u in Icc 0 t, B u|+|∫ u in Icc 0 t, E u| := by
  have hI : IntegrableOn (fun u => -F u+B u+E u) (Icc 0 t) volume := by
    convert (hF.neg.add hB).add hE using 1
  have hi : IntervalIntegrable (fun u => -F u+B u+E u) volume 0 t :=
    (show IntegrableOn (fun u => -F u+B u+E u) (uIcc 0 t) volume by simpa only [uIcc_of_le ht] using hI).intervalIntegrable
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => hD u (by simpa [uIcc_of_le ht] using hu)) hi
  rw [intervalIntegral.integral_of_le ht,← integral_Icc_eq_integral_Ioc] at hf
  have he1 := integral_add (hF.neg.add hB) hE
  have he2 := integral_add hF.neg hB
  simp only [Pi.add_apply,Pi.neg_apply] at he1 he2
  rw [he1,he2,integral_neg] at hf
  have heq : (∫ u in Icc 0 t, F u) = -P t+P 0+(∫ u in Icc 0 t, B u)+(∫ u in Icc 0 t, E u) := by linarith
  rw [heq]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (by simpa using abs_add_le (-P t) (P 0)) le_rfl)) le_rfl)

end RepulsiveChaos
