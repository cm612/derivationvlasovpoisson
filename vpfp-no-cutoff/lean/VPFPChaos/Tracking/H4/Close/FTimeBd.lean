module

public import VPFPChaos.Tracking.H4.Close.FTimeMeas
public import VPFPChaos.Tracking.H4.H4WeightBounds

/-!
# H4 closing: interval integrability and the `ENNReal` to real conversion of `g_j`

Two tools for the time bounds of `U`, `g_1`, `g_2`: a function which agrees on `(0,t)` with a
measurable function and is bounded there is interval integrable on `[0,t]`; and the
`ENNReal`-valued `g_j` of the A4 interface equals the `ENNReal` image of the real `trkH4_gj`
when the velocity gradient is continuous and bounded.

Main declarations: `trkH4f_intervalIntegrable_of_ae`, `trkH4f_lintegral_rpow_eq`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open CoulombCutoff MeasureTheory Set Filter
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- A function agreeing on `(0,t)` with a measurable function and bounded there is interval
integrable on `[0,t]`. -/
lemma trkH4f_intervalIntegrable_of_ae {f g : ℝ → ℝ} {t M : ℝ} (ht : 0 ≤ t)
    (hg : Measurable g) (hM : ∀ s ∈ Ioo (0 : ℝ) t, |f s| ≤ M)
    (heq : ∀ s ∈ Ioo (0 : ℝ) t, f s = g s) :
    IntervalIntegrable f volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  have h1 : Ioo (0 : ℝ) t =ᵐ[volume] Ioc 0 t := Ioo_ae_eq_Ioc
  have h2 : ∀ᵐ x ∂(volume.restrict (Ioc (0 : ℝ) t)), x ∈ Ioo (0 : ℝ) t := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [h1] with x hx
    intro hxI
    rw [hx]
    exact hxI
  have hconst : IntegrableOn (fun _ : ℝ => M) (Ioc (0 : ℝ) t) volume :=
    integrableOn_const (by simp)
  refine Integrable.mono' hconst (hg.aestronglyMeasurable.restrict.congr ?_) ?_
  · filter_upwards [h2] with x hx
    exact (heq x hx).symm
  · filter_upwards [h2] with x hx
    rw [Real.norm_eq_abs]
    exact hM x hx

/-- **The `ENNReal` to real conversion.** For a continuous bounded `G` on a phase space,
`(∫⁻ ofReal(|G|^e w))^r = ofReal((∫ |G|^e w)^r)` with `e, r ≥ 0`. -/
lemma trkH4f_lintegral_rpow_eq {m lam e r M : ℝ} (hm : 3 < m) (hlam : 0 < lam)
    (he : 0 ≤ e) (hr : 0 ≤ r) {G : Phase → Pos} (hc : Continuous G) (hM0 : 0 ≤ M)
    (hM : ∀ z, ‖G z‖ ≤ M) :
    (∫⁻ z : Phase, ENNReal.ofReal (‖G z‖ ^ e * trkH4_w m lam z)) ^ r =
      ENNReal.ofReal ((∫ z : Phase, ‖G z‖ ^ e * trkH4_w m lam z) ^ r) := by
  have hwi : Integrable (trkH4_w m lam) (volume : Measure Phase) :=
    trkH4_weight_integrable hm hlam
  have hfc : Continuous fun z : Phase => ‖G z‖ ^ e * trkH4_w m lam z := by
    refine Continuous.mul ?_ ?_
    · exact (hc.norm).rpow_const (fun _ => Or.inr he)
    · unfold trkH4_w
      apply Continuous.mul
      · apply Continuous.rpow_const
        · fun_prop
        · intro _
          exact Or.inl (by positivity)
      · exact Real.continuous_exp.comp (by fun_prop)
  have hint : Integrable (fun z : Phase => ‖G z‖ ^ e * trkH4_w m lam z) volume := by
    refine Integrable.mono' (hwi.const_mul (M ^ e)) hfc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    have hnn : 0 ≤ trkH4_w m lam z := by
      unfold trkH4_w
      exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hnn)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) (hM z) he) hnn
  have hpt : ∀ z : Phase, 0 ≤ ‖G z‖ ^ e * trkH4_w m lam z := by
    intro z
    have hw : 0 ≤ trkH4_w m lam z := by
      unfold trkH4_w
      exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
    exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hw
  have hI : 0 ≤ ∫ z : Phase, ‖G z‖ ^ e * trkH4_w m lam z := integral_nonneg hpt
  have hL : ∫⁻ z : Phase, ENNReal.ofReal (‖G z‖ ^ e * trkH4_w m lam z) =
      ENNReal.ofReal (∫ z : Phase, ‖G z‖ ^ e * trkH4_w m lam z) :=
    (ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hpt)).symm
  rw [hL, ENNReal.ofReal_rpow_of_nonneg hI hr]

end VPFPChaos.Tracking.H4.Close
