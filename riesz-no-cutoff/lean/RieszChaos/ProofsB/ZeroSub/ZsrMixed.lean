module

public import RieszChaos.ProofsB.ZeroSub.ZsrDerivative

/-! # First phase derivatives of the terminal derivative -/
@[expose] public section

open MeasureTheory

namespace RieszChaos.ProofsB

open RieszChaos.Proofs

variable {μ : Measure Phase} [IsProbabilityMeasure μ]

/-- The phase composition underlying the backward kernel. -/
noncomputable def zsrCompose (μ : Measure Phase) (a : Phase × Phase → ℝ) (x : Phase × Phase) : ℝ :=
  -(a x + a (x.2, x.1) + ∫ z, a (z, x.1) * a (z, x.2) ∂μ)

/-- Phase regularity of the nonlinear backward kernel composition. -/
theorem zsr_compose_contDiff {a : Phase × Phase → ℝ} (ha : ContDiff ℝ 1 a)
    {V D : ℝ} (hV : 0 ≤ V) (hD : 0 ≤ D)
    (hv : ∀ x, |a x| ≤ V) (hd : ∀ x, ‖fderiv ℝ a x‖ ≤ D) :
    ContDiff ℝ 1 (zsrCompose μ a) := by
  have hs : ContDiff ℝ 1 (fun x : Phase × Phase => a (x.2, x.1)) :=
    ha.comp (contDiff_snd.prodMk contDiff_fst)
  exact ((ha.add hs).add (kp11_J_contDiff ha hV hD hv hd)).neg

/-- The terminal derivative of the backward kernel expressed by the
correction and its terminal derivative. -/
noncomputable def zsrMixed (μ : Measure Phase) (a b : Phase × Phase → ℝ) (x : Phase × Phase) : ℝ :=
  -(b x + b (x.2, x.1) +
    ∫ z, b (z, x.1) * a (z, x.2) + a (z, x.1) * b (z, x.2) ∂μ)

/-- Polarisation gives the mixed composition in terms of its squares. -/
theorem zsr_mixed_eq {a b : Phase × Phase → ℝ}
    (ha : Continuous a) (hb : Continuous b) {V : ℝ}
    (hv : ∀ x, |a x| ≤ V) (hv' : ∀ x, |b x| ≤ V) :
    zsrMixed μ a b = fun x => zsrCompose μ (a + b) x - zsrCompose μ a x -
      zsrCompose μ b x - b x - b (x.2, x.1) := by
  ext x
  have hI (g h : Phase × Phase → ℝ) (hg : Continuous g) (hh : Continuous h)
      (hgv : ∀ x, |g x| ≤ V) (hhv : ∀ x, |h x| ≤ V) :
      Integrable (fun z : Phase => g (z, x.1) * h (z, x.2)) μ := by
    have hm : Continuous (fun z : Phase => g (z, x.1) * h (z, x.2)) :=
      (hg.comp (by fun_prop)).mul (hh.comp (by fun_prop))
    refine Integrable.of_bound hm.aestronglyMeasurable (V * V) (ae_of_all _ fun z => ?_)
    simp only [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hgv _) (hhv _) (abs_nonneg _) ((abs_nonneg (g (z, x.1))).trans (hgv (z, x.1)))
  have haa := hI a a ha ha hv hv
  have hab := hI a b ha hb hv hv'
  have hba := hI b a hb ha hv' hv
  have hbb := hI b b hb hb hv' hv'
  have he : (∫ z : Phase, (a + b) (z, x.1) * (a + b) (z, x.2) ∂μ) =
      (∫ z : Phase, a (z, x.1) * a (z, x.2) ∂μ) +
      (∫ z : Phase, b (z, x.1) * a (z, x.2) + a (z, x.1) * b (z, x.2) ∂μ) +
      (∫ z : Phase, b (z, x.1) * b (z, x.2) ∂μ) := by
    have hsplit := integral_add (haa.add (hba.add hab)) hbb
    have hsplit' := integral_add haa (hba.add hab)
    simp only [Pi.add_apply] at hsplit hsplit'
    rw [← hsplit', ← hsplit]
    apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    simp only [Pi.add_apply]
    ring
  simp only [zsrMixed, zsrCompose, Pi.add_apply] at *
  rw [he]
  ring

/-- The mixed composition is phase-(C¹) and obeys the phase derivative
product-weight bound. The bounds on the given kernels and their jets
are shared by the two inputs. -/
theorem zsr_mixed_contDiff_le {a b : Phase × Phase → ℝ}
    (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b)
    {w : Phase → ℝ} (hw : Integrable (fun z => w z ^ 2) μ) (hw0 : ∀ z, 0 ≤ w z)
    {V D V₀ D₀ : ℝ} (hV : 0 ≤ V) (hD : 0 ≤ D) (hV₀ : 0 ≤ V₀) (hD₀ : 0 ≤ D₀)
    (hva₀ : ∀ x, |a x| ≤ V₀) (hvb₀ : ∀ x, |b x| ≤ V₀)
    (hda₀ : ∀ x, ‖fderiv ℝ a x‖ ≤ D₀) (hdb₀ : ∀ x, ‖fderiv ℝ b x‖ ≤ D₀)
    (hva : ∀ x, |a x| ≤ V * w x.1 * w x.2)
    (hvb : ∀ x, |b x| ≤ V * w x.1 * w x.2)
    (hda : ∀ x, ‖fderiv ℝ a x‖ ≤ D * w x.1 * w x.2)
    (hdb : ∀ x, ‖fderiv ℝ b x‖ ≤ D * w x.1 * w x.2) :
    ContDiff ℝ 1 (zsrMixed μ a b) ∧ ∀ x,
      ‖fderiv ℝ (zsrMixed μ a b) x‖ ≤
        (10 * D + 12 * V * D * ∫ z, w z ^ 2 ∂μ) * w x.1 * w x.2 := by
  have hsumv : ∀ x, |(a + b) x| ≤ (2 * V) * w x.1 * w x.2 := fun x =>
    (abs_add_le _ _).trans ((add_le_add (hva x) (hvb x)).trans_eq (by ring))
  have hsumd : ∀ x, ‖fderiv ℝ (a + b) x‖ ≤ (2 * D) * w x.1 * w x.2 := by
    intro x
    rw [((ha.differentiable one_ne_zero x).hasFDerivAt.add
      (hb.differentiable one_ne_zero x).hasFDerivAt).fderiv]
    exact (norm_add_le _ _).trans ((add_le_add (hda x) (hdb x)).trans_eq (by ring))
  have hsumv₀ : ∀ x, |(a + b) x| ≤ 2 * V₀ := fun x =>
    (abs_add_le _ _).trans ((add_le_add (hva₀ x) (hvb₀ x)).trans_eq (by ring))
  have hsumd₀ : ∀ x, ‖fderiv ℝ (a + b) x‖ ≤ 2 * D₀ := by
    intro x
    rw [((ha.differentiable one_ne_zero x).hasFDerivAt.add
      (hb.differentiable one_ne_zero x).hasFDerivAt).fderiv]
    exact (norm_add_le _ _).trans ((add_le_add (hda₀ x) (hdb₀ x)).trans_eq (by ring))
  have h1 := zsr_compose_contDiff (μ := μ) (ha.add hb) (by positivity) (by positivity) hsumv₀ hsumd₀
  have h2 := zsr_compose_contDiff (μ := μ) ha hV₀ hD₀ hva₀ hda₀
  have h3 := zsr_compose_contDiff (μ := μ) hb hV₀ hD₀ hvb₀ hdb₀
  have h4 : ContDiff ℝ 1 (fun x : Phase × Phase => b (x.2, x.1)) :=
    hb.comp (contDiff_snd.prodMk contDiff_fst)
  rw [zsr_mixed_eq ha.continuous hb.continuous hva₀ hvb₀]
  constructor
  · exact ((((h1.sub h2).sub h3).sub hb).sub h4)
  · intro x
    have H := (((((h1.differentiable one_ne_zero x).hasFDerivAt.sub
      (h2.differentiable one_ne_zero x).hasFDerivAt).sub
      (h3.differentiable one_ne_zero x).hasFDerivAt).sub
      (hb.differentiable one_ne_zero x).hasFDerivAt).sub
      ((hb.differentiable one_ne_zero (x.2, x.1)).hasFDerivAt.comp x
        (hasFDerivAt_snd.prodMk hasFDerivAt_fst : HasFDerivAt _ kp11Sw x)))
    change ‖fderiv ℝ _ x‖ ≤ _
    have e := H.fderiv
    change fderiv ℝ (fun p => zsrCompose μ (a + b) p - zsrCompose μ a p -
      zsrCompose μ b p - b p - b (p.2, p.1)) x = _ at e
    rw [e]
    have j1 := zsr_fderiv_composed_le (μ := μ) (ha.add hb) hw hw0
      (B := 2 * V) (C := 2 * D) (by positivity) (by positivity) (by positivity) (by positivity)
      hsumv₀ hsumd₀ hsumv hsumd x
    have j2 := zsr_fderiv_composed_le ha hw hw0 hV hD hV₀ hD₀ hva₀ hda₀ hva hda x
    have j3 := zsr_fderiv_composed_le hb hw hw0 hV hD hV₀ hD₀ hvb₀ hdb₀ hvb hdb x
    have j4 := kp11_comp_le kp11_Sw_norm _ (mul_nonneg (mul_nonneg hD (hw0 x.2)) (hw0 x.1))
      (hdb (x.2, x.1))
    have hbound := (norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add j1 j2)) j3))
        (hdb x))) j4)
    exact hbound.trans_eq (by ring)

#print axioms zsr_compose_contDiff
#print axioms zsr_mixed_eq
#print axioms zsr_mixed_contDiff_le

end RieszChaos.ProofsB
