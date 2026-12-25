module

public import ChaosF.Final.Proofs.ThdF2

/-! # Thermal potential, F3: smoothness and bounds of the data `f` on the window, the time derivative
`partial_t f = -(v . grad_x f + E . grad_v f)` in the form `fderiv F (t,z) (1,0) = -fderiv f_t z (v, E)`, and the
vanishing `int grad_v f dv = 0` (integration by parts with the constant function `1`). -/

@[expose] public section

namespace ChaosF.Thd

open MeasureTheory Set Filter Topology
open scoped ContDiff

variable {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ}

lemma thd_norm_pair_le (a b : Pos) : ‖((a, b) : Phase)‖ ≤ ‖a‖ + ‖b‖ := by
  rw [Prod.norm_def]
  exact max_le (by linarith [norm_nonneg b]) (by linarith [norm_nonneg a])

lemma thd_f_cont (hf : ThermalData γ T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) :
    Continuous (f t) := by
  have hc : ContinuousOn (fun p : ℝ × Phase => f p.1 p.2) (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
    hf.smooth.continuousOn
  have hm : MapsTo (fun z : Phase => (t, z)) univ (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
    fun z _ => ⟨ht, mem_univ _⟩
  have h1 : ContinuousOn (fun z : Phase => f t z) univ :=
    hc.comp (Continuous.prodMk continuous_const continuous_id).continuousOn hm
  exact continuousOn_univ.1 h1

lemma thd_f_slice_cd (hf : ThermalData γ T pad C c f) {s : ℝ} (hs : s ∈ paddedWindow T pad) (v : Pos) :
    ContDiff ℝ 1 (fun z : Pos => f s (z, v)) := by
  have hc : ContDiffOn ℝ 1 (fun p : ℝ × Phase => f p.1 p.2) (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
    hf.smooth.of_le (by simp)
  have hm : ContDiffOn ℝ 1 (fun z : Pos => ((s, (z, v)) : ℝ × Phase)) univ :=
    (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)).contDiffOn
  have hmaps : MapsTo (fun z : Pos => ((s, (z, v)) : ℝ × Phase)) univ
      (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
    fun z _ => ⟨hs, mem_univ _⟩
  exact contDiffOn_univ.1 (hc.comp hm hmaps)

lemma thd_fdF (hf : ThermalData γ T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) :
    HasFDerivAt (fun p : ℝ × Phase => f p.1 p.2) (fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (t, z)) (t, z) := by
  have hopen : IsOpen (paddedWindow T pad ×ˢ (univ : Set Phase)) := isOpen_Ioo.prod isOpen_univ
  have hmem : (t, z) ∈ paddedWindow T pad ×ˢ (univ : Set Phase) := ⟨ht, mem_univ _⟩
  exact ((hf.smooth.differentiableOn (by simp)).differentiableAt (hopen.mem_nhds hmem)).hasFDerivAt

/-- The inclusion `z ↦ (t, z)` with its derivative `(0, id)`. -/
lemma thd_incl_t (t : ℝ) (z : Phase) :
    HasFDerivAt (fun z' : Phase => (t, z')) ((0 : Phase →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Phase)) z :=
  (hasFDerivAt_const t z).prodMk (hasFDerivAt_id z)

lemma thd_ft_hasFD (hf : ThermalData γ T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) :
    HasFDerivAt (f t) (fderiv ℝ (f t) z) z := by
  have hd : DifferentiableAt ℝ (f t) z := ((thd_fdF hf ht z).comp z (thd_incl_t t z)).differentiableAt
  exact hd.hasFDerivAt

lemma thd_fdf_apply (hf : ThermalData γ T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (z w : Phase) :
    fderiv ℝ (f t) z w = fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (t, z) (0, w) := by
  have h2 := (thd_fdF hf ht z).comp z (thd_incl_t t z)
  have h3 : fderiv ℝ (f t) z = (fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (t, z)).comp
      ((0 : Phase →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Phase)) := h2.fderiv
  rw [h3]
  simp

lemma thd_dt_eq (hf : ThermalData γ T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) :
    fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (t, z) (1, 0) = -(fderiv ℝ (f t) z (z.2, E f t z.1)) := by
  have hEq := hf.equation t ht z
  have hsplit : ((1 : ℝ), (z.2, E f t z.1)) = ((1 : ℝ), (0 : Phase)) + ((0 : ℝ), (z.2, E f t z.1)) := by
    simp
  rw [hsplit, map_add, ← thd_fdf_apply hf ht] at hEq
  linarith

lemma thd_E_bound (hf : ThermalData γ T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (x : Pos) :
    ‖E f t x‖ ≤ C := by
  have := hf.field_derivatives t ht (x, 0) 0 (by norm_num)
  simpa [norm_iteratedFDeriv_zero] using this

lemma thd_dt_bound (hf : ThermalData γ T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) :
    ‖fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (t, z) (1, 0)‖ ≤ ‖fderiv ℝ (f t) z‖ * (‖z.2‖ + C) := by
  rw [thd_dt_eq hf ht, norm_neg]
  have hE := thd_E_bound hf ht z.1
  calc ‖fderiv ℝ (f t) z (z.2, E f t z.1)‖ ≤ ‖fderiv ℝ (f t) z‖ * ‖((z.2, E f t z.1) : Phase)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖fderiv ℝ (f t) z‖ * (‖z.2‖ + C) :=
        mul_le_mul_of_nonneg_left ((thd_norm_pair_le _ _).trans (by linarith)) (norm_nonneg _)

/-- Product-form pointwise bound of the density. -/
lemma thd_f_bound_prod (hf : ThermalData γ T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) :
    ‖f t z‖ ≤ C * (Real.exp (-(c * ‖z.1‖)) * Real.exp (-(c * ‖z.2‖))) := by
  have h := hf.density_derivatives t ht z 0 (by norm_num)
  simp only [norm_iteratedFDeriv_zero] at h
  have e1 : Real.exp (-c * (‖z.1‖ + ‖z.2‖)) = Real.exp (-(c * ‖z.1‖)) * Real.exp (-(c * ‖z.2‖)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e1] at h
  exact h

lemma thd_fd_bound_prod (hf : ThermalData γ T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) :
    ‖fderiv ℝ (f t) z‖ ≤ C * (Real.exp (-(c * ‖z.1‖)) * Real.exp (-(c * ‖z.2‖))) := by
  have h := hf.density_derivatives t ht z 1 (by norm_num)
  rw [norm_iteratedFDeriv_one] at h
  have e1 : Real.exp (-c * (‖z.1‖ + ‖z.2‖)) = Real.exp (-(c * ‖z.1‖)) * Real.exp (-(c * ‖z.2‖)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e1] at h
  exact h

/-- Derivative of the velocity slice. -/
lemma thd_slice_v_fderiv (hf : ThermalData γ T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (z v e : Pos) : fderiv ℝ (fun v' : Pos => f t (z, v')) v e = fderiv ℝ (f t) (z, v) (0, e) := by
  have hc : HasFDerivAt (fun v' : Pos => ((z, v') : Phase))
      ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos)) v :=
    (hasFDerivAt_const z v).prodMk (hasFDerivAt_id v)
  have h2 := (thd_ft_hasFD hf ht (z, v)).comp v hc
  have h3 : fderiv ℝ (fun v' : Pos => f t (z, v')) v = (fderiv ℝ (f t) (z, v)).comp
      ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos)) := h2.fderiv
  rw [h3]
  simp

/-- Derivative of the position slice. -/
lemma thd_slice_z_fderiv (hf : ThermalData γ T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (z v e : Pos) : fderiv ℝ (fun z' : Pos => f t (z', v)) z e = fderiv ℝ (f t) (z, v) (e, 0) := by
  have hc : HasFDerivAt (fun z' : Pos => ((z', v) : Phase))
      ((ContinuousLinearMap.id ℝ Pos).prod (0 : Pos →L[ℝ] Pos)) z :=
    (hasFDerivAt_id z).prodMk (hasFDerivAt_const v z)
  have h2 := (thd_ft_hasFD hf ht (z, v)).comp z hc
  have h3 : fderiv ℝ (fun z' : Pos => f t (z', v)) z = (fderiv ℝ (f t) (z, v)).comp
      ((ContinuousLinearMap.id ℝ Pos).prod (0 : Pos →L[ℝ] Pos)) := h2.fderiv
  rw [h3]
  simp

lemma thd_f_v_int (hf : ThermalData γ T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (hc : 0 < c)
    (z : Pos) : Integrable (fun v : Pos => f t (z, v)) := by
  refine ((thb_w_integrable hc).const_mul (C * Real.exp (-(c * ‖z‖)))).mono' ?_ (Eventually.of_forall fun v => ?_)
  · exact ((thd_f_cont hf ht).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · refine (thd_f_bound_prod hf ht (z, v)).trans (le_of_eq ?_)
    simp only [thb_w]
    ring

lemma thd_fd_v_int (hf : ThermalData γ T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (hc : 0 < c)
    (z e : Pos) : Integrable (fun v : Pos => fderiv ℝ (f t) (z, v) (0, e)) := by
  refine ((thb_w_integrable hc).const_mul (C * Real.exp (-(c * ‖z‖)) * ‖e‖)).mono' ?_
    (Eventually.of_forall fun v => ?_)
  · have hm : Measurable (fun v : Pos => fderiv ℝ (f t) (z, v)) :=
      (measurable_fderiv ℝ (f t)).comp (measurable_const.prodMk measurable_id)
    exact (((ContinuousLinearMap.apply ℝ ℝ (((0 : Pos), e) : Phase)).continuous.measurable).comp hm).aestronglyMeasurable
  · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have h1 := thd_fd_bound_prod hf ht (z, v)
    have h2 : ‖((0, e) : Phase)‖ = ‖e‖ := by simp
    rw [h2]
    have h3 := mul_le_mul_of_nonneg_right h1 (norm_nonneg e)
    refine le_of_le_of_eq h3 ?_
    simp only [thb_w]
    ring

/-- The vanishing of the velocity derivative: `int grad_v f dv = 0` (integration by parts with `1`). -/
lemma thd_vel_zero (hf : ThermalData γ T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (hc : 0 < c)
    (z e : Pos) : ∫ v : Pos, fderiv ℝ (f t) (z, v) (0, e) = 0 := by
  have hdiff : ∀ v : Pos, DifferentiableAt ℝ (fun v' : Pos => f t (z, v')) v := fun v =>
    ((thd_ft_hasFD hf ht (z, v)).comp v ((hasFDerivAt_const z v).prodMk (hasFDerivAt_id v))).differentiableAt
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun _ : Pos => (1 : ℝ)) (g := fun v : Pos => f t (z, v)) (v := e)
    (by simpa using (integrable_zero Pos ℝ volume : Integrable (fun _ : Pos => (0 : ℝ))))
    (by
      simp only [one_mul, thd_slice_v_fderiv hf ht]
      exact thd_fd_v_int hf ht hc z e)
    (by simpa using thd_f_v_int hf ht hc z)
    (fun x _ => differentiableAt_const _) (fun x _ => hdiff x)
  simpa [thd_slice_v_fderiv hf ht] using key

end ChaosF.Thd
