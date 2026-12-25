module

public import ChaosF.Final.Proofs.ThdF6

/-! # Thermal potential, F7: the joint derivative of `pot` at `(s,x)` (the analytic core of `thd_pot_joint`).

Differentiation under the integral sign in the representation `pot f t x = int ‖p.1‖⁻¹ f_t(x-p.1,p.2) dp`
(`thd_pot_eq`), with the uniform domination `thd_der_bound` on a ball of radius `min δ 1` around `(s,x)`. -/

@[expose] public section

namespace ChaosF.Thd

open MeasureTheory Set Filter Topology
open scoped ContDiff

variable {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ}

/-- The integrable majorant of `thdDer` (uniform for parameters within distance `1` of `x0`). -/
noncomputable def thdBnd (C c : ℝ) (x0 : Pos) (p : Phase) : ℝ :=
  2 * ((C * Real.exp (c * (‖x0‖ + 1))) * ((‖p.1‖⁻¹ * Real.exp (-(c * ‖p.1‖))) *
    ((‖p.2‖ + (C + 1)) * Real.exp (-(c * ‖p.2‖)))))

lemma thdBnd_int {C c : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (x0 : Pos) : Integrable (thdBnd C c x0) :=
  (thd_dom_int (C := C) hc x0 (K := C + 1) (by linarith)).const_mul 2

lemma thdDer_meas (f : ℝ → Phase → ℝ) (s : ℝ) (x : Pos) : Measurable (fun p : Phase => thdDer f (s, x) p) := by
  have hfd : Measurable (fun p : Phase => fderiv ℝ (fun r : ℝ × Phase => f r.1 r.2) (s, (x - p.1, p.2))) :=
    (measurable_fderiv ℝ (fun r : ℝ × Phase => f r.1 r.2)).comp
      (measurable_const.prodMk ((measurable_const.sub measurable_fst).prodMk measurable_snd))
  have hcomp : Measurable (fun p : Phase =>
      (fderiv ℝ (fun r : ℝ × Phase => f r.1 r.2) (s, (x - p.1, p.2))).comp thdLp) :=
    ((continuous_id.clm_comp continuous_const).measurable).comp hfd
  exact (measurable_fst.norm.inv).smul hcomp

lemma thdDer_int (hf : ThermalData γ T pad C c f) {s : ℝ} (hs : s ∈ paddedWindow T pad) (x : Pos) :
    Integrable (fun p : Phase => thdDer f (s, x) p) :=
  Integrable.mono' (thdBnd_int hf.c_pos hf.C_pos.le x) (thdDer_meas f s x).aestronglyMeasurable
    (ae_of_all _ (fun p => thd_der_bound hf hs hf.c_pos (by simp) p))

theorem thd_pot_joint_aux {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) {s : ℝ}
    (hs : s ∈ paddedWindow T pad) (x : Pos) :
    HasFDerivAt (fun p : ℝ × Pos => pot f p.1 p.2)
      (dtPot f s x • ContinuousLinearMap.fst ℝ ℝ Pos + (innerSL ℝ (-(E f s x))).comp (ContinuousLinearMap.snd ℝ ℝ Pos))
      (s, x) := by
  have hc : 0 < c := hf.c_pos
  have hWo : IsOpen (paddedWindow T pad) := isOpen_Ioo
  obtain ⟨δ, hδ0, hδW⟩ := Metric.isOpen_iff.1 hWo s hs
  have hε0 : 0 < min δ 1 := lt_min hδ0 one_pos
  have hball : Metric.ball ((s, x) : ℝ × Pos) (min δ 1) ∈ 𝓝 ((s, x) : ℝ × Pos) :=
    Metric.ball_mem_nhds _ hε0
  have hprops : ∀ {q : ℝ × Pos}, q ∈ Metric.ball ((s, x) : ℝ × Pos) (min δ 1) →
      q.1 ∈ paddedWindow T pad ∧ ‖q.2 - x‖ ≤ 1 :=
    fun hq => thd_ball_props (min_le_left _ _) (min_le_right _ _) hδW hq
  have hmeasF : ∀ q : ℝ × Pos, q.1 ∈ paddedWindow T pad →
      Measurable (fun p : Phase => ‖p.1‖⁻¹ * f q.1 (q.2 - p.1, p.2)) := by
    intro q hq
    exact (measurable_fst.norm.inv).mul ((thd_f_cont hf hq).measurable.comp
      ((measurable_const.sub measurable_fst).prodMk measurable_snd))
  have hF_meas : ∀ᶠ q in 𝓝 ((s, x) : ℝ × Pos),
      AEStronglyMeasurable (fun p : Phase => ‖p.1‖⁻¹ * f q.1 (q.2 - p.1, p.2)) volume :=
    Filter.eventually_of_mem hball (fun q hq => (hmeasF q (hprops hq).1).aestronglyMeasurable)
  have hF0 : Integrable (fun p : Phase => ‖p.1‖⁻¹ * f s (x - p.1, p.2)) := thd_int_pot hf hs hc x
  have hdiff : ∀ᵐ p ∂(volume : Measure Phase), ∀ q ∈ Metric.ball ((s, x) : ℝ × Pos) (min δ 1),
      HasFDerivAt (fun q : ℝ × Pos => ‖p.1‖⁻¹ * f q.1 (q.2 - p.1, p.2)) (thdDer f q p) q :=
    ae_of_all _ (fun p q hq => (thdDer_hasFD hf (hprops hq).1 p q rfl).const_mul _)
  have hbound : ∀ᵐ p ∂(volume : Measure Phase), ∀ q ∈ Metric.ball ((s, x) : ℝ × Pos) (min δ 1),
      ‖thdDer f q p‖ ≤ thdBnd C c x p :=
    ae_of_all _ (fun p q hq => thd_der_bound hf (hprops hq).1 hc (hprops hq).2 p)
  have key : HasFDerivAt (fun q : ℝ × Pos => ∫ p : Phase, ‖p.1‖⁻¹ * f q.1 (q.2 - p.1, p.2))
      (∫ p : Phase, thdDer f (s, x) p) (s, x) :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le hball hF_meas hF0
      (thdDer_meas f s x).aestronglyMeasurable hbound (thdBnd_int hc hf.C_pos.le x) hdiff
  have hEq : (fun p : ℝ × Pos => pot f p.1 p.2) =ᶠ[𝓝 ((s, x) : ℝ × Pos)]
      (fun q : ℝ × Pos => ∫ p : Phase, ‖p.1‖⁻¹ * f q.1 (q.2 - p.1, p.2)) :=
    Filter.eventually_of_mem hball (fun q hq => thd_pot_eq hf (hprops hq).1 hc q.2)
  have hval : (∫ p : Phase, thdDer f (s, x) p) =
      dtPot f s x • ContinuousLinearMap.fst ℝ ℝ Pos + (innerSL ℝ (-(E f s x))).comp (ContinuousLinearMap.snd ℝ ℝ Pos) := by
    refine ContinuousLinearMap.ext fun v => ?_
    rw [ContinuousLinearMap.integral_apply (thdDer_int hf hs x) v]
    simp only [thdDer_apply hf hs x]
    rw [integral_add ((thdDt_int hf hs x).const_mul v.1) (thdB_int hf hs x v.2), integral_const_mul,
      thdDt_integral hf hs x, thdB_integral hf hs x v.2]
    simp [innerSL_apply_apply, inner_neg_left, mul_comm]
  have hfin := key.congr_of_eventuallyEq hEq
  rw [hval] at hfin
  exact hfin

end ChaosF.Thd
