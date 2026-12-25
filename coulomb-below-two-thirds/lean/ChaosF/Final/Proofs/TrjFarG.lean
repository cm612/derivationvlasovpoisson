module

public import ChaosF.Final.Proofs.TrjFarB0
public import RepulsiveChaos.Step.Exterior.Mean
public import ChaosF.Final.Proofs.TbaA

/-! # Part F, `F3`, helper file G: the mean-field estimate (prefix `trf_`)

* `trfG D z = 1{‖z‖ ≤ D} (‖z‖⁻² + D⁻²)`, a majorant of the defect `‖K_D(z) - K(z)‖` (`trf_kernel_defect`).
* `trf_integral_trfG`: `∫ trfG D = (3 |B₁| + |B̄₁|) D` (radial integrals of `RepulsiveChaos`).
* `trf_mean_field_core`: `‖m_t(x) - E_t(x)‖ ≤ ‖ρ‖_∞ ∫ trfG D` with the bounded density `rhoBound`.
* `trf_mean_field_proof`: the statement of `trf_mean_field` (used by `TrjFarB`). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical Finset

/-- The majorant of the kernel defect: `1{‖z‖ ≤ D} (‖z‖⁻² + D⁻²)`. -/
noncomputable def trfG (D : ℝ) (z : ChaosF.Pos) : ℝ :=
  (if ‖z‖ ≤ D then (‖z‖ ^ 2)⁻¹ else 0) + (if ‖z‖ ≤ D then (D ^ 2)⁻¹ else 0)

lemma trfG_nonneg {D : ℝ} (hD : 0 < D) (z : ChaosF.Pos) : 0 ≤ trfG D z := by
  unfold trfG
  split_ifs <;> positivity

lemma trf_integrable_ball_const (D c : ℝ) :
    Integrable (fun z : ChaosF.Pos => if ‖z‖ ≤ D then c else 0) := by
  have h : (fun z : ChaosF.Pos => if ‖z‖ ≤ D then c else 0) =
      (Metric.closedBall (0 : ChaosF.Pos) D).indicator (fun _ => c) := by
    funext z
    simp [Set.indicator_apply, Metric.mem_closedBall, dist_zero_right]
  rw [h, integrable_indicator_iff measurableSet_closedBall]
  exact integrableOn_const measure_closedBall_lt_top.ne

lemma trf_vol_closedBall {D : ℝ} (hD : 0 ≤ D) :
    (volume (Metric.closedBall (0 : ChaosF.Pos) D)).toReal =
      D ^ 3 * (volume (Metric.closedBall (0 : ChaosF.Pos) 1)).toReal := by
  rw [Measure.addHaar_closedBall' volume 0 hD, ENNReal.toReal_mul]
  simp only [finrank_euclideanSpace_fin]
  rw [ENNReal.toReal_ofReal (pow_nonneg hD 3)]

lemma trf_integral_ball_const {D : ℝ} (hD : 0 ≤ D) (c : ℝ) :
    ∫ z : ChaosF.Pos, (if ‖z‖ ≤ D then c else 0) =
      c * (D ^ 3 * (volume (Metric.closedBall (0 : ChaosF.Pos) 1)).toReal) := by
  have h : (fun z : ChaosF.Pos => if ‖z‖ ≤ D then c else 0) =
      (Metric.closedBall (0 : ChaosF.Pos) D).indicator (fun _ => c) := by
    funext z
    simp [Set.indicator_apply, Metric.mem_closedBall, dist_zero_right]
  rw [h, integral_indicator_const c measurableSet_closedBall, smul_eq_mul, measureReal_def,
    trf_vol_closedBall hD]
  ring

/-- The kernel defect is dominated by `trfG`. -/
lemma trf_kernel_defect {N : ℕ} (hN : 1 ≤ N) (z : ChaosF.Pos) :
    ‖trfK N z - CoulombCutoff.coulombKernel 1 z‖ ≤ trfG (trfD N) z := by
  unfold trfG
  by_cases h : ‖z‖ ≤ trfD N
  · rw [if_pos h, if_pos h]
    have := trf_near hN z
    linarith
  · rw [if_neg h, if_neg h]
    have h' : trfD N ≤ ‖z‖ := le_of_lt (not_le.1 h)
    rw [trfK_far hN h', sub_self, norm_zero]
    simp

lemma trf_K_measurable (N : ℕ) : Measurable (trfK N) := by
  unfold trfK
  exact ((measurable_norm.max measurable_const).pow_const 3 |>.inv).smul measurable_id

/-- The integral of the majorant: `∫ trfG D = (3 |B₁| + |B̄₁|) D`. -/
lemma trf_integral_trfG {N : ℕ} (hN : 1 ≤ N) :
    ∫ z : ChaosF.Pos, trfG (trfD N) z =
      (3 * RepulsiveChaos.ballVol + (volume (Metric.closedBall (0 : ChaosF.Pos) 1)).toReal) * trfD N := by
  have hD : 0 < trfD N := trfD_pos hN
  unfold trfG
  rw [integral_add (RepulsiveChaos.integrable_inv_sq_ball (trfD N))
    (trf_integrable_ball_const _ _), RepulsiveChaos.integral_inv_sq_ball hD.le,
    trf_integral_ball_const hD.le]
  have hD0 : trfD N ≠ 0 := hD.ne'
  field_simp

lemma trfG_integrable {D : ℝ} (_hD : 0 < D) : Integrable (trfG D) := by
  unfold trfG
  exact (RepulsiveChaos.integrable_inv_sq_ball D).add (trf_integrable_ball_const _ _)

/-- The density bound gives the mean-field estimate before the radial integral is evaluated. -/
lemma trf_mean_field_core {T pad Cf cf : ℝ} {f : ℝ → ChaosF.Phase → ℝ} (hf : BaseData T pad Cf cf f)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) {N : ℕ} (hN : 1 ≤ N) (x : ChaosF.Pos) :
    ‖trfM f t N x - ChaosF.E f t x‖ ≤
      RepulsiveChaos.rhoBound Cf cf * ∫ z : ChaosF.Pos, trfG (trfD N) z := by
  have hR : DensData T pad Cf cf f := hf.toDensData
  have hD : 0 < trfD N := trfD_pos hN
  have hρint : Integrable (CoulombCutoff.spatialDensity f t) :=
    ChaosF.Tba.tba_spatial_integrable hR ht
  have hρmeas : Measurable (CoulombCutoff.spatialDensity f t) :=
    ChaosF.Tba.tba_spatial_measurable hR ht
  have hρle : ∀ y, CoulombCutoff.spatialDensity f t y ≤ RepulsiveChaos.rhoBound Cf cf :=
    ChaosF.Tba.tba_spatial_le hR ht
  have hρnn : ∀ y, 0 ≤ CoulombCutoff.spatialDensity f t y :=
    ChaosF.Tba.tba_spatial_nonneg hR ht
  have hB : 0 ≤ RepulsiveChaos.rhoBound Cf cf := RepulsiveChaos.rhoBound_nonneg hf.C_pos.le
  have hKint : Integrable (fun y => CoulombCutoff.spatialDensity f t y • trfK N (x - y)) := by
    refine Integrable.mono' (hρint.mul_const ((trfD N ^ 2)⁻¹)) ?_ (Filter.Eventually.of_forall fun y => ?_)
    · exact (hρmeas.smul ((trf_K_measurable N).comp (measurable_const.sub measurable_id))).aestronglyMeasurable
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρnn y)]
      exact mul_le_mul_of_nonneg_left (trfK_norm_le hN _) (hρnn y)
  have hEint : Integrable (fun y => CoulombCutoff.spatialDensity f t y •
      CoulombCutoff.coulombKernel 1 (x - y)) :=
    ChaosF.Tba.tba_integrable_rho_coul hR ht x
  have hEq : trfM f t N x - ChaosF.E f t x =
      ∫ y, CoulombCutoff.spatialDensity f t y • (trfK N (x - y) - CoulombCutoff.coulombKernel 1 (x - y)) := by
    have hM : trfM f t N x = ∫ y, CoulombCutoff.spatialDensity f t y • trfK N (x - y) := rfl
    have hE : ChaosF.E f t x =
        ∫ y, CoulombCutoff.spatialDensity f t y • CoulombCutoff.coulombKernel 1 (x - y) := rfl
    rw [hM, hE, ← integral_sub hKint hEint]
    congr 1
    funext y
    rw [smul_sub]
  have hGint : Integrable (fun y => RepulsiveChaos.rhoBound Cf cf * trfG (trfD N) (x - y)) :=
    (((trfG_integrable hD).comp_sub_left x)).const_mul _
  rw [hEq]
  calc ‖∫ y, CoulombCutoff.spatialDensity f t y •
        (trfK N (x - y) - CoulombCutoff.coulombKernel 1 (x - y))‖
      ≤ ∫ y, ‖CoulombCutoff.spatialDensity f t y •
        (trfK N (x - y) - CoulombCutoff.coulombKernel 1 (x - y))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, RepulsiveChaos.rhoBound Cf cf * trfG (trfD N) (x - y) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun y => norm_nonneg _) hGint
          (ae_of_all _ fun y => ?_)
        dsimp only
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρnn y)]
        exact mul_le_mul (hρle y) (trf_kernel_defect hN (x - y)) (norm_nonneg _) hB
    _ = RepulsiveChaos.rhoBound Cf cf * ∫ z : ChaosF.Pos, trfG (trfD N) z := by
        rw [integral_const_mul, integral_sub_left_eq_self _ volume x]

/-- **Mean field** (the statement of `TrjFarB.trf_mean_field`). -/
theorem trf_mean_field_proof (T pad Cf cf : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → ChaosF.Phase → ℝ,
    BaseData T pad Cf cf f → ∀ N : ℕ, 1 ≤ N → ∀ t ∈ Icc 0 T, ∀ x : ChaosF.Pos,
      ‖trfM f t N x - ChaosF.E f t x‖ ≤ C * trfD N := by
  refine ⟨1 + |RepulsiveChaos.rhoBound Cf cf *
    (3 * RepulsiveChaos.ballVol + (volume (Metric.closedBall (0 : ChaosF.Pos) 1)).toReal)|, by positivity,
    fun f hf N hN t ht x => ?_⟩
  have htw : t ∈ paddedWindow T pad :=
    ⟨by linarith [ht.1, hf.pad_pos], by linarith [ht.2, hf.pad_pos]⟩
  have h := trf_mean_field_core hf htw hN x
  rw [trf_integral_trfG hN] at h
  have hD : 0 < trfD N := trfD_pos hN
  have h1 : RepulsiveChaos.rhoBound Cf cf *
      ((3 * RepulsiveChaos.ballVol + (volume (Metric.closedBall (0 : ChaosF.Pos) 1)).toReal) * trfD N) =
      (RepulsiveChaos.rhoBound Cf cf *
        (3 * RepulsiveChaos.ballVol + (volume (Metric.closedBall (0 : ChaosF.Pos) 1)).toReal)) * trfD N := by
    ring
  have h2 := le_abs_self (RepulsiveChaos.rhoBound Cf cf *
    (3 * RepulsiveChaos.ballVol + (volume (Metric.closedBall (0 : ChaosF.Pos) 1)).toReal))
  calc ‖trfM f t N x - ChaosF.E f t x‖ ≤ _ := h
    _ = _ := h1
    _ ≤ |RepulsiveChaos.rhoBound Cf cf *
        (3 * RepulsiveChaos.ballVol + (volume (Metric.closedBall (0 : ChaosF.Pos) 1)).toReal)| * trfD N :=
          mul_le_mul_of_nonneg_right h2 hD.le
    _ ≤ (1 + |RepulsiveChaos.rhoBound Cf cf *
        (3 * RepulsiveChaos.ballVol + (volume (Metric.closedBall (0 : ChaosF.Pos) 1)).toReal)|) * trfD N :=
          mul_le_mul_of_nonneg_right (by linarith) hD.le

end ChaosF.Proofs
