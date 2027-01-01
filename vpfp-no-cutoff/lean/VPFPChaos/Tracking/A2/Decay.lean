module

public import VPFPChaos.Tracking.A2.Symmetry

/-!
# A2: cubic decay and `L^q` integrability of the mollified second Riesz kernel

Outside the support of the mollifier, `K_a = K` and its derivative decays like
`|x|⁻³`.  Consequently `DK_a` belongs to `L^q(ℝ³)` for every `q > 1`, with constants
depending on the fixed mollifier and scale `a`.
-/

@[expose] public section

noncomputable section

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology Pointwise

namespace VPFPChaos.Tracking.A2

open VPFPChaos.Tracking.Interface

/-- Cubic decay of the mollified second Riesz kernel away from the mollifier scale. -/
lemma trkA2_DKernel_decay_cubic {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x v : Pos), 2 * a ≤ ‖x‖ →
      ‖trkA2_DKernel φ a x v‖ ≤ C * ‖x‖ ^ (-(3 : ℝ)) * ‖v‖ := by
  refine ⟨4, by norm_num, fun x v hx => ?_⟩
  have hxpos : 0 < ‖x‖ := lt_of_lt_of_le (by positivity) hx
  have hxne : x ≠ 0 := norm_pos_iff.mp hxpos
  have hρ : A1.trkA1_RadialDensity (trkA2_phiA φ a) (a / 2) :=
    trkA2_phiA_radialDensity hφ ha
  have hθ1 : A1.trkA1_theta (trkA2_phiA φ a) ‖x‖ = 1 :=
    A1.trkA1_theta_eq_one hρ (by linarith)
  have hprof0 : A1.trkA1_prof (trkA2_phiA φ a) ‖x‖ = 0 :=
    A1.trkA1_prof_eq_zero_of_lt hρ.support (by linarith)
  rw [trkA2_DKernel_eq_fderiv hφ ha x v]
  rw [trkA2_fderiv_K_apply_of_ne hφ ha hxne v]
  rw [hθ1, hprof0]
  -- Simplify the coefficients and bound the scalar factor.
  set r : ℝ := ‖x‖
  have hr : 0 < r := hxpos
  have hcoef :
      (4 * Real.pi * (r ^ 2 * (0 : ℝ))) * r ^ 3 -
          1 * (3 * r ^ 2) = -(3 * r ^ 2) := by ring
  rw [hcoef]
  have hD : (-(3 * r ^ 2) / (r ^ 3) ^ 2) = -(3 / r ^ 4) := by
    field_simp [hr.ne']
  rw [hD]
  have hinner : |inner ℝ x v| ≤ r * ‖v‖ := by
    simpa [r] using abs_real_inner_le_norm x v
  have hcoef_bound :
      |(-(3 / r ^ 4)) * (r⁻¹ * inner ℝ x v)| ≤ 3 * r ^ (-(4 : ℝ)) * ‖v‖ := by
    have hneg : (-(3 / r ^ 4) : ℝ) = -(3 / r ^ 4) := rfl
    have h1 : |(-(3 / r ^ 4)) * (r⁻¹ * inner ℝ x v)| =
        (3 / r ^ 4) * (r⁻¹ * |inner ℝ x v|) := by
      rw [abs_mul, abs_mul, hneg, abs_neg,
        abs_of_pos (by positivity : 0 < 3 / r ^ 4),
        abs_of_pos (by positivity : 0 < r⁻¹)]
    rw [h1]
    calc (3 / r ^ 4) * (r⁻¹ * |inner ℝ x v|)
        ≤ (3 / r ^ 4) * (r⁻¹ * (r * ‖v‖)) := by gcongr
      _ = 3 * r ^ (-(4 : ℝ)) * ‖v‖ := by
        rw [show r ^ (-(4 : ℝ)) = (r ^ 4)⁻¹ by
          rw [Real.rpow_neg hr.le]; norm_num]
        rw [show r⁻¹ * (r * ‖v‖) = ‖v‖ by
          rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]]
        field_simp [hr.ne']
  have hfirst : ‖(1 / r ^ 3) • v‖ = r ^ (-(3 : ℝ)) * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [show r ^ (-(3 : ℝ)) = (r ^ 3)⁻¹ by
      rw [Real.rpow_neg hr.le]; norm_num]
    field_simp [hr.ne']
  calc ‖(1 / r ^ 3) • v + (-(3 / r ^ 4) * (r⁻¹ * inner ℝ x v)) • x‖
      ≤ ‖(1 / r ^ 3) • v‖ +
          ‖(-(3 / r ^ 4) * (r⁻¹ * inner ℝ x v)) • x‖ :=
        norm_add_le _ _
    _ = r ^ (-(3 : ℝ)) * ‖v‖ +
          |(-(3 / r ^ 4) * (r⁻¹ * inner ℝ x v))| * r := by
        rw [hfirst, norm_smul, Real.norm_eq_abs]
    _ ≤ r ^ (-(3 : ℝ)) * ‖v‖ + (3 * r ^ (-(4 : ℝ)) * ‖v‖) * r := by
        gcongr
    _ = 4 * r ^ (-(3 : ℝ)) * ‖v‖ := by
        rw [show r ^ (-(4 : ℝ)) = (r ^ 4)⁻¹ by
          rw [Real.rpow_neg hr.le]; norm_num]
        rw [show r ^ (-(3 : ℝ)) = (r ^ 3)⁻¹ by
          rw [Real.rpow_neg hr.le]; norm_num]
        field_simp [hr.ne']
        ring

lemma trkA2_DKernelCLM_decay_cubic {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Pos, 2 * a ≤ ‖x‖ →
      ‖trkA2_DKernelCLM φ a x‖ ≤ C * ‖x‖ ^ (-(3 : ℝ)) := by
  obtain ⟨C, hC, hdec⟩ := trkA2_DKernel_decay_cubic hφ ha
  refine ⟨C, hC, fun x hx => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ ?_ fun v => ?_
  · exact mul_nonneg hC (Real.rpow_nonneg (norm_nonneg _) _)
  unfold trkA2_DKernelCLM
  rw [← trkA2_DKernel_eq_fderiv hφ ha x v]
  exact hdec x v hx

/-- Global `(1+|x|)⁻³` bound for the mollified second Riesz kernel. -/
lemma trkA2_DKernelCLM_global_bound {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Pos,
      ‖trkA2_DKernelCLM φ a x‖ ≤ C * (1 + ‖x‖) ^ (-(3 : ℝ)) := by
  obtain ⟨C3, hC3, hdec⟩ := trkA2_DKernelCLM_decay_cubic hφ ha
  have hcont := trkA2_DKernelCLM_continuous hφ ha
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Pos) (2 * a)).exists_bound_of_continuousOn
    hcont.continuousOn
  set M0 : ℝ := max M 0 with hM0def
  have hM0 : 0 ≤ M0 := le_max_right _ _
  set K : ℝ := (2 * a + 1) / (2 * a) with hKdef
  have hKpos : 0 < K := by
    rw [hKdef]
    have : 0 < 2 * a := by positivity
    positivity
  set C1 : ℝ := M0 * (1 + 2 * a) ^ 3 with hC1def
  set C2 : ℝ := C3 * K ^ 3 with hC2def
  have hC1 : 0 ≤ C1 := by rw [hC1def]; positivity
  have hC2 : 0 ≤ C2 := by rw [hC2def]; positivity
  refine ⟨max C1 C2, by positivity, fun x => ?_⟩
  by_cases hxle : ‖x‖ ≤ 2 * a
  · have hmem : x ∈ closedBall (0 : Pos) (2 * a) := by
      simpa [mem_closedBall, dist_zero_right] using hxle
    have hMx : ‖trkA2_DKernelCLM φ a x‖ ≤ M0 :=
      (hM x hmem).trans (le_max_left M 0)
    have hbase : (1 + 2 * a) ^ (-(3 : ℝ)) ≤ (1 + ‖x‖) ^ (-(3 : ℝ)) := by
      refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
      linarith
    have hmul : M0 ≤ C1 * (1 + ‖x‖) ^ (-(3 : ℝ)) := by
      have h1 : (1 + 2 * a) ^ (3 : ℕ) * (1 + 2 * a) ^ (-(3 : ℝ)) = 1 := by
        rw [show (1 + 2 * a) ^ (-(3 : ℝ)) = ((1 + 2 * a) ^ 3)⁻¹ by
          rw [Real.rpow_neg (by positivity)]; norm_num]
        field_simp [show (1 + 2 * a) ≠ 0 by positivity]
      calc M0 = M0 * ((1 + 2 * a) ^ 3 * (1 + 2 * a) ^ (-(3 : ℝ))) := by
            rw [h1, mul_one]
        _ ≤ M0 * ((1 + 2 * a) ^ 3 * (1 + ‖x‖) ^ (-(3 : ℝ))) := by
            gcongr
        _ = C1 * (1 + ‖x‖) ^ (-(3 : ℝ)) := by rw [hC1def]; ring
    exact (hMx.trans hmul).trans (by gcongr; exact le_max_left C1 C2)
  · have hxgt : 2 * a ≤ ‖x‖ := le_of_not_ge hxle
    have hdecx := hdec x hxgt
    have htri : 1 + ‖x‖ ≤ K * ‖x‖ := by
      have h2a : 0 < 2 * a := by positivity
      calc 1 + ‖x‖ ≤ ‖x‖ / (2 * a) + ‖x‖ := by
            gcongr
            exact (le_div_iff₀ h2a).2 (by linarith)
        _ = K * ‖x‖ := by rw [hKdef]; field_simp [h2a.ne']; ring
    have hbase : (1 + ‖x‖) ^ (-(3 : ℝ)) ≥ K ^ (-(3 : ℝ)) * ‖x‖ ^ (-(3 : ℝ)) := by
      have hpow := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + ‖x‖) htri
        (by norm_num : (-(3 : ℝ)) ≤ 0)
      rw [Real.mul_rpow hKpos.le (norm_nonneg x)] at hpow
      exact hpow
    have hKinv : K ^ (-(3 : ℝ)) = (K ^ 3)⁻¹ := by
      rw [Real.rpow_neg hKpos.le]; norm_num
    have hK3 : K ^ 3 * (K ^ 3)⁻¹ = 1 := by
      field_simp [pow_ne_zero 3 hKpos.ne']
    have hK3pos : 0 < K ^ 3 := by positivity
    have hbound : C3 * ‖x‖ ^ (-(3 : ℝ)) ≤
        C2 * (1 + ‖x‖) ^ (-(3 : ℝ)) := by
      have : ‖x‖ ^ (-(3 : ℝ)) ≤ K ^ 3 * (1 + ‖x‖) ^ (-(3 : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_left hbase hK3pos.le
        rw [hKinv] at hmul
        calc ‖x‖ ^ (-(3 : ℝ)) = K ^ 3 * ((K ^ 3)⁻¹ * ‖x‖ ^ (-(3 : ℝ))) := by
              rw [← mul_assoc, hK3, one_mul]
          _ ≤ K ^ 3 * (1 + ‖x‖) ^ (-(3 : ℝ)) := hmul
      calc C3 * ‖x‖ ^ (-(3 : ℝ))
          ≤ C3 * (K ^ 3 * (1 + ‖x‖) ^ (-(3 : ℝ))) := by gcongr
        _ = C2 * (1 + ‖x‖) ^ (-(3 : ℝ)) := by rw [hC2def]; ring
    exact (hdecx.trans hbound).trans (by gcongr; exact le_max_right C1 C2)

/-- The mollified second Riesz kernel belongs to every `L^q`, `q > 1`. -/
lemma trkA2_DKernelCLM_integrable_pow {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) {q : ℝ} (hq : 1 < q) :
    Integrable (fun x : Pos => ‖trkA2_DKernelCLM φ a x‖ ^ q) (volume : Measure Pos) := by
  obtain ⟨C, hC0, hC⟩ := trkA2_DKernelCLM_global_bound hφ ha
  have hqpos : 0 < q := by linarith
  have hdim : (Module.finrank ℝ Pos : ℝ) < 3 * q := by
    rw [finrank_euclideanSpace_fin]
    norm_num
    linarith
  have hdom : Integrable (fun x : Pos => C ^ q * (1 + ‖x‖) ^ (-(3 * q : ℝ)))
      (volume : Measure Pos) := by
    have h1 : Integrable (fun x : Pos => (1 + ‖x‖) ^ (-(3 * q : ℝ)))
        (volume : Measure Pos) := by
      simpa using integrable_one_add_norm (μ := (volume : Measure Pos))
        (E := Pos) hdim
    exact h1.const_mul (C ^ q)
  have hmeas : AEStronglyMeasurable
      (fun x : Pos => ‖trkA2_DKernelCLM φ a x‖ ^ q) (volume : Measure Pos) :=
    ((trkA2_DKernelCLM_continuous hφ ha).measurable.norm.pow_const q).aestronglyMeasurable
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]
  calc ‖trkA2_DKernelCLM φ a x‖ ^ q
      ≤ (C * (1 + ‖x‖) ^ (-(3 : ℝ))) ^ q :=
        Real.rpow_le_rpow (norm_nonneg _) (hC x) hqpos.le
    _ = C ^ q * ((1 + ‖x‖) ^ (-(3 : ℝ))) ^ q :=
        Real.mul_rpow hC0 (Real.rpow_nonneg (by positivity) _)
    _ = C ^ q * (1 + ‖x‖) ^ (-(3 * q : ℝ)) := by
        rw [show -(3 * q : ℝ) = (-(3 : ℝ)) * q by ring,
          Real.rpow_mul (by positivity : 0 ≤ 1 + ‖x‖)]

end VPFPChaos.Tracking.A2
