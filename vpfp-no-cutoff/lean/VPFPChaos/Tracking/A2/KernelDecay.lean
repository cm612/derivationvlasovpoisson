module

public import VPFPChaos.Tracking.A2.PotentialCalculus

/-!
# A2: decay of the mollified second Riesz kernel

We prove that the smoothed kernel derivative `DK_a` decays like `|x|⁻²` at infinity,
with a constant depending on the mollifier and `a`.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A2

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology Pointwise
open VPFPChaos.Tracking.Interface

/-- Decay of `DK_a` at infinity. -/
lemma trkA2_DKernel_decay {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x v : Pos), 2 * a ≤ ‖x‖ →
      ‖trkA2_DKernel φ a x v‖ ≤ C * ‖x‖ ^ (-(2 : ℝ)) * ‖v‖ := by
  obtain ⟨R₁, hR₁⟩ := trkA2_phiA_fderiv_bound hφ ha
  set R : ℝ := max R₁ 0 with hRdef
  have hR0 : 0 ≤ R := le_max_right _ _
  have hR : ∀ y : Pos, ‖fderiv ℝ (trkA2_phiA φ a) y‖ ≤ R :=
    fun y => (hR₁ y).trans (le_max_left _ _)
  set V : ℝ := (volume : Measure Pos).real (ball (0 : Pos) a) with hVdef
  have hV0 : 0 ≤ V := MeasureTheory.measureReal_nonneg
  refine ⟨4 * R * V, by positivity, fun x v hx => ?_⟩
  have hxpos : 0 < ‖x‖ := lt_of_lt_of_le (by positivity) hx
  have hts : tsupport (trkA2_phiA φ a) ⊆ closedBall (0 : Pos) (a / 2) :=
    closure_minimal (trkA2_phiA_support_subset hφ ha) isClosed_closedBall
  have hclosed_sub : closedBall (0 : Pos) (a / 2) ⊆ ball (0 : Pos) a := by
    intro y hy
    rw [mem_closedBall, dist_eq_norm] at hy
    rw [mem_ball, dist_eq_norm]
    have hy' : ‖y - 0‖ ≤ a / 2 := hy
    simpa using lt_of_le_of_lt hy' (by linarith : a / 2 < a)
  have hzero : ∀ y : Pos, y ∉ ball (0 : Pos) a →
      fderiv ℝ (trkA2_phiA φ a) y = 0 := by
    intro y hy
    by_contra hne
    have hmem : y ∈ tsupport (trkA2_phiA φ a) := support_fderiv_subset ℝ hne
    exact hy (hclosed_sub (hts hmem))
  let G : Pos → ℝ := fun y => ‖fderiv ℝ (trkA2_phiA φ a) y v‖ * ‖kC (x - y)‖
  have hG_eq : ∀ y : Pos,
      ‖(fderiv ℝ (trkA2_phiA φ a) y v) • kC (x - y)‖ = G y := by
    intro y
    rw [norm_smul]
  have hnorm : ‖trkA2_DKernel φ a x v‖ ≤ ∫ y : Pos, G y := by
    have h := norm_integral_le_integral_norm (μ := (volume : Measure Pos))
      (fun y : Pos => (fderiv ℝ (trkA2_phiA φ a) y v) • kC (x - y))
    simpa [trkA2_DKernel, hG_eq] using h
  have hGzero : ∀ y : Pos, y ∉ ball (0 : Pos) a → G y = 0 := by
    intro y hy
    simp [G, hzero y hy]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball (0 : Pos) a) hGzero] at hnorm
  have hpoint : ∀ y : Pos, y ∈ ball (0 : Pos) a →
      G y ≤ (4 * R) * ‖x‖ ^ (-(2 : ℝ)) * ‖v‖ := by
    intro y hy
    have hy' : ‖y‖ < a := by simpa [mem_ball, dist_eq_norm] using hy
    have hdist : ‖x‖ / 2 ≤ ‖x - y‖ := by
      have h1 : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
        calc ‖x‖ = ‖(x - y) + y‖ := by rw [sub_add_cancel]
          _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
      linarith
    have hpos : 0 < ‖x - y‖ := lt_of_lt_of_le (by positivity) hdist
    have h1 : ‖fderiv ℝ (trkA2_phiA φ a) y v‖ ≤ R * ‖v‖ := by
      calc ‖fderiv ℝ (trkA2_phiA φ a) y v‖
          ≤ ‖fderiv ℝ (trkA2_phiA φ a) y‖ * ‖v‖ :=
            (fderiv ℝ (trkA2_phiA φ a) y).le_opNorm v
        _ ≤ R * ‖v‖ := mul_le_mul_of_nonneg_right (hR y) (norm_nonneg _)
    have h2 : ‖kC (x - y)‖ ≤ 4 * ‖x‖ ^ (-(2 : ℝ)) := by
      rw [trkA2_kC_norm]
      have hpow : ‖x - y‖ ^ (-(2 : ℝ)) ≤ (‖x‖ / 2) ^ (-(2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hdist (by norm_num)
      have hhalf : (‖x‖ / 2) ^ (-(2 : ℝ)) = 4 * ‖x‖ ^ (-(2 : ℝ)) := by
        rw [Real.div_rpow hxpos.le (by norm_num)]
        have h2' : (2 : ℝ) ^ (-(2 : ℝ)) = (4 : ℝ)⁻¹ := by
          rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        rw [h2']
        field_simp
      rwa [hhalf] at hpow
    calc G y = ‖fderiv ℝ (trkA2_phiA φ a) y v‖ * ‖kC (x - y)‖ := rfl
      _ ≤ (R * ‖v‖) * (4 * ‖x‖ ^ (-(2 : ℝ))) := by
          exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = (4 * R) * ‖x‖ ^ (-(2 : ℝ)) * ‖v‖ := by ring
  have hvol_lt : (volume : Measure Pos) (ball (0 : Pos) a) ≠ ⊤ := by finiteness
  have hGint : IntegrableOn G (ball (0 : Pos) a) := by
    have hfd : Continuous (fun y : Pos => fderiv ℝ (trkA2_phiA φ a) y v) :=
      ((trkA2_phiA_contDiff hφ a).continuous_fderiv (by simp)).clm_apply continuous_const
    have hk_meas : Measurable kC := by
      have h := measurable_coulombKernel 1
      convert h using 1
      funext z
      exact (trkA2_coulombKernel_one z).symm
    have hmeas_kC : Measurable (fun y : Pos => kC (x - y)) :=
      hk_meas.comp (measurable_const.sub measurable_id)
    have hmeas : AEStronglyMeasurable G (volume.restrict (ball (0 : Pos) a)) :=
      ((hfd.norm.measurable).mul hmeas_kC.norm).aestronglyMeasurable
    have hbound_ae : ∀ᵐ y ∂(volume.restrict (ball (0 : Pos) a)),
        ‖G y‖ ≤ (4 * R) * ‖x‖ ^ (-(2 : ℝ)) * ‖v‖ := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact hpoint y hy
    have hconst_int : IntegrableOn
        (fun _ : Pos => (4 * R) * ‖x‖ ^ (-(2 : ℝ)) * ‖v‖) (ball (0 : Pos) a) :=
      integrableOn_const hvol_lt (by finiteness)
    exact hconst_int.mono' hmeas hbound_ae
  have hstep : ∫ y in ball (0 : Pos) a, G y ≤
      ∫ y in ball (0 : Pos) a, (4 * R) * ‖x‖ ^ (-(2 : ℝ)) * ‖v‖ := by
    refine setIntegral_mono_on hGint ?_ measurableSet_ball ?_
    · exact integrableOn_const hvol_lt (by finiteness)
    · intro y hy
      exact hpoint y hy
  have hconst : ∫ y in ball (0 : Pos) a, (4 * R) * ‖x‖ ^ (-(2 : ℝ)) * ‖v‖ =
      (4 * R * V) * ‖x‖ ^ (-(2 : ℝ)) * ‖v‖ := by
    rw [setIntegral_const]
    simp only [smul_eq_mul, hVdef]
    ring
  calc ‖trkA2_DKernel φ a x v‖
      ≤ ∫ y in ball (0 : Pos) a, G y := by simpa using hnorm
    _ ≤ ∫ y in ball (0 : Pos) a, (4 * R) * ‖x‖ ^ (-(2 : ℝ)) * ‖v‖ := hstep
    _ = (4 * R * V) * ‖x‖ ^ (-(2 : ℝ)) * ‖v‖ := hconst

end VPFPChaos.Tracking.A2
