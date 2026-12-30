module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section2.Proofs.ExtNorms
public import ChaosF.Section9.Proofs.OmiProjection

/-! # Part F, Section 9: the annular absolute-row mean (L11196–11208) -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory
open RepulsiveChaos (rhoBound markLaw spatial_nonneg spatial_le)

private lemma omi_abs_diff {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) {ε d D : ℝ}
    (hd : 0 < d) (hdD : 2 * d ≤ D) (x : Pos) :
    0 ≤ ‖outForce χ ζ ε d x‖ - ‖outForce χ ζ ε D x‖ ∧
      ‖outForce χ ζ ε d x‖ - ‖outForce χ ζ ε D x‖ ≤
        ‖radialForce χ (coreForce ζ ε) (D / 4) x‖ := by
  have hD : 0 < D := by linarith
  have hd4 : 0 < d / 4 := by positivity
  have hD4 : 0 < D / 4 := by positivity
  by_cases hx : ‖x‖ ≤ D / 4
  · rw [xt_out_zero hχ hD hx, norm_zero, sub_zero]
    have hχD : χ (‖x‖ / (D / 4)) = 1 :=
      hχ.inner _ ((div_le_one hD4).2 hx)
    unfold radialForce
    rw [hχD, one_smul]
    refine ⟨norm_nonneg _, ?_⟩
    rw [xt_out_factor, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (hχ.range _).2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hχ.range (‖x‖ / (d / 4))).1])
  · have hχd : χ (‖x‖ / (d / 4)) = 0 :=
      hχ.outer _ ((le_div_iff₀ hd4).2 (by linarith [lt_of_not_ge hx]))
    rw [xt_out_factor χ ζ ε d, hχd, sub_zero, one_smul, xt_out_factor χ ζ ε D]
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (hχ.range _).2)]
    unfold radialForce
    rw [norm_smul, Real.norm_of_nonneg (hχ.range _).1]
    have he : ‖coreForce ζ ε x‖ - (1 - χ (‖x‖ / (D / 4))) * ‖coreForce ζ ε x‖ =
        χ (‖x‖ / (D / 4)) * ‖coreForce ζ ε x‖ := by ring
    rw [he]
    exact ⟨mul_nonneg (hχ.range _).1 (norm_nonneg _), le_rfl⟩

lemma omi_abs_diff_nonneg {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) {ε d D : ℝ}
    (hd : 0 < d) (hdD : 2 * d ≤ D) (x : Pos) :
    0 ≤ ‖outForce χ ζ ε d x‖ - ‖outForce χ ζ ε D x‖ :=
  (omi_abs_diff (ζ := ζ) (ε := ε) hχ hd hdD x).1

/-- Subtracting two absolute-row means leaves at most the mass of the larger near field. -/
theorem omi_abs_mean_diff {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ)
    {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad Cf cf f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {ε d D q : ℝ} (hε : 0 < ε) (hd : 0 < d)
    (hdD : 2 * d ≤ D) (hq : 0 ≤ q) (x : Pos) :
    (∫ w : Phase, q * ‖outForce χ ζ ε d (x - w.1)‖ ∂markLaw f t) -
      (∫ w : Phase, q * ‖outForce χ ζ ε D (x - w.1)‖ ∂markLaw f t) ≤
      q * (rhoBound Cf cf * (12 * Real.pi * (D / 4))) := by
  let μ := markLaw f t
  let K := radialForce χ (coreForce ζ ε) (D / 4)
  have : IsProbabilityMeasure μ := (dns_markLaw_facts hf.toDensData t ht).1
  have hD : 0 < D := by linarith
  have hKm : Measurable K :=
    (hχ.smooth.continuous.measurable.comp (measurable_norm.div_const (D / 4))).smul
      (xt_coreForce_meas hζ hε)
  have hKb (v : Pos) : ‖K v‖ ≤ 4 / ε ^ 2 :=
    (omi_radial_norm hχ (coreForce ζ ε) (D / 4) v).trans (omi_core_bound hζ hε v)
  have hKL : Integrable K ∧ (∫ v, ‖K v‖) ≤ 12 * Real.pi * (D / 4) :=
    omi_near_l1 hχ hζ hε (by positivity) hKm
  have hKi : Integrable (fun w : Phase => ‖K (x - w.1)‖) μ := by
    refine (integrable_const (4 / ε ^ 2)).mono'
      ((hKm.comp (measurable_const.sub measurable_fst)).norm.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hKb _
  have hnear : (∫ w : Phase, ‖K (x - w.1)‖ ∂μ) ≤
      rhoBound Cf cf * (12 * Real.pi * (D / 4)) := by
    rw [xt_marg hf ht x hKm.norm (fun v => by simpa only [Real.norm_of_nonneg (norm_nonneg (K v))] using hKb v)]
    have he := integral_sub_left_eq_self (μ := volume)
      (fun y : Pos => CoulombCutoff.spatialDensity f t (x - y) * ‖K y‖) x
    rw [show (∫ y : Pos, CoulombCutoff.spatialDensity f t y * ‖K (x - y)‖) =
        ∫ y : Pos, CoulombCutoff.spatialDensity f t (x - y) * ‖K y‖ by
      simpa only [sub_sub_cancel] using he]
    have hrho : 0 ≤ rhoBound Cf cf := RepulsiveChaos.rhoBound_nonneg hf.C_pos.le
    calc
      _ ≤ ∫ y : Pos, rhoBound Cf cf * ‖K y‖ := by
        apply MeasureTheory.integral_mono_of_nonneg
        · exact Filter.Eventually.of_forall fun y =>
            mul_nonneg (dns_spatial_nonneg hf.toDensData ht (x - y)) (norm_nonneg _)
        · exact hKL.1.norm.const_mul _
        · exact Filter.Eventually.of_forall fun y =>
            mul_le_mul_of_nonneg_right (dns_spatial_le hf.toDensData ht (x - y)) (norm_nonneg _)
      _ = rhoBound Cf cf * ∫ y : Pos, ‖K y‖ := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hKL.2 hrho
  rw [← integral_sub ((xt_int_out_norm hχ hζ hε hd μ x).const_mul q)
    ((xt_int_out_norm hχ hζ hε hD μ x).const_mul q)]
  calc
    _ ≤ ∫ w : Phase, q * ‖K (x - w.1)‖ ∂μ := by
      refine integral_mono (((xt_int_out_norm hχ hζ hε hd μ x).const_mul q).sub
        ((xt_int_out_norm hχ hζ hε hD μ x).const_mul q)) (hKi.const_mul q) (fun w => ?_)
      simp only [← mul_sub]
      exact mul_le_mul_of_nonneg_left (omi_abs_diff hχ hd hdD (x - w.1)).2 hq
    _ = q * ∫ w : Phase, ‖K (x - w.1)‖ ∂μ := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hnear hq

#print axioms omi_abs_diff_nonneg
#print axioms omi_abs_mean_diff

end ChaosF.Proofs
