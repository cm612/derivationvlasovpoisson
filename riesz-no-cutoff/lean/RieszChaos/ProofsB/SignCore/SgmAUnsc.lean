module

public import RieszChaos.ProofsB.SignCore.SgmAVol

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory
open scoped ENNReal

/-- The unscaling of a phase point has Jacobian `(b ^ 2 / h) ^ 3`. -/
theorem sgma_map_unscale_phase (b h : ℝ) (hb : 0 < b) (hh : 0 < h) :
    Measure.map (unscalePhase b h) (volume : Measure Phase) =
      ENNReal.ofReal (((b ^ 2 / h) ^ 3)⁻¹) • (volume : Measure Phase) := by
  have hU : unscalePhase b h = Prod.map (fun x : Pos => b • x) (fun v : Pos => (b / h) • v) := rfl
  have hc1 : Continuous (fun x : Pos => b • x) := continuous_const_smul b
  have hc2 : Continuous (fun v : Pos => (b / h) • v) := continuous_const_smul (b / h)
  rw [hU, Measure.volume_eq_prod, ← Measure.map_prod_map _ _ hc1.measurable hc2.measurable,
    Measure.map_addHaar_smul (volume : Measure Pos) hb.ne',
    Measure.map_addHaar_smul (volume : Measure Pos) (div_pos hb hh).ne',
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, finrank_euclideanSpace_fin]
  congr 1
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
  field_simp


theorem sgma_unscale_meas (b h : ℝ) : Measurable (unscalePhase b h) :=
  (measurable_const_smul b).prodMap (measurable_const_smul (b / h))

/-- The product of the unscalings on `Fin r → Phase` multiplies the volume by `c ^ r`. -/
theorem sgma_map_unscale_pi (r : ℕ) (b h : ℝ) (hb : 0 < b) (hh : 0 < h) :
    Measure.map (fun w : Fin r → Phase => fun e => unscalePhase b h (w e))
      (volume : Measure (Fin r → Phase)) =
      (ENNReal.ofReal (((b ^ 2 / h) ^ 3)⁻¹)) ^ r • (volume : Measure (Fin r → Phase)) := by
  set c := ENNReal.ofReal (((b ^ 2 / h) ^ 3)⁻¹) with hc
  have hSFc0 : SigmaFinite (c • (volume : Measure Phase)) := by
    have hcc : c = ((((b ^ 2 / h) ^ 3)⁻¹).toNNReal : ℝ≥0∞) := rfl
    rw [hcc, Measure.coe_nnreal_smul]
    infer_instance
  haveI hSFc : ∀ _ : Fin r, SigmaFinite (c • (volume : Measure Phase)) := fun _ => hSFc0
  have hPi : Measurable (fun w : Fin r → Phase => fun e => unscalePhase b h (w e)) :=
    measurable_pi_iff.mpr fun e => (sgma_unscale_meas b h).comp (measurable_pi_apply e)
  have h1 : Measure.pi (fun _ : Fin r => c • (volume : Measure Phase)) =
      Measure.map (fun w : Fin r → Phase => fun e => unscalePhase b h (w e))
        (volume : Measure (Fin r → Phase)) := by
    refine Measure.pi_eq (μ := fun _ : Fin r => c • (volume : Measure Phase)) (fun s hs => ?_)
    rw [Measure.map_apply hPi (MeasurableSet.univ_pi hs)]
    have hpre : (fun w : Fin r → Phase => fun e => unscalePhase b h (w e)) ⁻¹'
        (Set.univ.pi s) = Set.univ.pi (fun e => unscalePhase b h ⁻¹' s e) := by
      ext w
      simp [Set.mem_univ_pi]
    rw [hpre]
    show Measure.pi (fun _ : Fin r => (volume : Measure Phase))
      (Set.univ.pi (fun e => unscalePhase b h ⁻¹' s e)) = _
    rw [Measure.pi_pi]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [← Measure.map_apply (sgma_unscale_meas b h) (hs e), sgma_map_unscale_phase b h hb hh]
  have h2 : Measure.pi (fun _ : Fin r => c • (volume : Measure Phase)) =
      c ^ r • Measure.pi (fun _ : Fin r => (volume : Measure Phase)) := by
    refine Measure.pi_eq (μ := fun _ : Fin r => c • (volume : Measure Phase)) (fun s hs => ?_)
    simp [Measure.smul_apply, Measure.pi_pi, Finset.prod_mul_distrib, Finset.prod_const]
  rw [← h1, h2]
  rfl

end RieszChaos.ProofsB
