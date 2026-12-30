module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section6.Proofs.CoarseMass
public import RepulsiveChaos.Step.Shapes.Moments

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Free transport has the same uniform spatial ball-mass bound at
every affine time, by translating the position fibre at fixed velocity. -/
theorem free_ball_mass {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (x : Pos) (u r : ℝ) (hr : 0 < r) :
    (RepulsiveChaos.markLaw f t) {z | ‖x-(z.1+u•z.2)‖ ≤ r} ≤
      ENNReal.ofReal (coarseMassK C c*r^3) := by
  obtain ⟨hcont,hdec,_,_⟩ := dns_repulsive_density_bounds hf.toDensData ht
  let S : Set Phase := {z | ‖x-(z.1+u•z.2)‖ ≤ r}
  have hS : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  unfold RepulsiveChaos.markLaw CoulombCutoff.initialMeasure
  change (volume.withDensity (fun z : Phase => ENNReal.ofReal (f t z))) S ≤ _
  rw [withDensity_apply _ hS,←lintegral_indicator hS]
  have hm : Measurable (S.indicator (fun z : Phase => ENNReal.ofReal (f t z))) :=
    hcont.continuous.measurable.ennreal_ofReal.indicator hS
  rw [show (volume : Measure Phase) = (volume : Measure Pos).prod volume by rfl,lintegral_prod_symm _ hm.aemeasurable]
  have hfib (v : Pos) : ∫⁻ y : Pos, S.indicator (fun z : Phase => ENNReal.ofReal (f t z)) (y,v) ≤
      ENNReal.ofReal (C*Real.exp (-(c*‖v‖)))*(ENNReal.ofReal (RepulsiveChaos.spatialBallConstant*r^3)) := by
    let B := Metric.closedBall (x-u•v) r
    have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
    calc
      _ ≤ ∫⁻ y : Pos, B.indicator (fun _ => ENNReal.ofReal (C*Real.exp (-(c*‖v‖)))) y := by
        apply lintegral_mono
        intro y
        change S.indicator (fun z : Phase => ENNReal.ofReal (f t z)) (y,v) ≤ B.indicator (fun _ => ENNReal.ofReal (C*Real.exp (-(c*‖v‖)))) y
        have he : (y,v)∈S ↔ y∈B := by
          change ‖x-(y+u•v)‖ ≤ r ↔ dist y (x-u•v) ≤ r
          rw [dist_eq_norm,norm_sub_rev y (x-u•v)]
          congr 1
          abel
        by_cases hy : y∈B
        · rw [indicator_of_mem (he.mpr hy),indicator_of_mem hy]
          exact ENNReal.ofReal_le_ofReal (hdec (y,v)).2
        · rw [indicator_of_notMem (fun h => hy (he.mp h)),indicator_of_notMem hy]
      _ = ENNReal.ofReal (C*Real.exp (-(c*‖v‖)))*volume B := by
        rw [lintegral_indicator hB,lintegral_const,Measure.restrict_apply_univ]
      _ ≤ _ := by gcongr; exact RepulsiveChaos.spatial_ball_bound _ _ hr.le
  refine (lintegral_mono hfib).trans_eq ?_
  have hm' : Measurable (fun v : Pos => ENNReal.ofReal (C*Real.exp (-(c*‖v‖)))) := by fun_prop
  rw [lintegral_mul_const _ hm']
  simp_rw [ENNReal.ofReal_mul hf.C_pos.le]
  rw [lintegral_const_mul _ (by fun_prop)]
  have hI : Integrable (fun v : Pos => Real.exp (-(c*‖v‖))) := by simpa only [neg_mul] using RepulsiveChaos.expNorm_integrable hf.c_pos
  rw [←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun v => (Real.exp_pos _).le),
    ←ENNReal.ofReal_mul hf.C_pos.le,←ENNReal.ofReal_mul (mul_nonneg hf.C_pos.le (integral_nonneg fun v : Pos => (Real.exp_pos (-(c*‖v‖))).le))]
  congr 1
  unfold coarseMassK
  ring
end ChaosF.Proofs
