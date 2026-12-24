module
public import ChaosF.Section6.Proofs.CoarseMass
public import ChaosF.Section6.Proofs.CoarseVisit

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

theorem coarse_phase_box_mass {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (x v : Pos) (r u : ℝ) (hr : 0 ≤ r) (hu : 0 ≤ u) :
    RepulsiveChaos.markLaw f t {z | ‖x-z.1‖ ≤ r ∧ ‖v-z.2‖ ≤ u} ≤
      ENNReal.ofReal (C*RepulsiveChaos.spatialBallConstant^2*r^3*u^3) := by
  let S := Metric.closedBall x r ×ˢ Metric.closedBall v u
  have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet.prod Metric.isClosed_closedBall.measurableSet
  have he : {z : Phase | ‖x-z.1‖ ≤ r ∧ ‖v-z.2‖ ≤ u} = S := by
    ext z; simp [S,Metric.mem_closedBall,dist_eq_norm,norm_sub_rev]
  rw [he,RepulsiveChaos.markLaw,CoulombCutoff.initialMeasure,withDensity_apply _ hS]
  have hfC (z : Phase) : f t z ≤ C := by
    have hh := hf.density_derivatives t ht z 0 (by omega)
    rw [norm_iteratedFDeriv_zero,Real.norm_of_nonneg (hf.positive t ht z).le] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hf.c_pos.le (add_nonneg (norm_nonneg z.1) (norm_nonneg z.2))])) hf.C_pos.le).trans_eq (mul_one _))
  calc
    _ ≤ ∫⁻ _z in S, ENNReal.ofReal C := lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hfC z)
    _ = ENNReal.ofReal C * volume S := by rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    _ ≤ ENNReal.ofReal C * (ENNReal.ofReal (RepulsiveChaos.spatialBallConstant*r^3) *
        ENNReal.ofReal (RepulsiveChaos.spatialBallConstant*u^3)) := by
      unfold S
      rw [show (volume : Measure Phase) = (volume : Measure Pos).prod volume by rfl,Measure.prod_prod]
      gcongr <;> apply RepulsiveChaos.spatial_ball_bound <;> assumption
    _ = _ := by
      rw [←ENNReal.ofReal_mul (mul_nonneg RepulsiveChaos.spatialBallConstant_pos.le (pow_nonneg hr _)),
        ←ENNReal.ofReal_mul hf.C_pos.le]
      congr 1
      ring

theorem coarse_transported_box_mass {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C c f) {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {s t : ℝ} (hs : s ∈ paddedWindow T pad) (ht : t ∈ paddedWindow T pad)
    (μ : Measure Phase) (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw f s)
    (x v : Pos) (r u : ℝ) (hr : 0 ≤ r) (hu : 0 ≤ u) :
    μ {z | ‖x-(φ t s z).1‖ ≤ r ∧ ‖v-(φ t s z).2‖ ≤ u} ≤
      ENNReal.ofReal (K*C*RepulsiveChaos.spatialBallConstant^2*r^3*u^3) := by
  obtain ⟨hc,hmap⟩ := coarse_reference_transport hf hφ hs ht
  have hμ' := Measure.map_mono hμ hc.measurable
  rw [Measure.map_smul _ hc.measurable.aemeasurable,hmap] at hμ'
  let S := {z : Phase | ‖x-z.1‖ ≤ r ∧ ‖v-z.2‖ ≤ u}
  have hS : MeasurableSet S := (measurableSet_le (measurable_const.sub measurable_fst).norm measurable_const).inter
    (measurableSet_le (measurable_const.sub measurable_snd).norm measurable_const)
  change μ ((φ t s) ⁻¹' S) ≤ _
  rw [←Measure.map_apply hc.measurable hS]
  calc
    _ ≤ (ENNReal.ofReal K • RepulsiveChaos.markLaw f t) S := hμ' S
    _ = ENNReal.ofReal K * (RepulsiveChaos.markLaw f t) S := by rw [Measure.smul_apply]; rfl
    _ ≤ ENNReal.ofReal K * ENNReal.ofReal (C*RepulsiveChaos.spatialBallConstant^2*r^3*u^3) := by
      gcongr
      exact coarse_phase_box_mass hf ht x v r u hr hu
    _ = _ := by rw [←ENNReal.ofReal_mul hK]; congr 1; ring

end ChaosF.Proofs
