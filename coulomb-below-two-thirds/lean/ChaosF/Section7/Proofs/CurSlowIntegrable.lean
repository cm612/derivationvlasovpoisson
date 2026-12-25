module
public import ChaosF.Section7.Proofs.CurSlowMass

@[expose] public section
namespace ChaosF.Proofs
open Set Metric MeasureTheory
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false in
/-- The instantaneous slow envelope along two continuous paths is
integrable on a compact interval, including the velocity-ball
indicator. -/
theorem cur_slow_instant_on (x y : ℝ→Phase) (K : Pos→Pos) (hK : Continuous K)
    (b a d M : ℝ) (hM : 0≤M) (hcap : ∀ w,‖K w‖≤M)
    (hx : ContinuousOn x (Icc a d)) (hy : ContinuousOn y (Icc a d)) :
    IntegrableOn (fun t=>curSlowInstant K b (x t) (y t)) (Icc a d) := by
  classical
  let ν := volume.restrict (Icc a d)
  change Integrable (fun t=>curSlowInstant K b (x t) (y t)) ν
  haveI : IsFiniteMeasure ν := ⟨by
    unfold ν
    rw [Measure.restrict_apply_univ]
    exact measure_Icc_lt_top⟩
  have hc : ContinuousOn (fun t=>(x t,y t)) (Icc a d) := hx.prodMk hy
  have hpair : AEMeasurable (fun t=>(x t,y t)) ν := hc.aemeasurable measurableSet_Icc
  have hm : Measurable (fun p : Phase×Phase=>curSlowInstant K b p.1 p.2) := cur_slow_instant_meas K hK b
  have hmeas := hm.comp_aemeasurable hpair
  change AEMeasurable (fun t=>curSlowInstant K b (x t) (y t)) ν at hmeas
  refine Integrable.of_bound hmeas.aestronglyMeasurable M (ae_of_all _ fun t=>?_ )
  unfold curSlowInstant
  rw [Set.indicator_apply]
  split
  · rw [mul_one,norm_norm]
    exact hcap _
  · rw [mul_zero,norm_zero]
    exact hM

end ChaosF.Proofs
