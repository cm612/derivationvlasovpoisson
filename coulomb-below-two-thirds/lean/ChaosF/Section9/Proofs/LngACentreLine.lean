module

public import ChaosF.Section9.Proofs.LngCLaunchFibre
public import ChaosF.Section9.Proofs.LngAChain
public import ChaosF.Section9.Proofs.LngAVelBox

/-! # A visit near a phase centre restricted to a segment of a line -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 MeasureTheory Set
open scoped ENNReal

def lngA_line (z c : Phase) (H r V : ℝ) : Set Phase :=
  {y | ‖y.2 - c.2‖ ≤ V ∧ ‖y.1 - c.1‖ ≤ H*V ∧
    ∃ u ∈ Icc 0 (2*H), ‖y.1 - (z.1 + u • (z.2 - y.2))‖ ≤ r}

lemma lngA_line_meas (z c : Phase) (H r V : ℝ) : MeasurableSet (lngA_line z c H r V) := by
  have hm : IsClosed {y : Phase | ∃ u ∈ Icc 0 (2*H), ‖y.1 - (z.1 + u • (z.2 - y.2))‖ ≤ r} := by
    let I := Icc 0 (2*H)
    have hf : ContinuousOn (fun q : ℝ × Phase =>
        ‖q.2.1 - (z.1 + q.1 • (z.2 - q.2.2))‖) (I ×ˢ univ) := by fun_prop
    have hcl := gz_cont_closed I isClosed_Icc _ hf r
    have h := gz_image_snd_closed I isCompact_Icc _ hcl (fun q hq => hq.1)
    convert h using 1
    ext y
    constructor
    · rintro ⟨u, hu, he⟩
      exact ⟨(u,y),⟨hu,he⟩,rfl⟩
    · rintro ⟨⟨u,y'⟩,⟨hu,he⟩,rfl⟩
      exact ⟨u,hu,he⟩
  exact (measurableSet_le (measurable_snd.sub_const c.2).norm measurable_const).inter
    ((measurableSet_le (measurable_fst.sub_const c.1).norm measurable_const).inter hm.measurableSet)

lemma lngA_line_vol (z c : Phase) (H r V : ℝ) (hH : 0 ≤ H) (hr : 0 < r)
    (hV : 0 ≤ V) (hR : r ≤ H*V) :
    volume (lngA_line z c H r V) ≤
      ENNReal.ofReal (sp_C0 * V^3) * ENNReal.ofReal (1000 * sp_C0 * (H*V) * r^2) := by
  let A := lngA_line z c H r V
  let B := Metric.closedBall c.2 V
  let b := ENNReal.ofReal (1000 * sp_C0 * (H*V) * r^2)
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm (lngA_line_meas z c H r V)]
  calc
    (∫⁻ v, volume ((fun x : Pos => (x,v)) ⁻¹' A)) ≤ ∫⁻ v, B.indicator (fun _ => b) v := by
      apply lintegral_mono
      intro v
      dsimp only
      by_cases hv : v ∈ B
      · rw [Set.indicator_of_mem hv]
        refine (measure_mono ?_).trans
            (lngC_launch_fibre z.1 (z.2-v) c.1 H r (H*V) hH hr hR)
        exact fun x hx => hx.2
      · have he : (fun x : Pos => (x,v)) ⁻¹' A = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          exact fun x hx => hv (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hx.1))
        rw [he,measure_empty]
        exact zero_le
    _ = b * volume B := lintegral_indicator_const measurableSet_closedBall _
    _ = _ := by unfold B; rw [vp_vol_ball _ _ hV, mul_comm]

end ChaosF.Proofs
