module

public import RieszChaos.ProofsB.Cut.ChartBall

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set Metric S7
open scoped ENNReal

/-- The weighted prediction estimate uses this mixed ball bound when
the initial position is near the bare-force centre. The inverse
estimate is on the velocity section, with the offset made explicit. -/
theorem cut_swc_mixed_ball {ρ : Phase → ℝ} (hm : Measurable ρ)
    {X : Phase → Pos} (hX : Measurable X) {G : Set Phase} (hG : MeasurableSet G)
    {u : ℝ} (hu : 0 < u)
    (hI : ∀ x v w : Pos, (x,v) ∈ G → (x,w) ∈ G →
      dist v w ≤ (4 / u) * dist (X (x,v)) (X (x,w)))
    {C : ℝ} (hC : 0 ≤ C) (hρ : ∀ z, ρ z ≤ C)
    (p ζ : Pos) {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) :
    oneParticleMeasure ρ ((G ∩ X ⁻¹' closedBall p r) ∩ Prod.fst ⁻¹' closedBall ζ R) ≤
      ENNReal.ofReal (51200 * C * (R * (r / u)) ^ 3) := by
  classical
  let A : Set Phase := (G ∩ X ⁻¹' closedBall p r) ∩ Prod.fst ⁻¹' closedBall ζ R
  have hA : MeasurableSet A := (hG.inter (hX isClosed_closedBall.measurableSet)).inter
    (measurable_fst isClosed_closedBall.measurableSet)
  let S (x : Pos) : Set Pos := {v | (x,v) ∈ G ∧ X (x,v) ∈ closedBall p r}
  have hSm (x : Pos) : MeasurableSet (S x) :=
    (hG.inter (hX isClosed_closedBall.measurableSet)).preimage
      (measurable_const.prodMk measurable_id)
  have hv (x : Pos) : volume (S x) ≤ ENNReal.ofReal (10 * (8 * (r / u)) ^ 3) := by
    rcases (S x).eq_empty_or_nonempty with hz | ⟨w, hw⟩
    · simp [hz]
    · refine (measure_mono (t := closedBall w (8 * (r / u))) ?_).trans
        (volume_closedBall_le_ofReal w (by positivity))
      intro v hv
      change dist v w ≤ _
      have hpv : dist (X (x,v)) p ≤ r := hv.2
      have hpw : dist (X (x,w)) p ≤ r := hw.2
      have hd : dist (X (x,v)) (X (x,w)) ≤ 2*r :=
        (dist_triangle_right _ _ p).trans (by linarith only [hpv, hpw])
      exact (hI x v w hv.1 hw.1).trans
        ((mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq (by ring))
  let K := ENNReal.ofReal C * ENNReal.ofReal (10 * (8 * (r / u)) ^ 3)
  have hL (x : Pos) :
      (∫⁻ v : Pos, A.indicator (fun z => ENNReal.ofReal (ρ z)) (x,v) ∂volume) ≤
        (closedBall ζ R).indicator (fun _ => K) x := by
    by_cases hx : x ∈ closedBall ζ R
    · rw [indicator_of_mem hx]
      have hEq (v : Pos) :
          A.indicator (fun z => ENNReal.ofReal (ρ z)) (x,v) =
            (S x).indicator (fun v => ENNReal.ofReal (ρ (x,v))) v := by
        by_cases hv : v ∈ S x
        · rw [indicator_of_mem (show (x,v) ∈ A from ⟨hv,hx⟩), indicator_of_mem hv]
        · rw [indicator_of_notMem (show (x,v) ∉ A from fun H => hv H.1), indicator_of_notMem hv]
      simp_rw [hEq]
      rw [lintegral_indicator (hSm x)]
      exact (lintegral_mono fun v => ENNReal.ofReal_le_ofReal (hρ (x,v))).trans
        ((setLIntegral_const _ _).trans_le (mul_le_mul' le_rfl (hv x)))
    · rw [indicator_of_notMem hx]
      have hEq (v : Pos) : A.indicator (fun z => ENNReal.ofReal (ρ z)) (x,v) = 0 :=
        indicator_of_notMem (show (x,v) ∉ A from fun H => hx H.2) _
      simp [hEq]
  calc
    _ = ∫⁻ z, A.indicator (fun z => ENNReal.ofReal (ρ z)) z := by
      rw [oneParticleMeasure_apply hA, lintegral_indicator hA]
    _ = ∫⁻ x : Pos, ∫⁻ v : Pos, A.indicator (fun z => ENNReal.ofReal (ρ z)) (x,v) := by
      rw [Measure.volume_eq_prod]
      exact lintegral_prod _ (hm.ennreal_ofReal.indicator hA).aemeasurable
    _ ≤ ∫⁻ x : Pos, (closedBall ζ R).indicator (fun _ => K) x := lintegral_mono hL
    _ = K * volume (closedBall ζ R) := by
      rw [lintegral_indicator isClosed_closedBall.measurableSet, setLIntegral_const]
    _ ≤ K * ENNReal.ofReal (10 * R ^ 3) :=
      mul_le_mul' le_rfl (volume_closedBall_le_ofReal ζ hR)
    _ = _ := by
      dsimp [K]
      rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

end RieszChaos.ProofsB
