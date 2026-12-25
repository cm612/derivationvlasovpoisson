module

public import RieszChaos.ProofsB.InfoGram.EncounterVolume
public import RieszChaos.Proofs.TbEncFlow

/-! # Volume of encounters in two independent small velocity balls -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Metric
open scoped ENNReal

/-- The position ball and relative-position aperture are fixed while both
velocity balls shrink. The crossing box therefore has exactly the sixth
power of the velocity radius, rather than a shrinking position factor. -/
theorem dense_two_ball_crossing_volume (x v w e : Pos) (δ ξ r : ℝ)
    (hδ : 0≤δ) (hξ : 0≤ξ) (hξδ : ξ≤δ) (hr : 0≤r) :
    let U := infoGram_encounterBox (closedBall x δ) (closedBall v ξ) (closedBall w ξ)
      (fun _ => e) r δ
    MeasurableSet U ∧ U ⊆ tbStates x v w e δ r ∧
      volume U = ENNReal.ofReal (tbW^4*δ^6*ξ^6*r^3) := by
  dsimp only
  obtain ⟨hm,hvol⟩ := infoGram_encounter_box_volume (closedBall x δ) (closedBall v ξ)
    (closedBall w ξ) (fun _=>e) r δ hr hδ
    measurableSet_closedBall measurableSet_closedBall measurableSet_closedBall measurable_const
  refine ⟨hm,?_ ,?_⟩
  · rintro p ⟨hp₁,hv,hw,hy⟩
    have hpx := mem_closedBall_iff_norm.mp hp₁
    have hpv := mem_closedBall_iff_norm.mp hv
    have hpw := mem_closedBall_iff_norm.mp hw
    have hpy := mem_closedBall_iff_norm.mp hy
    refine ⟨?_,hpw.trans hξδ,?_⟩
    · rw [Prod.norm_def]
      exact max_le hpx (hpv.trans hξδ)
    · have he : p.1.1-p.2.1-r • e = -(p.2.1-(p.1.1-r • e)) := by abel
      rw [he,norm_neg]
      exact hpy
  · rw [hvol,tb_volume_closedBall x hδ,tb_volume_closedBall v hξ,tb_volume_closedBall w hξ]
    have hw : 0≤tbW := ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring

end RieszChaos.ProofsB
