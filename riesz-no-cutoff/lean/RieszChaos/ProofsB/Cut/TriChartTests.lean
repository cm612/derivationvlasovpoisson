module

public import RieszChaos.ProofsB.Cut.TriVelocityIntegrate
public import RieszChaos.ProofsB.Cut.TriMixedBudget

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped ENNReal

/-- Tube test in the retained velocity coordinates of the actual chart. -/
noncomputable def cut_tri_root_test (R : Phase → Pos → Pos → ℝ) (V : ℝ)
    (p : Phase × Pos × Pos) : ℝ≥0∞ :=
  if ‖p.2.1 - p.2.2‖ ≤ V then
    cut_tri_velocity_test id (fun _ => p.2.2 - velocity p.1) (R p.1 p.2.2) (p.2.1 - p.2.2)
  else 0

theorem cut_tri_root_test_measurable {R : Phase → Pos → Pos → ℝ} {V : ℝ}
    (hR : Measurable (fun p : Phase × Pos × Pos => R p.1 p.2.2 (p.2.1 - p.2.2))) :
    Measurable (cut_tri_root_test R V) := by
  let X := fun p : Phase × Pos × Pos => p.2.1 - p.2.2
  let D := fun p : Phase × Pos × Pos => p.2.2 - velocity p.1
  have hX : Measurable X := (measurable_fst.comp measurable_snd).sub
    (measurable_snd.comp measurable_snd)
  have hD : Measurable D := (measurable_snd.comp measurable_snd).sub
    (measurable_snd.comp measurable_fst)
  have ht := cut_tri_velocity_test_measurable hX hD hR
  exact Measurable.ite (measurableSet_le hX.norm measurable_const) ht measurable_const

/-- A strict deterministic tube relation triggers the retained velocity test. -/
theorem cut_tri_root_test_one (R : Phase → Pos → Pos → ℝ) (V : ℝ) (z : Phase) (x y : Pos)
    (hV : ‖x - y‖ ≤ V)
    (h : ∃ t : ℝ, ‖x - y + t • (y - velocity z)‖ < R z y (x - y)) :
    cut_tri_root_test R V (z,x,y) = 1 := by
  rw [cut_tri_root_test, if_pos hV]
  exact cut_tri_velocity_test_one id (fun _ => y - velocity z) (R z y) (x-y) h

/-- Lift section bounds for the measurable tube test to the retained law
of either triangle chart. -/
theorem cut_tri_root_test_integral (μroot : Measure Phase) (ν : Measure Pos) [SFinite ν]
    {κ : ℝ≥0∞} (hν : ν ≤ κ • (volume : Measure Pos))
    (R : Phase → Pos → Pos → ℝ) (V : ℝ)
    (hR : Measurable (fun p : Phase × Pos × Pos => R p.1 p.2.2 (p.2.1 - p.2.2)))
    (K : Phase → Pos → ℝ≥0∞) (hK : Measurable (fun p : Phase × Pos => K p.1 p.2))
    (B : Phase → Pos → ℝ≥0∞)
    (hB : ∀ z v, (∫⁻ W : Pos in Metric.closedBall (0 : Pos) V,
      cut_tri_velocity_test id (fun _ => v - velocity z) (R z v) W ∂volume) ≤ B z v) :
    (∫⁻ p, cut_tri_root_test R V p * K p.1 p.2.2 ∂μroot.prod (ν.prod ν)) ≤
      ∫⁻ z, ∫⁻ v, κ * B z v * K z v ∂ν ∂μroot := by
  refine cut_tri_integrate_velocity μroot ν hν _ (cut_tri_root_test_measurable hR)
    K hK (fun _ v => v) B ?_
  intro z v
  let S := Metric.closedBall (0 : Pos) V
  let J := cut_tri_velocity_test id (fun _ => v - velocity z) (R z v)
  have he : (fun W : Pos => cut_tri_root_test R V (z,v+W,v)) = S.indicator J := by
    funext W
    have hx : v + W - v = W := by abel
    change (if ‖v + W - v‖ ≤ V then J (v + W - v) else 0) = _
    rw [hx]
    by_cases h : W ∈ S
    · rw [indicator_of_mem h, if_pos (by simpa [S, Metric.mem_closedBall] using h)]
    · rw [indicator_of_notMem h, if_neg (by simpa [S, Metric.mem_closedBall] using h)]
  rw [he, lintegral_indicator Metric.isClosed_closedBall.measurableSet]
  exact hB z v

end RieszChaos.ProofsB
