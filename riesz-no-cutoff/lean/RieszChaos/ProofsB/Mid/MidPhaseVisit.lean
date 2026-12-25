module

public import RieszChaos.ProofsB.N2.N2VisitCore

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set Metric
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

/-- Actual phase-ball probability, preserving both radii under the
shifted characteristic. The factor b³ is essential for the velocity
cutoff derivative rather than just bounding it by ν⁻¹ globally. -/
theorem mid_phase_visit {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ C : ℝ,0≤C ∧ ∀ s∈profileTimeInterval T,∀ r∈profileTimeInterval T,
      ∀ a b : ℝ,0<a→0<b→∀ p : Phase,
      (vlasovMeasure f s).real {z : Phase | ‖relPos Φ r s z p‖≤a ∧ ‖relVel Φ r s z p‖≤b}
        ≤ C*a^3*b^3 := by
  obtain ⟨M,hM,hMbound⟩ := density_value_bound_of_baseProfile hbase
  refine ⟨M*V3^2,by positivity,?_⟩
  intro s hs r hr a b ha hb p
  let q := Φ r s p
  let E : Set Phase := closedBall q.1 a ×ˢ closedBall q.2 b
  have hE : MeasurableSet E := measurableSet_closedBall.prod measurableSet_closedBall
  have hpre : {z : Phase | ‖relPos Φ r s z p‖≤a ∧ ‖relVel Φ r s z p‖≤b}=(Φ r s) ⁻¹' E := by
    ext z
    simp [E,q,relPos,relVel,position,velocity,Metric.mem_closedBall,dist_eq_norm]
  rw [hpre,measureReal_def,(measurePreserving_shifted hframe hr hs).measure_preimage hE.nullMeasurableSet]
  have hvol : (volume : Measure Phase) E=ENNReal.ofReal (V3^2*a^3*b^3) := by
    unfold E
    rw [show (volume : Measure Phase)=(volume : Measure Pos).prod (volume : Measure Pos) from rfl,Measure.prod_prod]
    have h1 := Measure.addHaar_closedBall (volume : Measure Pos) q.1 ha.le
    have h2 := Measure.addHaar_closedBall (volume : Measure Pos) q.2 hb.le
    rw [finrank_euclideanSpace_fin] at h1 h2
    rw [h1,h2,←ofReal_V3,←ENNReal.ofReal_mul (by positivity : 0≤a^3),
      ←ENNReal.ofReal_mul (by positivity : 0≤b^3),←ENNReal.ofReal_mul (by positivity [V3_nonneg] : 0≤a^3*V3)]
    congr 1
    ring
  have hμ : vlasovMeasure f r E≤ENNReal.ofReal (M*V3^2*a^3*b^3) := by
    calc vlasovMeasure f r E
        = ∫⁻ z in E,ENNReal.ofReal (f r z) := by rw [vlasovMeasure,withDensity_apply _ hE]
      _ ≤ ∫⁻ z in E,ENNReal.ofReal M := lintegral_mono (fun z=>ENNReal.ofReal_le_ofReal (hMbound r hr z))
      _ = ENNReal.ofReal M*(volume : Measure Phase) E := setLIntegral_const _ _
      _ = ENNReal.ofReal (M*V3^2*a^3*b^3) := by rw [hvol,←ENNReal.ofReal_mul hM]; congr 1; ring
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hμ

end RieszChaos.ProofsB
