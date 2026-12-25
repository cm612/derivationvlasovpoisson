module

public import RieszChaos.ProofsB.Mid.MidBallImpulse
public import RieszChaos.ProofsB.N2.N2RowL2Raw

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
open scoped Interval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- The enlarged absolute shell impulse has the same exact squared
row scale L a^(4−2α) as the original annulus. Integrability is explicit. -/
theorem mid_ball_impulse_L2 {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ C : ℝ,0≤C ∧ ∃ u₀ : ℝ,0<u₀ ∧ u₀≤1 ∧
      ∀ s∈Icc 0 T,∀ L : ℝ,0<L→L≤u₀→∀ a : ℝ,0<a→a≤1→∀ p : Phase,
        Integrable (fun z=>midBallImpulse α Φ s L a p z^2) (vlasovMeasure f s) ∧
        ∫ z,midBallImpulse α Φ s L a p z^2 ∂(vlasovMeasure f s) ≤ C*L*a^(4-2*α) := by
  obtain ⟨C,hC,u₀,hu₀,hu₁,H⟩ := doubleTime_relPos_pair_le hbase hframe
  refine ⟨3*C,by positivity,u₀,hu₀,hu₁,?_⟩
  intro s hs L hL hL0 a ha ha1 p
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  let μ := vlasovMeasure f s
  haveI : IsProbabilityMeasure μ := hbase.isProbabilityMeasure_vlasovMeasure hframe hs'
  let ν := volume.restrict (Ioc (0:ℝ) L)
  haveI : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  let E (u : ℝ) := {x : Phase | ‖relPos Φ (s+clamp01 L u) s x p‖≤a}
  let E' (u : ℝ) := {x : Phase | ‖relPos Φ (s+u) s x p‖≤a}
  let F (z : Phase) := ∫ u,(E u).indicator (fun _=>(1:ℝ)) z ∂ν
  have hE : MeasurableSet {q : ℝ×Phase | q.2∈E q.1} :=
    measurableSet_visit_clamped_joint hframe hs hL.le (hL0.trans hu₁) p a
  have hEeq (u : ℝ) (hu : u∈Ioc 0 L) : E u=E' u := by
    ext z
    simp [E,E',clamp01_eq_of_mem_Ioc hu]
  have hFm : AEStronglyMeasurable F μ := by
    have hm : Measurable (fun q : ℝ×Phase=>(E q.1).indicator (fun _=>(1:ℝ)) q.2) :=
      measurable_const.indicator hE
    exact aeStronglyMeasurable_restrictIntegral (μ:=μ) (L:=L) hm.aestronglyMeasurable
  have hFb (z : Phase) : 0≤F z ∧ F z≤L := by
    have hi : Integrable (fun u=>(E u).indicator (fun _=>(1:ℝ)) z) ν := by
      have hm : Measurable (fun q : ℝ×Phase=>(E q.1).indicator (fun _=>(1:ℝ)) q.2) :=
        measurable_const.indicator hE
      have hsec : Measurable (fun u : ℝ=>(u,z)) := measurable_id.prodMk measurable_const
      refine (integrable_const (1:ℝ)).mono' (hm.comp hsec).aestronglyMeasurable (ae_of_all _ fun u=>?_ )
      by_cases hz : z∈E u <;> simp [hz]
    have hv : ν.real univ=L := by
      rw [measureReal_def]
      change ((volume.restrict (Ioc 0 L)) univ).toReal=L
      rw [Measure.restrict_apply_univ,Real.volume_Ioc]
      simp [ENNReal.toReal_ofReal hL.le]
    refine ⟨integral_nonneg (fun u=>indicator_nonneg (fun _ _=>by norm_num) _),?_⟩
    have H' := integral_mono hi (integrable_const (1:ℝ)) (fun u=>by by_cases hz : z∈E u <;> simp [hz])
    simpa [integral_const,hv] using H'
  have he (z : Phase) : midBallImpulse α Φ s L a p z=a^(-α)*F z := by
    rw [midBallImpulse,intervalIntegral.integral_of_le hL.le]
    unfold F
    rw [←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    change (E' u).indicator (fun _=>a^(-α)) z=a^(-α)*(E u).indicator (fun _=>1) z
    rw [hEeq u hu]
    by_cases hz : z∈E' u <;> simp [E',hz]
  have hF2 : Integrable (fun z=>F z^2) μ :=
    (integrable_const (L^2)).mono' (hFm.pow 2) (ae_of_all _ fun z=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hFb z).1 (hFb z).2 2)
  simp_rw [he,mul_pow]
  refine ⟨hF2.const_mul _,?_⟩
  rw [integral_const_mul]
  have H' := integral_sq_timeIndicator_eq (μ:=μ) hL.le hE
  simp only [intervalIntegral.integral_of_le hL.le] at H'
  change (∫ z,F z^2 ∂μ) = _ at H'
  rw [H']
  have hdouble : (∫ u in Ioc (0:ℝ) L,∫ u' in Ioc (0:ℝ) L,μ.real (E u∩E u')) =
      (∫ u in (0:ℝ)..L,∫ u' in (0:ℝ)..L,μ.real {x : Phase | ‖relPos Φ (s+u) s x p‖≤a ∧ ‖relPos Φ (s+u') s x p‖≤a}) := by
    simp only [intervalIntegral.integral_of_le hL.le]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u' hu'
    change μ.real (E u∩E u')=μ.real {x : Phase | ‖relPos Φ (s+u) s x p‖≤a ∧ ‖relPos Φ (s+u') s x p‖≤a}
    rw [hEeq u hu,hEeq u' hu']
    rfl
  rw [hdouble]
  have HH := H s hs L hL hL0 p a ha ha1
  refine (mul_le_mul_of_nonneg_left HH (sq_nonneg _)).trans_eq ?_
  have ha2 : (a^(-α))^2 = a^(-2*α) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul ha.le]
    congr 1; norm_num; ring
  rw [ha2,←Real.rpow_natCast a 4]
  calc a^(-2*α)*(3*C*L*a^(4:ℝ))=3*C*L*(a^(4:ℝ)*a^(-2*α)) := by ring
    _ = 3*C*L*a^(4-2*α) := by rw [←Real.rpow_add ha]; congr 1; ring

end RieszChaos.ProofsB
