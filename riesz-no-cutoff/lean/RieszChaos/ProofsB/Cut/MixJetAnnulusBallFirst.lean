module

public import RieszChaos.ProofsB.Mid.MidBallImpulseL1
public import RieszChaos.ProofsB.Cut.MixJetCanonical
public import RieszChaos.ProofsB.Cut.MixJetVisit

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
open scoped Interval ENNReal

set_option maxHeartbeats 650000 in
theorem cut_mix_ball_impulse_L1 (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) :
    ∃ C : ℝ,0≤C ∧
      ∀ N : ℕ,1≤N → ∀ s∈Icc 0 D.T,∀ L : ℝ,0<L→L≤1→∀ a : ℝ,0<a→∀ p : Phase,
        Integrable (midBallImpulse D.α D.flow.Φ s L a p) (vlasovMeasure (D.F N) s) ∧
        ∫ z,midBallImpulse D.α D.flow.Φ s L a p z ∂(vlasovMeasure (D.F N) s) ≤ C*L*a^(3-D.α) := by
  obtain ⟨C,hC,H⟩ := cut_mix_one_radius D hm
    (fun N hN => cut_mix_canonical_measure_preserving D hm N hN)
  refine ⟨C,hC,?_⟩
  intro N hN s hs L hL hL1 a ha p
  have hs' : s∈profileTimeInterval D.T := ⟨hs.1,by linarith [hs.2]⟩
  let μ := vlasovMeasure (D.F N) s
  haveI : IsProbabilityMeasure μ := D.prob N hN s hs'
  let ν := volume.restrict (Ioc (0:ℝ) L)
  haveI : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  let E (u : ℝ) := {x : Phase | ‖relPos D.flow.Φ (s+clamp01 L u) s x p‖≤a}
  let E' (u : ℝ) := {x : Phase | ‖relPos D.flow.Φ (s+u) s x p‖≤a}
  let F (z : Phase) := ∫ u,(E u).indicator (fun _=>(1:ℝ)) z ∂ν
  have hE : MeasurableSet {q : ℝ×Phase | q.2∈E q.1} :=
    measurableSet_visit_clamped_joint D.frame hs hL.le hL1 p a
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
  have he (z : Phase) : midBallImpulse D.α D.flow.Φ s L a p z=a^(-D.α)*F z := by
    rw [midBallImpulse,intervalIntegral.integral_of_le hL.le]
    unfold F
    rw [←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    change (E' u).indicator (fun _=>a^(-D.α)) z=a^(-D.α)*(E u).indicator (fun _=>1) z
    rw [hEeq u hu]
    by_cases hz : z∈E' u <;> simp [E',hz]
  have hFI : Integrable F μ := (integrable_const L).mono' hFm
    (ae_of_all _ fun z=>by rw [Real.norm_eq_abs,abs_of_nonneg (hFb z).1]; exact (hFb z).2)
  rw [show midBallImpulse D.α D.flow.Φ s L a p=(fun z=>a^(-D.α)*F z) from funext he]
  refine ⟨hFI.const_mul _,?_⟩
  rw [integral_const_mul]
  let G (q : ℝ×Phase) := (E q.1).indicator (fun _=>(1:ℝ)) q.2
  have hGm : Measurable G := measurable_const.indicator hE
  have hGI : Integrable G (ν.prod μ) := (integrable_const (1:ℝ)).mono' hGm.aestronglyMeasurable
    (ae_of_all _ fun q=>by by_cases hz : q.2∈E q.1 <;> simp [G,hz])
  have hEq : (∫ z,F z ∂μ)=∫ u,∫ z,G (u,z) ∂μ ∂ν := by
    rw [←integral_prod _ hGI,integral_prod_symm _ hGI]
  rw [hEq]
  have hrow : ∀ᵐ u ∂ν,∫ z,G (u,z) ∂μ≤C*a^3 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hr : s+u∈profileTimeInterval D.T := ⟨by linarith [hs.1,hu.1],by linarith [hs.2,hu.2]⟩
    change (∫ z,(E u).indicator (fun _=>(1:ℝ)) z ∂μ)≤_
    rw [hEeq u hu]
    have hEm : MeasurableSet (E' u) := measurableSet_relPos_col D.frame hr hs' p a
    rw [integral_indicator hEm,setIntegral_const,smul_eq_mul,mul_one]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity)
      (H N hN s hs' (s+u) hr (position (D.flow.Φ (s+u) s p)) a ha)
  have HH := integral_mono_ae hGI.integral_prod_left (integrable_const (C*a^3)) hrow
  rw [integral_const,smul_eq_mul] at HH
  have hv : ν.real univ=L := by
    rw [measureReal_def]
    change ((volume.restrict (Ioc 0 L)) univ).toReal=L
    rw [Measure.restrict_apply_univ,Real.volume_Ioc]
    simp [ENNReal.toReal_ofReal hL.le]
  rw [hv] at HH
  refine (mul_le_mul_of_nonneg_left HH (Real.rpow_nonneg ha.le _)).trans_eq ?_
  rw [←Real.rpow_natCast a 3]
  calc a^(-D.α)*(L*(C*a^(3:ℝ)))=C*L*(a^(3:ℝ)*a^(-D.α)) := by ring
    _ = C*L*a^(3-D.α) := by rw [←Real.rpow_add ha]; congr 1

end RieszChaos.ProofsB
