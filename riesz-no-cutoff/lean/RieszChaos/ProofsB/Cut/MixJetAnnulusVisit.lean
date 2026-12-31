module

public import RieszChaos.ProofsB.Mid.MidPhysicalShellRows
public import RieszChaos.ProofsB.Cut.MixJetVisit
public import RieszChaos.ProofsB.Cut.MixJetCanonical

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set Metric
open scoped ENNReal

set_option maxHeartbeats 500000 in
theorem cut_mix_phase_visit (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) :
    ∃ C : ℝ,0≤C ∧ ∀ N : ℕ,1≤N → ∀ s∈profileTimeInterval D.T,∀ r∈profileTimeInterval D.T,
      ∀ a b : ℝ,0<a→0<b→∀ p : Phase,
      (vlasovMeasure (D.F N) s).real {z : Phase | ‖relPos D.flow.Φ r s z p‖≤a ∧ ‖relVel D.flow.Φ r s z p‖≤b}
        ≤ C*a^3*b^3 := by
  obtain ⟨M,hM,hMbound⟩ := cut_mix_density_decay D hm 0
  refine ⟨M*V3^2,by positivity,?_⟩
  intro N hN s hs r hr a b ha hb p
  let q := D.flow.Φ r s p
  let E : Set Phase := closedBall q.1 a ×ˢ closedBall q.2 b
  have hE : MeasurableSet E := measurableSet_closedBall.prod measurableSet_closedBall
  have hpre : {z : Phase | ‖relPos D.flow.Φ r s z p‖≤a ∧ ‖relVel D.flow.Φ r s z p‖≤b}=(D.flow.Φ r s) ⁻¹' E := by
    ext z
    simp [E,q,relPos,relVel,position,velocity,Metric.mem_closedBall,dist_eq_norm]
  rw [hpre,measureReal_def,(cut_mix_canonical_measure_preserving D hm N hN s hs r hr).measure_preimage hE.nullMeasurableSet]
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
  have hμ : vlasovMeasure (D.F N) r E≤ENNReal.ofReal (M*V3^2*a^3*b^3) := by
    calc vlasovMeasure (D.F N) r E
        = ∫⁻ z in E,ENNReal.ofReal (D.F N r z) := by rw [vlasovMeasure,withDensity_apply _ hE]
      _ ≤ ∫⁻ z in E,ENNReal.ofReal M := lintegral_mono (fun z=>ENNReal.ofReal_le_ofReal (by simpa only [pow_zero,mul_one] using (hMbound N r hr z).2))
      _ = ENNReal.ofReal M*(volume : Measure Phase) E := setLIntegral_const _ _
      _ = ENNReal.ofReal (M*V3^2*a^3*b^3) := by rw [hvol,←ENNReal.ofReal_mul hM]; congr 1; ring
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hμ

set_option maxHeartbeats 550000 in
theorem cut_mix_physical_shell_rows (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (hα2 : D.α≤2) :
    ∃ C1 C2 : ℝ,0≤C1 ∧ 0≤C2 ∧ ∀ N : ℕ,1≤N → ∀ s∈profileTimeInterval D.T,∀ r∈profileTimeInterval D.T,
      ∀ c B ν d : ℝ,0<c→c≤B→B≤1→0<ν→0≤d→d≤2-D.α→∀ p : Phase,
        Integrable (midPhysicalSpatialWeight D.α D.flow.Φ r s c B p) (vlasovMeasure (D.F N) s) ∧
        Integrable (midPhysicalVelocityWeight D.α D.flow.Φ r s c B ν p) (vlasovMeasure (D.F N) s) ∧
        (∫ z,midPhysicalSpatialWeight D.α D.flow.Φ r s c B p z ∂(vlasovMeasure (D.F N) s))≤C1*(shellJ B (c/2):ℝ)*B^d ∧
        (∫ z,midPhysicalVelocityWeight D.α D.flow.Φ r s c B ν p z ∂(vlasovMeasure (D.F N) s))≤C2*(shellJ B (c/2):ℝ)*ν^3*B^(1+d) := by
  obtain ⟨Cv,hCv,HV⟩ := cut_mix_one_radius D hm
    (fun N hN => cut_mix_canonical_measure_preserving D hm N hN)
  obtain ⟨Cp,hCp,HP⟩ := cut_mix_phase_visit D hm
  have hα := D.hα.one_lt
  refine ⟨Cv*(2:ℝ)^(1+D.α)*(2:ℝ)^(2-D.α),Cp*(2:ℝ)^D.α*(2:ℝ)^(3-D.α)*8,by positivity,by positivity,?_⟩
  intro N hN s hs r hr c B ν d hc hcB hB1 hν hd hdα p
  let μ := vlasovMeasure (D.F N) s
  haveI : IsProbabilityMeasure μ := D.prob N hN s hs
  let Y (z : Phase) := ‖relPos D.flow.Φ r s z p‖
  let W (z : Phase) := ‖relVel D.flow.Φ r s z p‖
  have hflow := continuous_flow_shifted D.frame hr hs
  have hYc : Continuous (fun z : Phase=> (D.flow.Φ r s z).1-(D.flow.Φ r s p).1) :=
    (continuous_fst.comp hflow).sub continuous_const
  have hWc : Continuous (fun z : Phase=> (D.flow.Φ r s z).2-(D.flow.Φ r s p).2) :=
    (continuous_snd.comp hflow).sub continuous_const
  have hYm : Measurable Y := hYc.norm.measurable
  have hWm : Measurable W := hWc.norm.measurable
  have hV (a : ℝ) (ha : 0<a) : μ.real {z | Y z≤a}≤Cv*a^3 := by
    change (vlasovMeasure (D.F N) s).real {z : Phase | ‖position (D.flow.Φ r s z)-position (D.flow.Φ r s p)‖≤a}≤Cv*a^3
    exact ENNReal.toReal_le_of_le_ofReal (by positivity)
      (HV N hN s hs r hr (position (D.flow.Φ r s p)) a ha)
  have hP (a : ℝ) (ha : 0<a) : μ.real {z | Y z≤a ∧ W z≤2*ν}≤Cp*a^3*(2*ν)^3 := by
    change (vlasovMeasure (D.F N) s).real {z : Phase | ‖relPos D.flow.Φ r s z p‖≤a ∧ ‖relVel D.flow.Φ r s z p‖≤2*ν}≤_
    exact HP N hN s hs r hr a (2*ν) ha (by positivity) p
  exact mid_derivative_shell_rows Y W hYm hWm (fun z=>norm_nonneg _) hα hα2 hc hcB hB1 hν hd hdα hCv hCp hV hP

end RieszChaos.ProofsB
