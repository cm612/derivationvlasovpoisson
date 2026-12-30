module

public import RieszChaos.ProofsB.Cut.ChartResample

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Function Filter
open scoped ENNReal

theorem cut_chart_law {N : ℕ} {ρ : Phase → ℝ} [IsProbabilityMeasure (oneParticleMeasure ρ)]
    (hm : Measurable ρ) {W : Pos → ℝ≥0∞} (hw : Measurable W)
    (hρ : ∀ z : Phase, ENNReal.ofReal (ρ z) ≤ W (velocity z))
    (j : Fin N) {G : Set (Config N)} (hG : MeasurableSet G)
    {Y : Config N → Pos} (hY : Measurable Y) {C : ℝ≥0∞}
    (hchart : ∀ Z : Config N, ∀ v : Pos, let A := fun x : Pos => update Z j (x,v)
      Measure.map (fun x => Y (A x)) (volume.restrict (A ⁻¹' G)) ≤
        C • (volume : Measure Pos)) :
    let μ := productMeasure (oneParticleMeasure ρ) N
    Measure.map Y (μ.restrict G) ≤
      ((volume.withDensity W) univ * C) • (volume : Measure Pos) := by
  intro μ
  let : IsProbabilityMeasure μ := by unfold μ productMeasure; infer_instance
  refine Measure.le_intro fun B hB _ => ?_
  rw [Measure.map_apply hY hB, Measure.restrict_apply (hY hB),
    smul_apply, smul_eq_mul]
  let E := Y ⁻¹' B ∩ G
  have hE := (hY hB).inter hG
  let F := E.indicator (fun _ => (1:ℝ≥0∞))
  have hF : Measurable F := measurable_const.indicator hE
  have hZ (Z : Config N) :
      (∫⁻ z, F (update Z j z) ∂oneParticleMeasure ρ) ≤
        (volume.withDensity W) univ * (C * volume B) := by
    have hm' : Measurable (fun z => F (update Z j z)) := hF.comp (measurable_update Z)
    refine (cut_chart_velocity hm hw hρ hm').trans ?_
    rw [mul_comm, ← lintegral_const]
    refine lintegral_mono fun v => ?_
    let A := fun x : Pos => update Z j (x,v)
    have hA : Measurable A := (measurable_update Z).comp (measurable_id.prodMk measurable_const)
    have hi := hchart Z v B
    dsimp only at hi
    have hY' : Measurable (fun x => Y (A x)) := hY.comp hA
    rw [Measure.map_apply hY' hB,Measure.restrict_apply (hY' hB),smul_apply,
      smul_eq_mul] at hi
    have he : (fun x => F (A x)) = (A ⁻¹' E).indicator (fun _ => (1:ℝ≥0∞)) := by
      funext x
      unfold F
      by_cases hx : A x ∈ E
      · rw [indicator_of_mem hx,indicator_of_mem (show x ∈ A ⁻¹' E from hx)]
      · rw [indicator_of_notMem hx,indicator_of_notMem (show x ∉ A ⁻¹' E from hx)]
    change (∫⁻ x, F (A x) ∂volume) ≤ _
    rw [he,lintegral_indicator (hE.preimage hA),setLIntegral_one]
    exact hi
  have he : μ E = ∫⁻ Z, F Z ∂μ := by
    unfold F
    rw [lintegral_indicator hE,setLIntegral_one]
  change μ E ≤ _
  rw [he,cut_chart_resample _ j hF]
  refine (lintegral_mono hZ).trans_eq ?_
  rw [lintegral_const,show μ univ = 1 from measure_univ,mul_one,mul_assoc]

end RieszChaos.ProofsB
