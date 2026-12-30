module

public import RieszChaos.ProofsB.Cut.ChartRoot

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Function
open scoped ENNReal

/-- Fixed-velocity spatial comparison lifts to the full joint product
measure with the law of the root and both satellite velocities retained. -/
theorem cut_chart_joint_law {N : ℕ} {ρ : Phase → ℝ} [IsProbabilityMeasure (oneParticleMeasure ρ)]
    (hm : Measurable ρ) {W : Pos → ℝ≥0∞} (hw : Measurable W)
    [SFinite (volume.withDensity W)]
    (hρ : ∀ z : Phase, ENNReal.ofReal (ρ z) ≤ W (velocity z))
    {i j k : Fin N} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {G : Set (Config N)} (hG : MeasurableSet G)
    {Y : Config N → Pos × Pos} (hY : Measurable Y) {C : ℝ≥0∞}
    (hchart : ∀ Z : Config N, ∀ v w : Pos,
      let A := cut_chart_section Z j k v w
      let vol := (volume : Measure Pos).prod volume
      Measure.map (fun p => Y (A p)) (vol.restrict (A ⁻¹' G)) ≤ C • vol) :
    let μ := productMeasure (oneParticleMeasure ρ) N
    let ν := volume.withDensity W
    let vol := (volume : Measure Pos).prod volume
    let root := fun Z : Config N => (Z i,velocity (Z j),velocity (Z k))
    Measure.map (fun Z => (root Z,Y Z)) (μ.restrict G) ≤
      C • ((oneParticleMeasure ρ).prod (ν.prod ν)).prod vol := by
  intro μ ν vol root
  let F := fun Z => (root Z,Y Z)
  have hπ (a : Fin N) : Measurable (fun Z : Config N => Z a) := measurable_pi_apply a
  have hF : Measurable F := ((hπ i).prodMk
    ((measurable_snd.comp (hπ j)).prodMk (measurable_snd.comp (hπ k)))).prodMk hY
  refine Measure.le_intro fun B hB _ => ?_
  rw [Measure.map_apply hF hB,Measure.restrict_apply (hF hB),smul_apply,smul_eq_mul,
    Measure.prod_apply hB]
  let E := F ⁻¹' B ∩ G
  have hE : MeasurableSet E := (hF hB).inter hG
  let L := E.indicator (fun _ => (1:ℝ≥0∞))
  have hL : Measurable L := measurable_const.indicator hE
  have he : μ E = ∫⁻ Z, L Z ∂μ := by
    unfold L
    rw [lintegral_indicator hE,setLIntegral_one]
  let f := fun a : Phase × Pos × Pos => vol (Prod.mk a ⁻¹' B)
  have hf : Measurable f := measurable_measure_prodMk_left hB
  change μ E ≤ C * ∫⁻ a, f a ∂(oneParticleMeasure ρ).prod (ν.prod ν)
  rw [he,← cut_chart_root _ ν i hf]
  refine (cut_chart_two hm hw hρ j k hL).trans (lintegral_mono fun Z =>
    lintegral_mono fun v => lintegral_mono fun w => ?_)
  let A := cut_chart_section Z j k v w
  have hA := cut_chart_section_meas Z j k v w
  have htest : Measurable (fun p => Y (A p)) := hY.comp hA
  let S := Prod.mk (Z i,v,w) ⁻¹' B
  have hS : MeasurableSet S := hB.preimage (measurable_const.prodMk measurable_id)
  have hu (p : Pos × Pos) : root (A p) = (Z i,v,w) := by
    simp [root,A,cut_chart_section,update_of_ne hij,update_of_ne hik,update_of_ne hjk.symm,velocity]
  have hset : A ⁻¹' E = (fun p => Y (A p)) ⁻¹' S ∩ (A ⁻¹' G) := by
    ext p
    simp only [E,F,S,mem_preimage,mem_inter_iff,hu]
  have hlin : (∫⁻ p, L (A p) ∂vol) = vol (A ⁻¹' E) := by
    have hfun : (fun p => L (A p)) = (A ⁻¹' E).indicator (fun _ => (1:ℝ≥0∞)) := by
      funext p
      unfold L
      by_cases hp : A p ∈ E
      · rw [indicator_of_mem hp,indicator_of_mem (show p ∈ A ⁻¹' E from hp)]
      · rw [indicator_of_notMem hp,indicator_of_notMem (show p ∉ A ⁻¹' E from hp)]
    rw [hfun,lintegral_indicator (hE.preimage hA),setLIntegral_one]
  have h := hchart Z v w S
  rw [Measure.map_apply htest hS,Measure.restrict_apply (htest hS),smul_apply,smul_eq_mul] at h
  exact hlin.trans_le (by rw [hset]; exact h : vol (A ⁻¹' E) ≤ C * vol S)

end RieszChaos.ProofsB
