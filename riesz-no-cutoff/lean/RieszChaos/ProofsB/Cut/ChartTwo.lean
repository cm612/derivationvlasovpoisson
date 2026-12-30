module

public import RieszChaos.ProofsB.Cut.ChartResample

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Function Filter
open scoped ENNReal

/-- Resample two satellites and keep the ordered velocity variables. -/
theorem cut_chart_two {N : ℕ} {ρ : Phase → ℝ} [IsProbabilityMeasure (oneParticleMeasure ρ)]
    (hm : Measurable ρ) {W : Pos → ℝ≥0∞} (hw : Measurable W)
    [SFinite (volume.withDensity W)]
    (hρ : ∀ z : Phase, ENNReal.ofReal (ρ z) ≤ W (velocity z))
    (j k : Fin N) {F : Config N → ℝ≥0∞} (hF : Measurable F) :
    let μ := productMeasure (oneParticleMeasure ρ) N
    let ν := volume.withDensity W
    let vol := (volume : Measure Pos).prod volume
    (∫⁻ Z, F Z ∂μ) ≤ ∫⁻ Z, ∫⁻ v, ∫⁻ w,
      ∫⁻ p, F (cut_chart_section Z j k v w p) ∂vol ∂ν ∂ν ∂μ := by
  intro μ ν vol
  let H := fun Z => ∫⁻ z, F (update Z j z) ∂oneParticleMeasure ρ
  have hH : Measurable H := (hF.comp (rvs_measurable_update j)).lintegral_prod_right'
  rw [cut_chart_resample _ j hF,cut_chart_resample _ k hH]
  refine lintegral_mono fun Z => ?_
  have hZ : Measurable (fun z => H (update Z k z)) := hH.comp (measurable_update Z)
  refine (cut_chart_velocity hm hw hρ hZ).trans ?_
  let G := fun (v w x y : Pos) => F (cut_chart_section Z j k v w (x,y))
  have hG : Measurable (fun p : (Pos × Pos) × (Pos × Pos) =>
      G p.1.1 p.1.2 p.2.1 p.2.2) := by
    have hu : Measurable (fun p : (Pos × Pos) × (Pos × Pos) =>
        update Z k (p.2.1,p.1.2)) :=
      (measurable_update Z).comp (measurable_snd.fst.prodMk measurable_fst.snd)
    exact hF.comp ((rvs_measurable_update j).comp
      (hu.prodMk (measurable_snd.snd.prodMk measurable_fst.fst)))
  have hint : Measurable (fun p : Pos × Pos =>
      ∫⁻ q, G p.1 p.2 q.1 q.2 ∂vol) := hG.lintegral_prod_right'
  change _ ≤ ∫⁻ v, ∫⁻ w, ∫⁻ q, G v w q.1 q.2 ∂vol ∂ν ∂ν
  conv_rhs => rw [lintegral_lintegral_swap hint.aemeasurable]
  refine lintegral_mono fun w => ?_
  have hG' : Measurable (fun p : (Pos × Pos) × Pos => G p.1.1 w p.1.2 p.2) := by
    have hmap : Measurable (fun p : (Pos × Pos) × Pos =>
        ((p.1.1,w),(p.1.2,p.2))) :=
      (measurable_fst.fst.prodMk measurable_const).prodMk (measurable_fst.snd.prodMk measurable_snd)
    exact hG.comp hmap
  have hswap : Measurable (fun p : Pos × Pos => ∫⁻ y, G p.1 w p.2 y ∂volume) :=
    hG'.lintegral_prod_right'
  have he (v : Pos) : (∫⁻ q, G v w q.1 q.2 ∂vol) =
      ∫⁻ x, ∫⁻ y, G v w x y ∂volume ∂volume :=
    lintegral_prod _ (hF.comp (cut_chart_section_meas Z j k v w)).aemeasurable
  simp_rw [he]
  conv_rhs => rw [lintegral_lintegral_swap hswap.aemeasurable]
  refine lintegral_mono fun x => ?_
  exact cut_chart_velocity hm hw hρ (hF.comp (measurable_update (update Z k (x,w))))

end RieszChaos.ProofsB
