module

public import RieszChaos.ProofsB.Cut.MixCentringDef
public import RieszChaos.ProofsB.Cut.CoulMixtureSmallKernel
public import RieszChaos.ProofsB.Cut.DiscardScoreMean
public import RieszChaos.ProofsB.Cut.MixSymbolKernel

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal

/-- The small part, for the score of the law. -/
theorem cut_mix_physical_small_at (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N)) (hcentre : cut_mix_centring_at D) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T,
      cut_small D N s = fun z w => bKernel (linearisedKernel D.α (D.F N)) s z w -
        bKernel (regularisedLinearisedKernel D.α D.χ (signRstar D.row N) (D.F N)) s z w := by
  obtain ⟨C,hC,hdec⟩ := cut_mix_density_bracket D hm 8
  obtain ⟨B,hB,hW⟩ := cut_mix_chart_weight D hm
  let W := cut_chart_weight B
  let c := (∫⁻ v : Pos, W v).toReal
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  have hci : (∫⁻ v : Pos, W v) ≤ ENNReal.ofReal c := by
    have hh : (∫⁻ v : Pos, W v) < ⊤ := by
      let _ := cut_chart_weight_finite B
      have h := measure_lt_top ((volume : Measure Pos).withDensity W) univ
      simpa only [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] using h
    exact (ENNReal.ofReal_toReal hh.ne).ge
  have hrp : 0 < (D.row.Rstar : ℝ) := by
    rcases D.hrow with hr | hr <;> norm_num [hr,scalesRowSubcritical,scalesRowCoulomb]
  have hl : Tendsto (fun N : ℕ => signRstar D.row N) atTop (𝓝 0) := by
    simpa [signRstar,lengthScale,Function.comp_def] using
      (tendsto_rpow_neg_atTop hrp).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hl.eventually (Iic_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    eventually_ge_atTop (1:ℕ)] with N hR hN
  intro s hs
  have ht := profileTimeInterval_subset hs
  have ⟨L,hL,hLb,hcent⟩ := hcentre N hN s hs
  have hLa (z : Phase) : ‖D.a N s z‖ ≤ L := by rw [ha N]; exact hLb z
  have hcent' : ∀ {G : Pos → Pos}, Measurable G →
    Integrable (fun x : Pos => ‖G x‖ * (1+‖x‖)^(-(4:ℝ))) →
    ∫ z : Phase, ⟪D.a N s z,G z.1⟫_ℝ ∂vlasovMeasure (D.F N) s = 0 := by
    intro G hg hgi
    rw [ha N]
    exact hcent hg hgi
  have he := cut_discard_score_mean_of_centring D N hN s hs
    (by linarith [show signRstar D.row N ≤ 1/2 from hR])
    hL hLa hcent' (cut_chart_weight_meas B) (hW N s hs) hc hci
  have hmean : (∫ x, ∫ y, ⟪velocityScore (D.F N) s x - velocityScore (D.F N) s y,
      cut_discard_force D.α D.χ (signRstar D.row N) (position x-position y)⟫_ℝ
        ∂vlasovMeasure (D.F N) s ∂vlasovMeasure (D.F N) s) = 0 := by
    simpa only [cut_discard_force,cut_discard_outer,symbolKernel,ha N,real_inner_smul_right] using he
  let _ := D.prob N hN s ht
  have hψ : Measurable (velocityScore (D.F N) s) := by
    rw [← ha N]
    exact cut_mix_trial_score_meas D N hN ht
  funext z w
  unfold cut_small
  rw [ha N]
  exact cut_coul_small_kernel_of_slice D.hα (D.meas N hN s ht) (fun z => (hdec N s ht z).1)
    hC (fun z => (hdec N s ht z).2) hψ hLb hcent D.hχ (signRstar_pos D.row hN) hmean z w

end RieszChaos.ProofsB
