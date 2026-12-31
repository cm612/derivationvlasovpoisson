module

public import RieszChaos.ProofsB.Cut.AsmGateIntegrable
public import RieszChaos.ProofsB.Cut.TrpSection
public import RieszChaos.ProofsB.Cut.CutRegularity
public import RieszChaos.ProofsB.M3.SymContinuous

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory RieszChaos.Proofs

theorem cut_final_pair_at {N : ℕ} {P : ConfigObservable N}
    (hP : Measurable (Function.uncurry P)) (s : ℝ) : Measurable (P s) :=
  hP.comp (measurable_const.prodMk measurable_id)

set_option maxHeartbeats 420000 in
theorem cut_final_pair_meas (D : CutTrial) (n N : ℕ) (s : ℝ) (hn : 1 ≤ N) :
    Measurable (cutP D.row (cut_raw D n N) s) ∧ Measurable (cutA D.row (cut_raw D n N) s) := by
  have hm (i j : Fin N) :
      Measurable (fun p : (ℝ × Config N) × ℝ => cut_raw D n N p.1.1 i j p.2 p.1.2) :=
    cut_meas_predictedSymbol (a := fun t => D.a N (flowClamp D.T t)) (cut_symbol_continuous D N hn).measurable D.hχ D.row D.flow n hn i j
  have hh := (signH_pos D.row hn).le
  exact ⟨cut_final_pair_at (P := cutP D.row (cut_raw D n N))
      (cut_measurable_P (L := cut_raw D n N) hh hm) s,
    cut_final_pair_at (P := cutA D.row (cut_raw D n N))
      (cut_measurable_A (L := cut_raw D n N) hh hm) s⟩

theorem cut_final_pair_joint {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {h : ℝ} (hh : 0 ≤ h) {F : ℝ → X → ℝ}
    (hm : Measurable (fun p : X × ℝ => F p.2 p.1))
    (hc : ∀ Z, ContinuousOn (fun u => F u Z) (Icc 0 h))
    (hi : Integrable (fun Z => (∫ u in (0:ℝ)..h, |F u Z|)^2) μ) :
    Integrable (Function.uncurry F) ((volume.restrict (Ioc 0 h)).prod μ) := by
  let ν := volume.restrict (Ioc 0 h)
  have hi' : Integrable (fun Z => (∫ u, ‖F u Z‖ ∂ν)^2) μ := by
    simpa only [ν,Real.norm_eq_abs,intervalIntegral.integral_of_le hh] using hi
  have hm' : AEStronglyMeasurable (fun Z => ∫ u, ‖F u Z‖ ∂ν) μ :=
    hm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
  have h₂ := (memLp_two_iff_integrable_sq hm').2 hi'
  have hj : Integrable (fun p : X × ℝ => F p.2 p.1) (μ.prod ν) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).2
      ⟨ae_of_all _ fun Z => ?_,h₂.integrable (by norm_num)⟩
    exact (hc Z).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  exact hj.swap

theorem cut_final_pair_raw (h : cut_E1) (D : CutTrial) : cut_asm_raw_integrable_at D := by
  filter_upwards [h D] with n hn
  obtain ⟨C,_,H⟩ := hn 1 one_pos
  filter_upwards [H,eventually_ge_atTop (1:ℕ)] with N H hN
  intro s hs i j hij
  have hi := (H s hs i j hij.ne).1
  let _ := D.prob N hN s (profileTimeInterval_subset hs)
  rw [productLaw_eq_pi] at hi ⊢
  have hc := cut_symbol_continuous D N hN
  exact cut_final_pair_joint (signH_pos D.row hN).le
    (cut_triple_raw_measurable D n N s hN hc.measurable i j)
    (fun Z => cut_triple_raw_continuousOn D n N hN s hs i j hij.ne Z hc) hi

end RieszChaos.ProofsB
