module

public import RieszChaos.ProofsB.Cut.AsmTranscost
public import RieszChaos.ProofsB.Cut.AsmMovingSplit
public import RieszChaos.ProofsB.Cut.FinalPair

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory

theorem cut_final_time_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {h : ℝ} {F : ℝ × X → ℝ} {g : ℝ → ℝ}
    (hi : Integrable F ((volume.restrict (Ioc 0 h)).prod μ)) (hg : Continuous g) :
    Integrable (fun p => g p.1 * F p) ((volume.restrict (Ioc 0 h)).prod μ) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc 0 h) hg.continuousOn
  refine (hi.norm.const_mul C).mono'
    ((hg.measurable.comp measurable_fst).aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := h)))] with p hp
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC _ (Ioc_subset_Icc_self hp)) (norm_nonneg _)

theorem cut_final_eta_mul (D : CutTrial) {N : ℕ} (hN : 1 ≤ N) {μ : Measure (Config N)}
    [IsFiniteMeasure μ] {F : ℝ × Config N → ℝ}
    (hi : Integrable F ((volume.restrict (Ioc 0 (signH D.row N))).prod μ)) :
    Integrable (fun p => cutEta D.χ D.row N p.1 * F p)
      ((volume.restrict (Ioc 0 (signH D.row N))).prod μ) := by
  have hη : Continuous (cut_asm_eta_smooth D N) :=
    continuous_const.sub ((contDiff_smoothExtend D.hχ).continuous.comp (continuous_id.div_const _))
  refine (cut_final_time_mul hi hη).congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := signH D.row N)))] with p hp
  unfold cut_asm_eta_smooth cutEta
  rw [smoothExtend_eq_chi_of_nonneg D.hχ
    (div_nonneg hp.1.le (mul_nonneg (by norm_num) (signm_pos D.row hN).le))]

theorem cut_final_gate (D : CutTrial) {N : ℕ} (hN : 1 ≤ N) {μ : Measure (Config N)}
    [IsFiniteMeasure μ] {F : ℝ × Config N → ℝ}
    (hi : Integrable F ((volume.restrict (Ioc 0 (signH D.row N))).prod μ)) (i j : Fin N) :
    Integrable (fun p => cutSwitch D.χ D.row i j p.2 * F p)
      ((volume.restrict (Ioc 0 (signH D.row N))).prod μ) := by
  refine hi.norm.mono' (((cut_meas_switch D.hχ D.row hN i j).comp
    measurable_snd).aestronglyMeasurable.mul hi.aestronglyMeasurable) (ae_of_all _ fun p => ?_)
  obtain ⟨h0,h1⟩ := cut_asm_switch_bounds D.hχ D.row i j p.2
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg h0]
  exact mul_le_of_le_one_left (norm_nonneg _) h1

end RieszChaos.ProofsB
