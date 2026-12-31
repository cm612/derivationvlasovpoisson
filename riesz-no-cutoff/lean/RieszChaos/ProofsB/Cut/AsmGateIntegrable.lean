module

public import RieszChaos.ProofsB.Cut.AsmGateCorrection
public import RieszChaos.ProofsB.Cut.AsmTranscost
public import RieszChaos.ProofsB.Cut.ForestVisitPair
public import RieszChaos.ProofsB.Cut.CutSwitchMeas

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory Filter
open scoped BigOperators

/-- Joint raw-pair integrability on the E6b window. -/
def cut_asm_raw_integrable_at (D : CutTrial) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T,
    ∀ i j : Fin N, i < j → Integrable (Function.uncurry (cut_raw D n N s i j))
      ((volume.restrict (Ioc 0 (signH D.row N))).prod (productLaw (D.F N) s N))

set_option maxHeartbeats 500000 in
/-- Bounded taper and gate factors preserve raw-pair integrability. -/
theorem cut_asm_gate_correction_integrable (D : CutTrial) (n : ℕ) {N : ℕ} (hN : 1 ≤ N)
    (s : ℝ) (hs : s ∈ profileTimeInterval D.T)
    (β : ℝ → ℝ) (hβ : Measurable β) (hβb : ∀ u ∈ Ioc 0 (signH D.row N), |β u| ≤ 1)
    (hRaw : ∀ i j : Fin N, i < j → Integrable (Function.uncurry (cut_raw D n N s i j))
      ((volume.restrict (Ioc 0 (signH D.row N))).prod (productLaw (D.F N) s N))) :
    Integrable (cut_asm_gate_correction D n N s β) (productLaw (D.F N) s N) := by
  let μ := productLaw (D.F N) s N
  let h := signH D.row N
  let ν := volume.restrict (Ioc 0 h)
  let : IsProbabilityMeasure (vlasovMeasure (D.F N) s) := D.prob N hN s hs
  let : IsProbabilityMeasure μ := by unfold μ; rw [productLaw_eq_pi]; infer_instance
  have hm := signm_pos D.row hN
  have hQ (i j : Fin N) (hij : i < j) :
      Integrable (fun p : ℝ × Config N => β p.1 * cutEta D.χ D.row N p.1 *
        cutSwitch D.χ D.row i j p.2 * cut_raw D n N s i j p.1 p.2) (ν.prod μ) := by
    let W (p : ℝ × Config N) := β p.1 * cut_asm_eta_smooth D N p.1 * cutSwitch D.χ D.row i j p.2
    have hη : Continuous (cut_asm_eta_smooth D N) :=
      continuous_const.sub ((contDiff_smoothExtend D.hχ).continuous.comp (continuous_id.div_const _))
    have hW : Measurable W := ((hβ.comp measurable_fst).mul (hη.measurable.comp measurable_fst)).mul
      ((cut_meas_switch D.hχ D.row hN i j).comp measurable_snd)
    have hu : ∀ᵐ u ∂ν, u ∈ Ioc 0 h := ae_restrict_mem measurableSet_Ioc
    have hp := (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := μ)).tendsto_ae.eventually hu
    have hEq (u : ℝ) (hu : 0 ≤ u) : cut_asm_eta_smooth D N u = cutEta D.χ D.row N u := by
      unfold cut_asm_eta_smooth cutEta
      rw [smoothExtend_eq_chi_of_nonneg D.hχ (div_nonneg hu (by positivity))]
    have hb : ∀ᵐ p ∂(ν.prod μ), ‖W p‖ ≤ (1:ℝ) := by
      filter_upwards [hp] with p hp
      unfold W
      rw [hEq _ hp.1.le,Real.norm_eq_abs,abs_mul,abs_mul]
      have hη' := D.hχ.mem_Icc (div_nonneg hp.1.le (show 0 ≤ 20*signm D.row N by positivity))
      have he : |cutEta D.χ D.row N p.1| ≤ 1 := by
        unfold cutEta
        exact abs_le.mpr ⟨by linarith [hη'.2],by linarith [hη'.1]⟩
      have hC := cut_asm_switch_bounds D.hχ D.row i j p.2
      rw [abs_of_nonneg hC.1]
      calc
        _ ≤ (1:ℝ)*1*1 := mul_le_mul
          (mul_le_mul (hβb p.1 hp) he (abs_nonneg _) zero_le_one)
          hC.2 hC.1 (by norm_num)
        _ = _ := by ring
    refine ((hRaw i j hij).bdd_mul hW.aestronglyMeasurable hb).congr ?_
    filter_upwards [hp] with p hp
    change W p * cut_raw D n N s i j p.1 p.2 = _
    unfold W
    rw [hEq _ hp.1.le]
  change Integrable (fun Z => (N:ℝ)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
    ∫ u in (0:ℝ)..h, β u * cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z *
      cut_raw D n N s i j u Z) μ
  have hh : 0 ≤ h := (signH_pos D.row hN).le
  simp_rw [intervalIntegral.integral_of_le hh]
  exact (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j hj =>
    (hQ i j (Finset.mem_filter.mp hj).2).integral_prod_right).const_mul _

set_option maxHeartbeats 600000 in
/-- The finite two-visit factor preserves joint integrability and the
late time window is a restriction of the raw-pair window. -/
theorem cut_asm_two_visit_integrable (D : CutTrial) (n : ℕ) {N : ℕ} (hN : 1 ≤ N)
    (s : ℝ) (hs : s ∈ profileTimeInterval D.T) (i j : Fin N)
    (hRaw : Integrable (Function.uncurry (cut_raw D n N s i j))
      ((volume.restrict (Ioc 0 (signH D.row N))).prod (productLaw (D.F N) s N))) :
    Integrable (fun p : ℝ × Config N => |cut_raw D n N s i j p.1 p.2| *
      cut_twoVisitPairs (cut_twoVisitFactors i j) (cut_twoVisitS D.row i j p.2))
      ((volume.restrict (Ioc (20*signm D.row N) (signH D.row N))).prod (productLaw (D.F N) s N)) := by
  let μ := productLaw (D.F N) s N
  let h := signH D.row N
  let l := 20*signm D.row N
  let V (Z : Config N) := cut_twoVisitPairs (cut_twoVisitFactors i j) (cut_twoVisitS D.row i j Z)
  let E := cut_twoVisitFactors i j
  let : IsProbabilityMeasure (vlasovMeasure (D.F N) s) := D.prob N hN s hs
  let : IsProbabilityMeasure μ := by unfold μ; rw [productLaw_eq_pi]; infer_instance
  have hl : 0 ≤ l := by dsimp [l]; positivity [signm_pos D.row hN]
  have hS (e : Fin N × Bool) : Measurable (fun Z : Config N => cut_twoVisitS D.row i j Z e) :=
    cut_visit_pair_meas D.row hN i j e.1 e.2
  have hV : Measurable V :=
    Finset.measurable_fun_sum _ fun e _ => Finset.measurable_fun_sum _ fun e' _ => (hS e).mul (hS e')
  have hb (Z : Config N) : ‖V Z‖ ≤ (E.card:ℝ)^2 := by
    have hS' (e : Fin N × Bool) : cut_twoVisitS D.row i j Z e ∈ Icc (0:ℝ) 1 := by
      unfold cut_twoVisitS switchS
      split_ifs <;> norm_num
    have h₀ : 0 ≤ V Z := Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun e' _ =>
      mul_nonneg (hS' e).1 (hS' e').1
    rw [Real.norm_eq_abs,abs_of_nonneg h₀]
    calc
      _ ≤ ∑ e ∈ E, ∑ e' ∈ E.erase e, (1:ℝ) := by
        refine Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun e' _ => ?_
        exact (mul_le_mul (hS' e).2 (hS' e').2 (hS' e').1 (by norm_num)).trans_eq (by ring)
      _ ≤ ∑ _ ∈ E, (E.card:ℝ) := by
        refine Finset.sum_le_sum fun e _ => ?_
        simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_le]
        exact Finset.card_le_card (Finset.erase_subset _ _)
      _ = _ := by simp [nsmul_eq_mul,pow_two]
  have hle : (volume.restrict (Ioc l h)).prod μ ≤ (volume.restrict (Ioc 0 h)).prod μ :=
    Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_left hl) le_rfl) le_rfl
  refine ((hRaw.mono_measure hle).abs.bdd_mul
    (hV.comp measurable_snd).aestronglyMeasurable (ae_of_all _ fun p => hb p.2)).congr ?_
  exact ae_of_all _ fun p => show V p.2 * |cut_raw D n N s i j p.1 p.2| =
    |cut_raw D n N s i j p.1 p.2| * V p.2 from mul_comm _ _

end RieszChaos.ProofsB
