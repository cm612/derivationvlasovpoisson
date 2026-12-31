module

public import RieszChaos.ProofsB.Cut.AsmGateLinear
public import RieszChaos.ProofsB.Cut.AsmLateNorm
public import RieszChaos.ProofsB.Cut.CutSwitchMeas

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory Filter
open scoped BigOperators

set_option maxHeartbeats 500000 in
private theorem cut_asm_gate_error_weight_meas (D : CutTrial) {N : ℕ} (hN : 1 ≤ N)
    (i j : Fin N) :
    Measurable (fun Z : Config N =>
      cutSwitch D.χ D.row i j Z - ∑ e ∈ cut_twoVisitFactors i j, cut_twoVisitC D.χ D.row i j Z e) := by
  have hfac : Measurable (fun p : Phase × Phase => switchC D.χ D.row N p.1 p.2) :=
    (swi_C_contDiff D.hχ D.row hN).continuous.measurable
  have hE (e : Fin N × Bool) : Measurable (fun Z : Config N => cut_twoVisitC D.χ D.row i j Z e) := by
    have hp : Measurable (fun Z : Config N => (Z (cut_twoVisitMark i j e.2),Z e.1)) :=
      (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    have h := hfac.comp hp
    exact h
  exact (cut_meas_switch D.hχ D.row hN i j).sub
    (Finset.measurable_fun_sum (cut_twoVisitFactors i j) (fun e _ => hE e))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 750000 in
/-- The nonlinear gate correction has first norm bounded by m/2 times
the exact E4 cost. -/
theorem cut_asm_gate_error_norm (D : CutTrial) (hf : cut_flow_smooth D) (n : ℕ)
    {N : ℕ} (hN : 1 ≤ N) (ha : cut_moving_symbol D N)
    (s : ℝ) (hs : s ∈ profileTimeInterval D.T) (γ : ℝ → ℝ) (hγ : Continuous γ) :
    let h := signH D.row N
    let m := signm D.row N
    let l := 20*m
    let μ := productLaw (D.F N) s N
    let ν := volume.restrict (Ioc l h)
    let K (i j : Fin N) (u : ℝ) (Z : Config N) :=
      |cut_raw D n N s i j u Z| *
        cut_twoVisitPairs (cut_twoVisitFactors i j) (cut_twoVisitS D.row i j Z)
    l ≤ h →
    (∀ u ∈ Ioc l h, |γ u| ≤ 1) →
    (∀ i j : Fin N, i < j → Integrable (Function.uncurry (K i j)) (ν.prod μ)) →
    Integrable (cut_asm_gate_error D n N s γ) μ ∧
    configL1Norm (D.F N) s (cut_asm_gate_error D n N s γ) ≤
      (m/2)*(((N:ℝ)*m)⁻¹*∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
        ∫ u in l..h, ∫ Z, K i j u Z ∂μ) := by
  intro h m l μ ν K hlh hγ' hK
  let : IsProbabilityMeasure (vlasovMeasure (D.F N) s) := D.prob N hN s hs
  let : IsProbabilityMeasure μ := by unfold μ; rw [productLaw_eq_pi]; infer_instance
  let C (i j : Fin N) (Z : Config N) :=
    cutSwitch D.χ D.row i j Z - ∑ e ∈ cut_twoVisitFactors i j, cut_twoVisitC D.χ D.row i j Z e
  let Q (i j : Fin N) (u : ℝ) (Z : Config N) := γ u*cut_raw D n N s i j u Z*C i j Z
  have hQb (i j : Fin N) (u : ℝ) (hu : u ∈ Ioc l h) (Z : Config N) :
      |Q i j u Z| ≤ K i j u Z / 2 := by
    unfold Q K
    rw [abs_mul,abs_mul]
    have hc := cut_twoVisit_switch D.hχ D.row i j Z
    calc
      _ ≤ (1*|cut_raw D n N s i j u Z|) *
        (cut_twoVisitPairs (cut_twoVisitFactors i j) (cut_twoVisitS D.row i j Z)/2) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_right (hγ' u hu) (abs_nonneg _))
            hc (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hQm (i j : Fin N) : Measurable (Function.uncurry (Q i j)) := by
    have hRaw : Continuous (fun p : ℝ × Config N => cut_raw D n N s i j p.1 p.2) := by
      have hc := (cut_moving_raw_regular D hf n hN ha i j).cont.comp
        ((continuous_const.add continuous_fst).prodMk (continuous_const.prodMk continuous_snd) :
          Continuous (fun p : ℝ × Config N => (s+p.1,(s,p.2))))
      exact hc.congr (fun p => cut_moving_raw_eq D n N i j s p.1 p.2)
    have hC : Measurable (C i j) := cut_asm_gate_error_weight_meas D hN i j
    exact (((hγ.comp continuous_fst).mul hRaw).measurable).mul (hC.comp measurable_snd)
  have hQ (i j : Fin N) (hij : i < j) : Integrable (Function.uncurry (Q i j)) (ν.prod μ) := by
    have hu : ∀ᵐ u ∂ν, u ∈ Ioc l h := ae_restrict_mem measurableSet_Ioc
    refine ((hK i j hij).div_const 2).mono' (hQm i j).aestronglyMeasurable ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := ν) (ν := μ)).tendsto_ae.eventually hu]
      with p hp
    change ‖Q i j p.1 p.2‖ ≤ K i j p.1 p.2 / 2
    rw [Real.norm_eq_abs]
    exact hQb i j p.1 hp p.2
  have hpair (i j : Fin N) (hij : i < j) :
      (∫ u in l..h, ∫ Z, |Q i j u Z| ∂μ) ≤ (∫ u in l..h, ∫ Z, K i j u Z ∂μ)/2 := by
    simp_rw [intervalIntegral.integral_of_le hlh]
    calc
      _ = ∫ p, |Q i j p.1 p.2| ∂(ν.prod μ) := (integral_prod _ (hQ i j hij).abs).symm
      _ ≤ ∫ p, K i j p.1 p.2/2 ∂(ν.prod μ) := by
        have hu : ∀ᵐ u ∂ν, u ∈ Ioc l h := ae_restrict_mem measurableSet_Ioc
        refine integral_mono_ae (hQ i j hij).abs ((hK i j hij).div_const 2) ?_
        filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := ν) (ν := μ)).tendsto_ae.eventually hu]
          with p hp
        exact hQb i j p.1 hp p.2
      _ = _ := by
        rw [integral_div]
        exact congrArg (· / 2) (integral_prod _ (hK i j hij))
  have hm : 0 < m := swi_m_pos D.row hN
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  constructor
  · change Integrable (fun Z => (N:ℝ)⁻¹ *
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), ∫ u in l..h, Q i j u Z) μ
    simp_rw [intervalIntegral.integral_of_le hlh]
    exact (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j hj =>
      (hQ i j (Finset.mem_filter.mp hj).2).integral_prod_right).const_mul _
  refine (cut_asm_late_l1 hlh Q hQ).trans ?_
  calc
    _ ≤ (N:ℝ)⁻¹*∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
        (∫ u in l..h, ∫ Z, K i j u Z ∂μ)/2 := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j hj => hpair i j (Finset.mem_filter.mp hj).2) (by positivity)
    _ = _ := by
      simp_rw [← Finset.sum_div]
      field_simp [hn,hm.ne']

end RieszChaos.ProofsB
