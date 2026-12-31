module

public import RieszChaos.ProofsB.Cut.FinalTimeWeight
public import RieszChaos.ProofsB.Cut.FinalReference
public import RieszChaos.ProofsB.Cut.FinalWeighted
public import RieszChaos.ProofsB.Cut.FinalSwitch
public import RieszChaos.ProofsB.Cut.PathTrial

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter RieszChaos.Proofs

theorem cut_final_ref_lp (D : CutTrial) {N : ℕ} (hN : 1 ≤ N)
    (s : ℝ) (hs : s ∈ profileTimeInterval D.T) (i j : Fin N)
    (hv : MemLp (fun Z : Config N => ∑ k, ‖velocity (Z k)‖) 2 (productLaw (D.F N) s N)) :
    MemLp (fun Z => fderiv ℝ (cutSwitch D.χ D.row i j) Z (cut_asm_reference D s Z)) 2
      (productLaw (D.F N) s N) := by
  let := D.prob N hN s hs
  let : IsProbabilityMeasure (productLaw (D.F N) s N) := by rw [productLaw_eq_pi]; infer_instance
  have hR : Measurable (cut_asm_reference D (N := N) s) := by
    apply measurable_pi_iff.mpr
    intro k
    exact (measurable_snd.comp (measurable_pi_apply k)).prodMk
      ((cut_swc_mix_field_meas D hs).comp (measurable_fst.comp (measurable_pi_apply k)))
  have hd : Continuous (fderiv ℝ (cutSwitch D.χ D.row i j)) :=
    (cut_moving_switch D hN i j).continuous_fderiv (by norm_num)
  have happly : Continuous (fun p : (Config N →L[ℝ] ℝ) × Config N => p.1 p.2) :=
    isBoundedBilinearMap_apply.continuous
  obtain ⟨K,_,H⟩ := cut_final_reference D (cut_path_trial D) hN s hs i j
  refine (((memLp_const (1:ℝ)).add (hv.const_mul 2)).const_mul K).mono'
    (happly.measurable.comp (hd.measurable.prodMk hR)).aestronglyMeasurable
    (ae_of_all _ fun Z => ?_)
  rw [Real.norm_eq_abs]
  exact H Z

theorem cut_final_visit_joint (D : CutTrial) (n : ℕ) {N : ℕ} (hN : 1 ≤ N)
    (s : ℝ) (hs : s ∈ Icc 0 D.T) (i j : Fin N) (hij : i < j)
    (hv : MemLp (fun Z : Config N => ∑ k, ‖velocity (Z k)‖) 2 (productLaw (D.F N) s N))
    (hi : Integrable (fun Z => (∫ u in (0:ℝ)..signH D.row N, |cut_raw D n N s i j u Z|)^2)
      (productLaw (D.F N) s N)) :
    let π := (volume.restrict (Ioc 0 (signH D.row N))).prod (productLaw (D.F N) s N)
    Integrable (Function.uncurry (cutL D.χ D.row (cut_raw D n N) s i j)) π ∧
    Integrable (Function.uncurry (cut_asm_visit_jet D n s i j)) π := by
  intro π
  have hs' := profileTimeInterval_subset hs
  let := D.prob N hN s hs'
  let : IsProbabilityMeasure (productLaw (D.F N) s N) := by rw [productLaw_eq_pi]; infer_instance
  have hc := cut_symbol_continuous D N hN
  have hm := cut_triple_raw_measurable D n N s hN hc.measurable i j
  have ht := fun Z => cut_triple_raw_continuousOn D n N hN s hs i j hij.ne Z hc
  have hh := (signH_pos D.row hN).le
  have hRaw := cut_final_pair_joint (F := cut_raw D n N s i j) hh hm ht hi
  have hGate := cut_final_gate D hN hRaw i j
  have hRef := cut_final_weighted_joint (F := cut_raw D n N s i j) hh hm ht hi
    (cut_final_ref_lp D hN s hs' i j hv)
  have hη : ContDiff ℝ 1 (cut_asm_eta_smooth D N) :=
    contDiff_const.sub (((contDiff_smoothExtend D.hχ).of_le (by simp)).comp
      (contDiff_id.div_const _))
  constructor
  · refine (hRaw.sub (cut_final_eta_mul D hN hGate)).congr (ae_of_all _ fun p => ?_)
    simp only [Pi.sub_apply,Function.uncurry,cutL,sub_mul,one_mul,mul_assoc]
  · refine ((cut_final_time_mul hGate hη.continuous_deriv_one).sub
      (cut_final_eta_mul D hN hRef)).congr (ae_of_all _ fun p => ?_)
    simp only [Pi.sub_apply,Function.uncurry,cut_asm_visit_jet,sub_mul,mul_assoc]

end RieszChaos.ProofsB
