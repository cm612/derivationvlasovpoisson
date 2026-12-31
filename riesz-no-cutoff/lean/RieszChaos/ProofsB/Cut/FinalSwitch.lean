module

public import RieszChaos.ProofsB.Cut.AsmMovingSplit
public import RieszChaos.ProofsB.Cut.SwcMixInterval
public import RieszChaos.ProofsB.Cut.SwcPolynomialMoments

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set

theorem cut_final_switch_meas (D : CutTrial) (n : ℕ) {N : ℕ} (hN : 1 ≤ N)
    (s : ℝ) (hs : s ∈ profileTimeInterval D.T) (i j : Fin N) :
    AEStronglyMeasurable (Function.uncurry (cut_asm_switch_jet D n s i j))
      ((volume.restrict (Ioc 0 (signH D.row N))).prod (productLaw (D.F N) s N)) := by
  have hΔ : Measurable (cut_asm_delta D (N := N) s) := by
    apply measurable_pi_iff.mpr
    intro k
    have hfield : Measurable (fun Z : Config N => rieszField D.α D.g s (position (Z k))) :=
      (cut_swc_mix_field_meas D hs).comp (measurable_fst.comp (measurable_pi_apply k))
    exact measurable_const.prodMk ((S10.measurable_newtonAccel N k).sub hfield)
  have hd : Continuous (fderiv ℝ (cutSwitch D.χ D.row i j)) :=
    (cut_moving_switch D hN i j).continuous_fderiv (by norm_num)
  have happly : Continuous (fun p : (Config N →L[ℝ] ℝ) × Config N => p.1 p.2) :=
    isBoundedBilinearMap_apply.continuous
  have hD := happly.measurable.comp (hd.measurable.prodMk hΔ)
  refine ((cut_swc_joint_coeff_meas D n hN s i j).mul
    (hD.comp measurable_snd)).aestronglyMeasurable.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := signH D.row N)))]
    with p hp
  exact congrArg (· * fderiv ℝ (cutSwitch D.χ D.row i j) p.2 (cut_asm_delta D s p.2))
    (cut_swc_joint_coeff_eq D n hN s i j hp.1.le p.2)

theorem cut_final_switch_joint (D : CutTrial) (n : ℕ) {N : ℕ} (hN : 1 ≤ N)
    (s : ℝ) (hs : s ∈ Icc 0 D.T) (i j : Fin N)
    (hX : IntervalIntegrable (fun u => ∫ Z, |cut_asm_switch_jet D n s i j u Z|
      ∂productLaw (D.F N) s N) volume 0 (signH D.row N))
    (hE : ∀ e : Fin N × Bool, ∀ u ∈ Icc 0 (signH D.row N),
      Integrable (cut_swc_edge D n s i j e u) (productLaw (D.F N) s N)) :
    Integrable (Function.uncurry (cut_asm_switch_jet D n s i j))
      ((volume.restrict (Ioc 0 (signH D.row N))).prod (productLaw (D.F N) s N)) := by
  let := D.prob N hN s (profileTimeInterval_subset hs)
  let : IsProbabilityMeasure (productLaw (D.F N) s N) := by rw [productLaw_eq_pi]; infer_instance
  have hm := cut_final_switch_meas D n hN s (profileTimeInterval_subset hs) i j
  apply (integrable_prod_iff hm).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc, hm.prodMk_left] with u hu hm'
    refine (integrable_finsetSum (cut_twoVisitFactors i j)
      (fun e _ => hE e u ⟨hu.1.le,hu.2⟩)).mono' hm' (ae_of_all _ fun Z => ?_)
    change ‖cut_asm_switch_jet D n s i j u Z‖ ≤ _
    rw [Real.norm_eq_abs,cut_asm_switch_jet,abs_mul]
    refine (mul_le_mul_of_nonneg_left (cut_swc_newton_derivative D hN s i j Z)
      (abs_nonneg _)).trans_eq ?_
    rw [Finset.mul_sum]
    rfl
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (signH_pos D.row hN).le] at hX
    simp only [Real.norm_eq_abs]; exact hX

end RieszChaos.ProofsB
