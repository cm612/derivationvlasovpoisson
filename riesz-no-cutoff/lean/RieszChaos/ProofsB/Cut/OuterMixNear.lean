module
public import RieszChaos.ProofsB.Cut.OuterMixBalance
public import RieszChaos.ProofsB.Cut.SwcMixSoft
public import RieszChaos.ProofsB.IndDbMeas
public import RieszChaos.ProofsB.IndDSplit

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter
open scoped ENNReal

theorem cut_outer_mix_kin_eq {α b s : ℝ} {f : ℝ → Phase → ℝ}
    (hi : ∀ x : Pos, Integrable (fun w : Phase => rieszKernel α (x-position w)) (vlasovMeasure f s))
    (z w : Phase) :
    rieszKernel α (position z-position w) -
      (∫ y : Phase, rieszKernel α (position z-position y) ∂vlasovMeasure f s) -
      ind_kout α f b s z w = ind_kin α f b s z w := by
  have hm : Measurable (fun y : Phase => ind_Kin α b (position z-position y)) :=
    (indd_Kin_meas α b).comp (measurable_const.sub measurable_fst)
  have hI := (hi (position z)).norm.mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun _ => indd_Kin_norm_le α b _)
  unfold ind_kout ind_kin ind_Kout
  rw [integral_sub (hi (position z)) hI]
  abel

theorem cut_outer_mix_near {α b s d A B : ℝ} {f : ℝ → Phase → ℝ} {N : ℕ}
    [IsProbabilityMeasure (vlasovMeasure f s)] (hn : 1 ≤ N)
    (G : Phase → Phase → Pos →L[ℝ] ℝ) (hG : Measurable (Function.uncurry G))
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hb : 0 < b) (hb1 : b ≤ 1) (hd : d ≤ 2-α)
    (hrow : ∀ z, (∫⁻ w, ENNReal.ofReal ‖G z w‖ ∂vlasovMeasure f s) ≤ ENNReal.ofReal A)
    (hK : ∀ x : Pos, (∫⁻ z : Phase, ENNReal.ofReal ‖ind_Kin α b (x-position z)‖
      ∂vlasovMeasure f s) ≤ ENNReal.ofReal (B*b^(3-α))) :
    let V := midForceTriple (N:=N) G (ind_kin α f b s)
    Integrable V (productLaw f s N) ∧ configL1Norm f s V ≤ 2*(N:ℝ)*A*(B*b^(1+d)) := by
  intro V
  let U (i k : Phase) := ind_Kin α b (position i-position k)
  have hu : Measurable (Function.uncurry U) :=
    (indd_Kin_meas α b).comp (measurable_fst.fst.sub measurable_snd.fst)
  have H (i : Phase) : (∫⁻ k, ENNReal.ofReal ‖U i k‖ ∂vlasovMeasure f s) ≤
      ENNReal.ofReal (B*b^(1+d)) :=
    (hK (position i)).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hb hb1 (by linarith)) hB))
  have hc := (mid_centered_L1_row (μ:=vlasovMeasure f s) U hu _ ENNReal.ofReal_ne_top H).2.1
  have hv := mid_independent_centered_small_sum hn G U hG hu _ _ ENNReal.ofReal_ne_top hrow H
  have hV : (∫⁻ X, ENNReal.ofReal |V X| ∂productLaw f s N) ≤
      ENNReal.ofReal (2*(N:ℝ)*A*(B*b^(1+d))) := hv.trans_eq (by
    rw [ENNReal.ofReal_mul (show 0 ≤ (2:ℝ)*(N:ℝ)*A by positivity),
      ENNReal.ofReal_mul (show 0 ≤ (2:ℝ)*(N:ℝ) by positivity),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_natCast]
    norm_num)
  exact mid_integrable_L1_of_bound V (mid_force_triple_measurable G (ind_kin α f b s) hG hc).aestronglyMeasurable
    (by positivity) hV

end RieszChaos.ProofsB
