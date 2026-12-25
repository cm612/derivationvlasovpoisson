module
public import ChaosF.Section4.Proofs.FarBSecond

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory
set_option backward.isDefEq.respectTransparency false

theorem far_B_mono {N : ℕ} (I : Step N) (E : Env) {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hh : 0<I.h)
    (R S : ℝ) (hR : 0<R) (hRS : R≤S) (back : Bool) (z z' : Phase) :
    I.Bker E back S z z'≤I.Bker E back R z z' := by
  let F := fun r v => (max r ‖(I.path E back v z).1-(I.path E back v z').1‖^3)⁻¹
  have hc (r : ℝ) (hr : 0<r) : ContinuousOn (F r) (Icc I.a I.b) :=
    ((continuousOn_const.sup' ((ratio_path_cont I E hE ht back z).fst.sub (ratio_path_cont I E hE ht back z').fst).norm).pow 3).inv₀
      (fun v _ => pow_ne_zero _ (hr.trans_le (le_max_left _ _)).ne')
  unfold Step.Bker
  apply mul_le_mul_of_nonneg_left _ (by unfold charge; positivity)
  apply intervalIntegral.integral_mono_on ht.order ((hc S (hR.trans_le hRS)).intervalIntegrable_of_Icc ht.order)
    ((hc R hR).intervalIntegrable_of_Icc ht.order)
  intro v hv
  apply inv_anti₀ (by positivity)
  gcongr

theorem far_square_scales {N : ℕ} (I : Step N) (hN : 2≤N) (hI : I.Inner) :
    let R := dPlus I.h N
    0<R ∧ R≤1 ∧ I.d≤R ∧ I.h*R^2=charge N ∧
      likelihoodScale N*(charge N/I.d^3)^2≤(N:ℝ) := by
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hs : I.Scales := Or.inl hI
  obtain ⟨hh,_,hd,_,_⟩ := miss_step_scales I hN hs
  have hNh : 0<(N:ℝ)*I.h := by positivity
  have hNh1 : 1≤(N:ℝ)*I.h := by
    rw [hI.1,scH,powScale]
    nth_rw 1 [←Real.rpow_one (N:ℝ)]
    rw [←Real.rpow_add hn]
    exact Real.one_le_rpow hn1 (by norm_num [eta])
  refine ⟨Real.rpow_pos_of_pos hNh _,Real.rpow_le_one_of_one_le_of_nonpos hNh1 (by norm_num),
    ratio_d_le_near I hN hs,?_,?_⟩
  · unfold dPlus
    rw [←Real.rpow_mul_natCast hNh.le]
    norm_num
    rw [Real.rpow_neg_one]
    unfold charge
    field_simp
  · rw [hI.2,scd,powScale,←Real.rpow_mul_natCast hn.le]
    unfold likelihoodScale charge
    rw [←Real.rpow_neg_one,←Real.rpow_sub hn,←Real.rpow_mul_natCast hn.le,←Real.rpow_add hn]
    nth_rw 2 [←Real.rpow_one (N:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
end ChaosF.Proofs
