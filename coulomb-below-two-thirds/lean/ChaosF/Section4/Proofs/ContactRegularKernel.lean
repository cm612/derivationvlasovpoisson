module
public import ChaosF.Section4.Proofs.ContactExteriorPosition

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

theorem contact_kernel_comparable (d : ℝ) (hd : 0<d) (x y : Pos)
    (herr : ‖x-y‖≤d/2) : (max d ‖x‖^3)⁻¹≤8*(max d ‖y‖^3)⁻¹ := by
  have hm : max d ‖y‖≤2*max d ‖x‖ := by
    apply max_le
    · linarith [le_max_left d ‖x‖]
    · skip
      have h : ‖y‖≤‖x‖+‖x-y‖ := by
        calc
          _ = ‖x+(y-x)‖ := by congr 1; abel
          _ ≤ ‖x‖+‖y-x‖ := norm_add_le _ _
          _ = _ := by rw [norm_sub_rev]
      linarith [le_max_left d ‖x‖,le_max_right d ‖x‖]
  have hx : 0 < max d ‖x‖ := hd.trans_le (le_max_left _ _)
  have hy : 0 < max d ‖y‖ := hd.trans_le (le_max_left _ _)
  have he := pow_le_pow_left₀ hy.le hm 3
  rw [mul_pow] at he
  rw [inv_eq_one_div,inv_eq_one_div,←mul_div_assoc]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)

theorem contact_regular_square_kernel {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N) {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (hZ : E.Solution Z) (ht : I.InTime E.T) (hh : 0<I.h) (hd : 0<I.d)
    (back : Bool) (i j : Fin N) (hij : i≠j) (δ : ℝ) (hδ : δ≤I.d/8)
    (hi : ∀ u∈Icc I.a I.b,‖(Z u i).1-(I.ref E Z back u i).1‖≤δ)
    (hj : ∀ u∈Icc I.a I.b,‖(Z u j).1-(I.ref E Z back u j).1‖≤δ) :
    squareKernel I E Z back i j≤9*I.Bker E back I.d (Z (I.from' back) i) (Z (I.from' back) j) := by
  have hq : 0≤charge N := by unfold charge; positivity
  have hphys (i : Fin N) : ContinuousOn (fun u=>Z u i) (Icc I.a I.b) := by
    intro u hu
    exact ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin N=>Phase) i).hasFDerivAt.comp_hasDerivAt u (hZ.2 u)).continuousAt.continuousWithinAt
  have href := miss_ref_cont I E Z hE ht back
  have hX := square_weight_cont I Z hd hphys i j
  have hY := square_weight_cont I _ hd href i j
  have hpoint (u : ℝ) (hu : u∈Icc I.a I.b) :
      squareWeight I Z i j u+squareWeight I (I.ref E Z back) i j u≤9*squareWeight I (I.ref E Z back) i j u := by
    have hdiff : ‖((Z u i).1-(Z u j).1)-((I.ref E Z back u i).1-(I.ref E Z back u j).1)‖≤I.d/2 := by
      have he : ((Z u i).1-(Z u j).1)-((I.ref E Z back u i).1-(I.ref E Z back u j).1)=
        ((Z u i).1-(I.ref E Z back u i).1)-((Z u j).1-(I.ref E Z back u j).1) := by abel
      rw [he]
      exact (norm_sub_le _ _).trans (by linarith [hi u hu,hj u hu])
    have h := contact_kernel_comparable I.d hd _ _ hdiff
    unfold squareWeight
    rw [div_eq_mul_inv,div_eq_mul_inv]
    linarith [mul_le_mul_of_nonneg_left h hq]
  unfold squareKernel Step.Bker
  rw [if_neg hij]
  have hI1 : IntervalIntegrable (fun u=>squareWeight I Z i j u+squareWeight I (I.ref E Z back) i j u) volume I.a I.b :=
    (hX.add hY).intervalIntegrable_of_Icc ht.order
  have hI2 : IntervalIntegrable (fun u=>9*squareWeight I (I.ref E Z back) i j u) volume I.a I.b :=
    (hY.const_mul 9).intervalIntegrable_of_Icc ht.order
  have hInt := intervalIntegral.integral_mono_on ht.order hI1 hI2 hpoint
  rw [intervalIntegral.integral_const_mul] at hInt
  refine (div_le_div_of_nonneg_right hInt hh.le).trans_eq ?_
  unfold squareWeight
  simp only [div_eq_mul_inv]
  rw [intervalIntegral.integral_const_mul]
  change 9*(charge N * (∫ x in I.a..I.b,(max I.d ‖(I.ref E Z back x i).1-(I.ref E Z back x j).1‖^3)⁻¹))*I.h⁻¹=9*(charge N*I.h⁻¹*(∫ x in I.a..I.b,(max I.d ‖(I.ref E Z back x i).1-(I.ref E Z back x j).1‖^3)⁻¹))
  ring
end ChaosF.Proofs
