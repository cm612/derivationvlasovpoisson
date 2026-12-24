module
public import ChaosF.Section4.Proofs.SquareExteriorSecant
public import ChaosF.Section4.Proofs.MissContinuous
public import ChaosF.Section4.Proofs.SquareSchur

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

noncomputable def squareWeight {N : ℕ} (I : Step N) (Z : ℝ → Config N) (i j : Fin N) (u : ℝ) : ℝ :=
  charge N/(max I.d ‖(Z u i).1-(Z u j).1‖)^3

noncomputable def squareKernel {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N) (back : Bool) (i j : Fin N) : ℝ :=
  if i=j then 0 else (∫ u in I.a..I.b,squareWeight I Z i j u+squareWeight I (I.ref E Z back) i j u)/I.h

theorem square_weight_cont {N : ℕ} (I : Step N) (Z : ℝ → Config N) (hd : 0<I.d)
    (hZ : ∀ i,ContinuousOn (fun u=>Z u i) (Icc I.a I.b)) (i j : Fin N) :
    ContinuousOn (squareWeight I Z i j) (Icc I.a I.b) := by
  unfold squareWeight
  exact continuousOn_const.div ((continuousOn_const.sup' ((hZ i).fst.sub (hZ j).fst).norm).pow 3)
    fun u _=>pow_ne_zero _ (ne_of_gt (hd.trans_le (le_max_left _ _)))

theorem square_kernel_nonneg {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N)
    {T : ℝ} (ht : I.InTime T) (hh : 0<I.h) (hd : 0<I.d) (back : Bool) (i j : Fin N) :
    0 ≤ squareKernel I E Z back i j := by
  unfold squareKernel
  split_ifs
  · norm_num
  · apply div_nonneg _ hh.le
    apply intervalIntegral.integral_nonneg ht.order
    intro u _
    unfold squareWeight charge
    positivity

theorem square_kernel_symm {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N)
    (back : Bool) (i j : Fin N) :
    squareKernel I E Z back i j=squareKernel I E Z back j i := by
  unfold squareKernel
  by_cases hij : i=j
  · simp [hij]
  · rw [if_neg hij,if_neg (Ne.symm hij)]
    congr 1
    apply intervalIntegral.integral_congr
    intro u _
    dsimp [squareWeight]
    rw [norm_sub_rev (Z u i).1 (Z u j).1,norm_sub_rev (I.ref E Z back u i).1 (I.ref E Z back u j).1]

theorem square_kernel_row {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N)
    {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (hZ : E.Solution Z) (ht : I.InTime E.T)
    (hh : 0<I.h) (hd : 0<I.d) (back : Bool) (S : Finset (Fin N)) (Λ δ : ℝ) (m₁ : ℕ)
    (hl : I.IsContactList E Z δ Λ m₁ S) (i : Fin N) (hi : i∈S) :
    ∑ j∈S,squareKernel I E Z back i j≤2*Λ*(charge N/I.d^3) := by
  classical
  have hphys (j : Fin N) : ContinuousOn (fun u=>Z u j) (Icc I.a I.b) := by
    intro u hu
    exact ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin N=>Phase) j).hasFDerivAt.comp_hasDerivAt u (hZ.2 u)).continuousAt.continuousWithinAt
  have hcont (j : Fin N) : ContinuousOn (fun u=>squareWeight I Z i j u+squareWeight I (I.ref E Z back) i j u) (Icc I.a I.b) :=
    (square_weight_cont I Z hd hphys i j).add (square_weight_cont I _ hd (miss_ref_cont I E Z hE ht back) i j)
  have h0 : ∑ j∈S,squareKernel I E Z back i j≤∑ j∈univ.erase i,squareKernel I E Z back i j := by
    rw [←sum_erase_add S _ hi]
    have hh₀ : squareKernel I E Z back i i=0 := by simp [squareKernel]
    rw [hh₀,add_zero]
    apply sum_le_sum_of_subset_of_nonneg (erase_subset_erase i (subset_univ _))
    exact fun j _ _=>square_kernel_nonneg I E Z ht hh hd back i j
  refine h0.trans ?_
  have he (j : Fin N) (hj : j∈univ.erase i) : squareKernel I E Z back i j=
      (∫ u in I.a..I.b,squareWeight I Z i j u+squareWeight I (I.ref E Z back) i j u)/I.h := by
    unfold squareKernel; rw [if_neg (ne_of_mem_erase hj).symm]
  rw [sum_congr rfl he,←sum_div,←intervalIntegral.integral_finsetSum (fun j _=>(hcont j).intervalIntegrable_of_Icc ht.order)]
  simp_rw [sum_add_distrib]
  rw [intervalIntegral.integral_add]
  · apply (div_le_iff₀ hh).2
    obtain ⟨hp,hr⟩ := hl.rows i hi
    change (∫ u in I.a..I.b,∑ j∈univ.erase i,squareWeight I Z i j u)≤Λ*(I.h*charge N/I.d^3) at hp
    have hr' : (∫ u in I.a..I.b,∑ j∈univ.erase i,squareWeight I (I.ref E Z back) i j u)≤Λ*(I.h*charge N/I.d^3) := hr back
    exact (add_le_add hp hr').trans_eq (by ring)
  · exact (continuousOn_finsetSum _ fun j _=>square_weight_cont I Z hd hphys i j).intervalIntegrable_of_Icc ht.order
  · exact (continuousOn_finsetSum _ fun j _=>square_weight_cont I _ hd (miss_ref_cont I E Z hE ht back) i j).intervalIntegrable_of_Icc ht.order
end ChaosF.Proofs
