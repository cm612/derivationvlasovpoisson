module
public import ChaosF.Section4.Proofs.FdiffEdges
public import ChaosF.Section4.Proofs.SquareNearPrice

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

/-- The square of the positive price U=h b/r is controlled by the
existing price sum and the uniform launch-speed bound. -/
theorem fdiff_price_square {N : ℕ} (I : Step N) (E : Env) {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hN : 2≤N) (hI : I.Scales) (he : 0<E.ε N)
    (back : Bool) (Z : Config N) (S : Finset (Fin N)) (Λ : ℝ) (hΛ : 0≤Λ)
    (hP : I.Prices E back Λ S Z) :
    fdiffEdgeSum S (fun i j=>I.near E back (Z i) (Z j))
       (fun i j=>(I.h*I.pb E back (Z i) (Z j)/I.pr E back (Z i) (Z j))^2)≤
      2*Λ*logScale N^2*I.h^3/(E.ε N)^2 := by
  have ⟨hh,_,_,_,_⟩ := miss_step_scales I hN hI
  have hL : 1≤logScale N := by obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hL,_⟩ := coarse_scale_bounds N hN; exact hL
  let b := fun i j=>I.pb E back (Z i) (Z j)
  let u := fun i j=>I.pu E back (Z i) (Z j)
  let r := fun i j=>I.pr E back (Z i) (Z j)
  let J := fun i=>(S.erase i).filter (fun j=>I.near E back (Z i) (Z j))
  have hpair (i : Fin N) (hi : i∈S) (j : Fin N) (hj : j∈J i) :
      (I.h*b i j/r i j)^2≤(2*logScale N^2*I.h^2/(E.ε N)^2)*(b i j^2/u i j) := by
    obtain ⟨her,hr,_,_⟩ := ratio_price_min I E hE ht hN back (Z i) (Z j)
    have hu : 0<u i j := (div_pos hr hh).trans_le (le_max_right _ _)
    have hj' := mem_of_mem_erase (mem_filter.mp hj).1
    have hnear := (mem_filter.mp hj).2
    have hu' : u i j≤2*logScale N^2 := by
      unfold u Step.pu
      refine max_le ((norm_sub_le _ _).trans (by linarith [hP.speed i hi,hP.speed j hj'])) ?_
      exact ((div_le_one hh).mpr (hnear.trans (square_dPlus_le_h I hN hI))).trans (by nlinarith)
    calc
      _ = (I.h^2/(r i j)^2)*(u i j*(b i j^2/u i j)) := by field_simp [hr.ne',hu.ne']
      _ ≤ (I.h^2/(E.ε N)^2)*(2*logScale N^2*(b i j^2/u i j)) := by
        apply mul_le_mul
        · exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos he) (pow_le_pow_left₀ he.le her 2)
        · exact mul_le_mul_of_nonneg_right hu' (div_nonneg (sq_nonneg _) hu.le)
        · positivity
        · positivity
      _ = _ := by ring
  unfold fdiffEdgeSum
  calc
    _ ≤ ∑ i∈S,∑ j∈J i,(2*logScale N^2*I.h^2/(E.ε N)^2)*(b i j^2/u i j) := sum_le_sum fun i hi=>sum_le_sum fun j hj=>hpair i hi j hj
    _ = (2*logScale N^2*I.h^2/(E.ε N)^2)*(∑ i∈S,∑ j∈J i,b i j^2/u i j) := by simp_rw [←mul_sum]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hP.sum₁ (by positivity)).trans_eq (by ring)
end ChaosF.Proofs
