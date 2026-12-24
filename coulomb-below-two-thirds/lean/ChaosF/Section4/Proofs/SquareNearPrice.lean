module
public import ChaosF.Section4.Proofs.RatioDwell
public import ChaosF.Section4.Proofs.SquareScales

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

theorem square_dPlus_le_h {N : ℕ} (I : Step N) (hN : 2≤N) (hI : I.Scales) :
    dPlus I.h N≤I.h := by
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  obtain ⟨_,_,hc₀,_⟩ := square_basic_scales I hN hI
  have hh : (N:ℝ)^(-0.3:ℝ)≤I.h := hc₀.trans (min_le_left _ _)
  have hNh : (N:ℝ)^(0.7:ℝ)≤(N:ℝ)*I.h := by
    calc
      _ = (N:ℝ)*(N:ℝ)^(-0.3:ℝ) := by nth_rw 2 [←Real.rpow_one (N:ℝ)]; rw [←Real.rpow_add hn]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hh hn.le
  unfold dPlus
  calc
    _ ≤ ((N:ℝ)^(0.7:ℝ))^(-(1/2:ℝ)) := Real.rpow_le_rpow_of_nonpos (by positivity) hNh (by norm_num)
    _ = (N:ℝ)^(-0.35:ℝ) := by rw [←Real.rpow_mul hn.le]; norm_num
    _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (-0.35:ℝ)≤-0.3)).trans hh

theorem square_near_price_sum {N : ℕ} (I : Step N) (E : Env) {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hN : 2≤N) (hI : I.Scales)
    (back : Bool) (Z : Config N) (S : Finset (Fin N)) (Λ : ℝ) (hΛ : 0≤Λ)
    (hP : I.Prices E back Λ S Z) :
    ∑ i∈S,(∑ j∈(S.erase i).filter (fun j=>I.near E back (Z i) (Z j)),128*I.pb E back (Z i) (Z j))^2≤
      (32768:ℝ)*Λ^2*logScale N^2*I.h := by
  obtain ⟨hh,_,_,_,_⟩ := miss_step_scales I hN hI
  have hL : 1≤logScale N := by obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hL,_⟩ := coarse_scale_bounds N hN; exact hL
  let B := fun i j => I.pb E back (Z i) (Z j)
  let U := fun i j => I.pu E back (Z i) (Z j)
  let J := fun i => (S.erase i).filter (fun j=>I.near E back (Z i) (Z j))
  have hU (i : Fin N) (hi : i∈S) (j : Fin N) (hj : j∈J i) :
      0<U i j ∧ U i j≤2*logScale N^2 := by
    have hr := (ratio_price_min I E hE ht hN back (Z i) (Z j)).2.1
    have hj' := mem_of_mem_erase (mem_filter.mp hj).1
    have hnear := (mem_filter.mp hj).2
    unfold U Step.pu
    refine ⟨(div_pos hr hh).trans_le (le_max_right _ _),max_le ?_ ?_⟩
    · exact (norm_sub_le _ _).trans (by linarith [hP.speed i hi,hP.speed j hj'])
    · have hp : I.pr E back (Z i) (Z j)≤I.h := hnear.trans (square_dPlus_le_h I hN hI)
      have hR : I.pr E back (Z i) (Z j)/I.h≤1 := (div_le_one hh).mpr hp
      nlinarith
  have hrow (i : Fin N) (hi : i∈S) : (∑ j∈J i,128*B i j)^2≤
      32768*Λ*logScale N^2*(∑ j∈J i,B i j^2/U i j) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (J i) (fun _ => (1:ℝ)) (fun j => B i j)
    have hcs' : (∑ j∈J i,B i j)^2≤((J i).card:ℝ)*(∑ j∈J i,B i j^2) := by simpa using hcs
    have h1 : ∑ j∈J i,B i j^2≤2*logScale N^2*(∑ j∈J i,B i j^2/U i j) := by
      rw [mul_sum]
      apply sum_le_sum
      intro j hj
      have hu := hU i hi j hj
      calc
        _ = U i j*(B i j^2/U i j) := by field_simp [hu.1.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_right hu.2 (div_nonneg (sq_nonneg _) hu.1.le)
    calc
      _ = (16384:ℝ)*(∑ j∈J i,B i j)^2 := by rw [←mul_sum,mul_pow]; norm_num
      _ ≤ 16384*((J i).card:ℝ)*(∑ j∈J i,B i j^2) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hcs' (by norm_num)
      _ ≤ 16384*Λ*(2*logScale N^2*(∑ j∈J i,B i j^2/U i j)) := by
        have hc := hP.degree i hi
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hc (by norm_num)
        · exact h1
        · exact sum_nonneg fun _ _=>sq_nonneg _
        · positivity
      _ = _ := by ring
  calc
    _ ≤ ∑ i∈S,32768*Λ*logScale N^2*(∑ j∈J i,B i j^2/U i j) := sum_le_sum hrow
    _ = 32768*Λ*logScale N^2*(∑ i∈S,∑ j∈J i,B i j^2/U i j) := by rw [mul_sum]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hP.sum₁ (show 0≤32768*Λ*logScale N^2 by positivity)
      exact h.trans_eq (by ring)
end ChaosF.Proofs
