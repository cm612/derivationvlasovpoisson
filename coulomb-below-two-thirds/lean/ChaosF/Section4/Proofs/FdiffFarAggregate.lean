module
public import ChaosF.Section4.Proofs.FdiffFarSum
public import ChaosF.Section4.Proofs.FarBSecond

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

/-- A fixed retained list has the required weighted far-row bound from
the contact rows. This is exactly the premise of far_square_rows. -/
theorem fdiff_Bker_row {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N)
    {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (ht : I.InTime E.T)
    (hh : 0<I.h) (hd : 0<I.d) (back : Bool) (S : Finset (Fin N)) (Λ δ : ℝ) (m₁ : ℕ)
    (hl : I.IsContactList E Z δ Λ m₁ S) (i : Fin N) (hi : i∈S) :
    ∑ j∈S.erase i,I.Bker E back I.d (Z (I.from' back) i) (Z (I.from' back) j)≤Λ*(charge N/I.d^3) := by
  obtain ⟨_,hB,_⟩ := far_B_basic I E hE ht hh I.d hd back
  let F := fun u j => squareWeight I (I.ref E Z back) i j u
  have hcont (j : Fin N) : ContinuousOn (fun u=>F u j) (Icc I.a I.b) :=
    square_weight_cont I _ hd (miss_ref_cont I E Z hE ht back) i j
  have heq (j : Fin N) : I.Bker E back I.d (Z (I.from' back) i) (Z (I.from' back) j)=
      (∫ u in I.a..I.b,F u j)/I.h := by
    unfold Step.Bker F squareWeight
    rw [←intervalIntegral.integral_const_mul]
    rw [div_eq_mul_inv (∫ u in I.a..I.b,charge N/max I.d ‖(I.ref E Z back u i).1-(I.ref E Z back u j).1‖^3) I.h,←intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro u _
    change charge N/I.h*(max I.d ‖(I.ref E Z back u i).1-(I.ref E Z back u j).1‖^3)⁻¹ =
      charge N/(max I.d ‖(I.ref E Z back u i).1-(I.ref E Z back u j).1‖)^3*I.h⁻¹
    ring
  calc
    _ ≤ ∑ j∈univ.erase i,I.Bker E back I.d (Z (I.from' back) i) (Z (I.from' back) j) :=
      sum_le_sum_of_subset_of_nonneg (erase_subset_erase _ (subset_univ _)) fun j _ _=>(hB _ _).1
    _ = (∫ u in I.a..I.b,∑ j∈univ.erase i,F u j)/I.h := by
      simp_rw [heq,←sum_div]
      rw [←intervalIntegral.integral_finsetSum (fun j _=>(hcont j).intervalIntegrable_of_Icc ht.order)]
    _ ≤ _ := by
      apply (div_le_iff₀ hh).2
      have h := (hl.rows i hi).2 back
      change (∫ u in I.a..I.b,∑ j∈univ.erase i,F u j)≤Λ*(I.h*charge N/I.d^3) at h
      exact h.trans_eq (by ring)

/-- Far interactions for any further target sublist, with the square
bounds on the fixed retained source list. -/
theorem fdiff_far_aggregate {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N)
    {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (hZ : E.Solution Z) (ht : I.InTime E.T)
    (hN : 2≤N) (hh : 0<I.h) (he : 0<E.ε N) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (C : ℝ) (hC : 0<C) (R : ℝ) (hR : 0<R) (heR : E.ε N≤R/2)
    (hsec : ∀ x y : Pos,R≤‖y‖ → ‖x-y‖≤‖y‖/2 →
      ∀ K∈({E.K N,nearK E χ N} : Set (Pos → Pos)),‖K x-K y‖≤C*‖x-y‖/(max R ‖y‖)^3)
    (back : Bool) (s : Fin N → ℝ) (S₀ S : Finset (Fin N)) (hS : S⊆S₀)
    (hs : ∀ i∈S₀,∀ t∈Icc I.a I.b,‖I.dev E Z back t i‖ ≤ s i)
    (hrel : ∀ i∈S₀,∀ j∈S₀,i≠j → ∀ t∈Icc I.a I.b,
      ‖((Z t i).1-(Z t j).1)-((I.ref E Z back t i).1-(I.ref E Z back t j).1)‖≤
      max (E.ε N) ‖(I.ref E Z back t i).1-(I.ref E Z back t j).1‖/2)
    (K : Pos → Pos) (hK : K∈({E.K N,nearK E χ N} : Set (Pos → Pos))) :
    let B := fun i j=> I.Bker E back R (Z (I.from' back) i) (Z (I.from' back) j)
    ∑ i∈S,∑ j∈(S₀.erase i).filter (fun j=>R<I.pr E back (Z (I.from' back) i) (Z (I.from' back) j)),
      I.fdiff E Z K back i j≤2*C*I.h^2*Real.sqrt (∑ i∈S₀,s i^2)*Real.sqrt (∑ i∈S₀,(∑ j∈S₀.erase i,B i j)^2) := by
  classical
  let B := fun i j=>I.Bker E back R (Z (I.from' back) i) (Z (I.from' back) j)
  obtain ⟨_,hB,hSym⟩ := far_B_basic I E hE ht hh R hR back
  have hs0 (i : Fin N) (hi : i∈S₀) : 0 ≤ s i := (norm_nonneg _).trans (hs i hi I.a ⟨le_rfl,ht.order⟩)
  let W := fun i j=>C*I.h^2*B i j*(s i+s j)
  have hW (i j : Fin N) (hi : i∈S₀) (hj : j∈S₀) : 0≤W i j := by unfold W; exact mul_nonneg (mul_nonneg (by positivity) (hB _ _).1) (add_nonneg (hs0 i hi) (hs0 j hj))
  calc
    _ ≤ ∑ i∈S,∑ j∈(S₀.erase i).filter (fun j=>R<I.pr E back (Z (I.from' back) i) (Z (I.from' back) j)),W i j := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      have hj' := (mem_filter.mp hj).1
      exact fdiff_far_pair I E Z hE hZ ht hN hh he χ hχ C hC R hR heR hsec back s i j (ne_of_mem_erase hj').symm
        (hs i (hS hi)) (hs j (mem_of_mem_erase hj')) (mem_filter.mp hj).2 (hrel i (hS hi) j (mem_of_mem_erase hj') (ne_of_mem_erase hj').symm) K hK
    _ ≤ ∑ i∈S,∑ j∈S₀.erase i,W i j := sum_le_sum fun i hi=>sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j hj _=>hW i j (hS hi) (mem_of_mem_erase hj)
    _ ≤ ∑ i∈S₀,∑ j∈S₀.erase i,W i j := sum_le_sum_of_subset_of_nonneg hS fun i hi _=>sum_nonneg fun j hj=>hW i j hi (mem_of_mem_erase hj)
    _ = C*I.h^2*(∑ i∈S₀,∑ j∈S₀.erase i,B i j*(s i+s j)) := by unfold W; simp_rw [mul_assoc (C*I.h^2),←mul_sum]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (fdiff_far_matrix_sum S₀ B (fun i j=>(hB _ _).1) (fun i j=>hSym _ _) s hs0) (by positivity)).trans_eq (by ring)
end ChaosF.Proofs
