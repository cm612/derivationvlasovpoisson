module
public import ChaosF.Section4.Proofs.FdiffEdges

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical
set_option backward.isDefEq.respectTransparency false

/-- With a degree bound, the price square pairs against any row
envelope in the Euclidean norm. -/
theorem fdiff_edge_weight_cs {ι : Type*} [DecidableEq ι] (S : Finset ι) (P : ι → ι → Prop)
    (U : ι → ι → ℝ) (R : ι → ℝ) (Λ : ℝ) (hΛ : 0≤Λ)
    (hdegree : ∀ i∈S,(((S.erase i).filter (P i)).card:ℝ)≤Λ) :
    fdiffEdgeSum S P (fun i j=>U i j*R i)≤
      Real.sqrt (fdiffEdgeSum S P (fun i j=>U i j^2))*Real.sqrt (Λ*(∑ i∈S,R i^2)) := by
  have h := fdiff_edge_cs S P U (fun i _=>R i)
  refine h.trans ?_
  apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
  unfold fdiffEdgeSum
  calc
    _ = ∑ i∈S,(((S.erase i).filter (P i)).card:ℝ)*R i^2 := by simp
    _ ≤ ∑ i∈S,Λ*R i^2 := sum_le_sum fun i hi=>mul_le_mul_of_nonneg_right (hdegree i hi) (sq_nonneg _)
    _ = _ := by rw [mul_sum]

/-- An incident-edge price sum with a pointwise maximum and a degree
bound costs only the omitted-force sum over the incident vertices. -/
theorem fdiff_edge_miss {ι : Type*} [DecidableEq ι] (S V : Finset ι) (P : ι → ι → Prop)
    (U : ι → ι → ℝ) (M : ι → ℝ) (Λ Ω : ℝ) (hΛ : 0≤Λ) (hΩ : 0≤Ω)
    (hM : ∀ i,0≤M i)
    (hdegree : ∀ i∈S,(((S.erase i).filter (P i)).card:ℝ)≤Λ)
    (hU : ∀ i∈S,∀ j∈(S.erase i).filter (P i),U i j≤Ω)
    (hV : ∀ i∈S,∀ j∈(S.erase i).filter (P i),i∈V) :
    fdiffEdgeSum S P (fun i j=>U i j*M i)≤Ω*Λ*(∑ i∈V,M i) := by
  classical
  unfold fdiffEdgeSum
  have he (i : ι) (hi : i∈S) : (∑ j∈(S.erase i).filter (P i),U i j*M i)≤
      if i∈V then Ω*Λ*M i else 0 := by
    by_cases hiv : i∈V
    · rw [if_pos hiv]
      calc
        _ ≤ ∑ j∈(S.erase i).filter (P i),Ω*M i := sum_le_sum fun j hj=>mul_le_mul_of_nonneg_right (hU i hi j hj) (hM i)
        _ = (((S.erase i).filter (P i)).card:ℝ)*Ω*M i := by simp [mul_assoc]
        _ ≤ _ := by calc
          _ ≤ Λ*Ω*M i := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hdegree i hi) hΩ) (hM i)
          _ = _ := by ring
    · rw [if_neg hiv]
      have hzero : (S.erase i).filter (P i)=∅ := eq_empty_iff_forall_notMem.mpr fun j hj=>hiv (hV i hi j hj)
      simp [hzero]
  refine (sum_le_sum he).trans ?_
  rw [←sum_filter]
  have hsub : S.filter (fun i=>i∈V)⊆V := fun i hi=>(mem_filter.mp hi).2
  calc
    _ ≤ ∑ i∈V,Ω*Λ*M i := sum_le_sum_of_subset_of_nonneg hsub fun i _ _=>mul_nonneg (mul_nonneg hΩ hΛ) (hM i)
    _ = _ := by rw [mul_sum]
end ChaosF.Proofs
