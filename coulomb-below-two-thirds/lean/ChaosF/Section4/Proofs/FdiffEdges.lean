module
public import ChaosF.MathlibImports
public import ChaosF.Section4.StepDefs

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical
set_option backward.isDefEq.respectTransparency false

noncomputable def fdiffEdgeSum {ι : Type*} [DecidableEq ι] (S : Finset ι) (P : ι → ι → Prop)
    (F : ι → ι → ℝ) : ℝ :=
  ∑ i∈S,∑ j∈(S.erase i).filter (P i),F i j

theorem fdiff_edgeSwap {ι : Type*} [DecidableEq ι] (S : Finset ι) (P : ι → ι → Prop)
    (hP : ∀ i j,P i j↔P j i) (F : ι → ι → ℝ) :
    fdiffEdgeSum S P (fun i j=>F j i)=fdiffEdgeSum S P F := by
  classical
  have hform (i : ι) (f : ι → ℝ) :
      ∑ j∈(S.erase i).filter (P i),f j=∑ j∈S,if j≠i∧P i j then f j else 0 := by
    have he : (S.erase i).filter (P i)=S.filter (fun j=>j≠i∧P i j) := by ext j; simp; tauto
    rw [he,sum_filter]
  unfold fdiffEdgeSum
  simp_rw [hform]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  have he : i≠j∧P j i↔j≠i∧P i j := ⟨fun ⟨h,h'⟩=>⟨h.symm,(hP _ _).mp h'⟩,fun ⟨h,h'⟩=>⟨h.symm,(hP _ _).mp h'⟩⟩
  by_cases h : i≠j∧P j i
  · rw [if_pos h,if_pos (he.mp h)]
  · rw [if_neg h,if_neg (fun h' => h (he.mpr h'))]

theorem fdiff_edge_add {ι : Type*} [DecidableEq ι] (S : Finset ι) (P : ι → ι → Prop)
    (F G : ι → ι → ℝ) :
    fdiffEdgeSum S P (fun i j=>F i j+G i j)=fdiffEdgeSum S P F+fdiffEdgeSum S P G := by
  unfold fdiffEdgeSum; simp_rw [sum_add_distrib]

theorem fdiff_edge_mul {ι : Type*} [DecidableEq ι] (S : Finset ι) (P : ι → ι → Prop)
    (C : ℝ) (F : ι → ι → ℝ) :
    fdiffEdgeSum S P (fun i j=>C*F i j)=C*fdiffEdgeSum S P F := by
  unfold fdiffEdgeSum; simp_rw [←mul_sum]

/-- Extend a nonnegative sublist sum to a larger symmetric edge set. -/
theorem fdiff_edge_extend {ι : Type*} [DecidableEq ι] (S T : Finset ι) (P Q : ι → ι → Prop)
    (F : ι → ι → ℝ) (hF : ∀ i j,0≤F i j) (hS : S⊆T)
    (J : ι → Finset ι) (hJ : ∀ i∈S,J i⊆(T.erase i).filter (Q i)) :
    ∑ i∈S,∑ j∈J i,F i j≤fdiffEdgeSum T Q F := by
  classical
  unfold fdiffEdgeSum
  exact (sum_le_sum fun i hi=>sum_le_sum_of_subset_of_nonneg (hJ i hi) fun j _ _=>hF i j).trans
    (sum_le_sum_of_subset_of_nonneg hS fun i _ _=>sum_nonneg fun j _=>hF i j)

theorem fdiff_edge_cs {ι : Type*} [DecidableEq ι] (S : Finset ι) (P : ι → ι → Prop)
    (F G : ι → ι → ℝ) :
    fdiffEdgeSum S P (fun i j=>F i j*G i j)≤
      Real.sqrt (fdiffEdgeSum S P (fun i j=>F i j^2))*Real.sqrt (fdiffEdgeSum S P (fun i j=>G i j^2)) := by
  classical
  let J := (S ×ˢ S).filter (fun p : ι×ι=>p.2≠p.1∧P p.1 p.2)
  have he (H : ι→ι→ℝ) : fdiffEdgeSum S P H=∑ p∈J,H p.1 p.2 := by
    unfold fdiffEdgeSum J
    rw [sum_filter,Finset.sum_product]
    apply sum_congr rfl
    intro i _
    have heq : (S.erase i).filter (P i)=S.filter (fun j=>j≠i∧P i j) := by ext j; simp; tauto
    rw [heq,sum_filter]
  simp_rw [he]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq J (fun p=>F p.1 p.2) (fun p=>G p.1 p.2)
  have hsq : |∑ p∈J,F p.1 p.2*G p.1 p.2|^2≤(∑ p∈J,F p.1 p.2^2)*(∑ p∈J,G p.1 p.2^2) := by simpa only [sq_abs] using hcs
  refine (le_abs_self _).trans ?_
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by norm_num : (2:ℕ)≠0)).mp
  simpa only [mul_pow,Real.sq_sqrt (sum_nonneg fun _ _=>sq_nonneg _)] using hsq

end ChaosF.Proofs
