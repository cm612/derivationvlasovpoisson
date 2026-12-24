module
public import ChaosF.Section4.Proofs.FdiffFarPair
public import ChaosF.Section4.Proofs.FarBMean

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

/-- Symmetry converts the two-endpoint weights into one scalar product
of the deviations and the far row sums. -/
theorem fdiff_far_matrix_sum {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (B : ι → ι → ℝ) (hB : ∀ i j,0≤B i j) (hSym : ∀ i j,B i j=B j i)
    (s : ι → ℝ) (hs : ∀ i∈S,0 ≤ s i) :
    ∑ i∈S,∑ j∈S.erase i,B i j*(s i+s j)≤
      2*Real.sqrt (∑ i∈S,s i^2)*Real.sqrt (∑ i∈S,(∑ j∈S.erase i,B i j)^2) := by
  classical
  let M := fun i j => if i=j then 0 else B i j
  have hM (i j : ι) : M i j=M j i := by
    by_cases he : i=j
    · simp [M,he]
    · simp [M,he,Ne.symm he,hSym i j]
  have hrow (i : ι) (hi : i∈S) : ∑ j∈S,M i j=∑ j∈S.erase i,B i j := by
    rw [←sum_erase_add S _ hi]
    simp only [M,ite_true,add_zero]
    apply sum_congr rfl
    intro j hj
    rw [if_neg (ne_of_mem_erase hj).symm]
  have hsum (i : ι) (hi : i∈S) : ∑ j∈S,M i j*(s i+s j)=∑ j∈S.erase i,B i j*(s i+s j) := by
    rw [←sum_erase_add S _ hi]
    simp only [M,ite_true,zero_mul,add_zero]
    apply sum_congr rfl
    intro j hj
    rw [if_neg (ne_of_mem_erase hj).symm]
  have heq : (∑ i∈S,∑ j∈S.erase i,B i j*(s i+s j))=
      2*(∑ i∈S,s i*(∑ j∈S.erase i,B i j)) := by
    calc
      _ = ∑ i∈S,∑ j∈S,M i j*(s i+s j) := sum_congr rfl fun i hi=>(hsum i hi).symm
      _ = (∑ i∈S,∑ j∈S,M i j*s i)+(∑ i∈S,∑ j∈S,M i j*s j) := by simp_rw [mul_add,sum_add_distrib]
      _ = 2*(∑ i∈S,s i*(∑ j∈S,M i j)) := by
        rw [sum_comm (s:=S) (t:=S) (f:=fun i j=>M i j*s j)]
        simp_rw [←sum_mul]
        have hEq (i : ι) : (∑ j∈S,M j i)=(∑ j∈S,M i j) := sum_congr rfl fun j _=>hM j i
        simp_rw [hEq,mul_comm (∑ j∈S,M _ j)]
        ring
      _ = _ := by congr 1; exact sum_congr rfl fun i hi=>by rw [hrow i hi]
  rw [heq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have h0 : 0≤∑ i∈S,s i*(∑ j∈S.erase i,B i j) := sum_nonneg fun i hi=>mul_nonneg (hs i hi) (sum_nonneg fun j _=>hB i j)
  apply (pow_le_pow_iff_left₀ h0 (by positivity) (by norm_num : (2:ℕ)≠0)).mp
  rw [mul_pow,Real.sq_sqrt (sum_nonneg fun i _=>sq_nonneg _),Real.sq_sqrt (sum_nonneg fun i _=>sq_nonneg _)]
  exact Finset.sum_mul_sq_le_sq_mul_sq S s (fun i=>∑ j∈S.erase i,B i j)

end ChaosF.Proofs
