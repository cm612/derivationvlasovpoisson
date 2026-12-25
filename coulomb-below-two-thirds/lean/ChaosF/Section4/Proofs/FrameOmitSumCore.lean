module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical

/-- The signed inner-block term is retained once. Each step has a
nonnegative projection/far/close error bound, and the absolute
non-J work is bounded by the same nonnegative error terms. -/
theorem frame_omit_sum_assembly (n : ℕ) (full kept inner proj far mix reg ab : ℕ→ℝ)
    (Cp Cs : ℝ) (hCp : 0≤Cp) (hCs : 1≤Cs)
    (hproj : ∀ j<n,0≤proj j) (hfar : ∀ j<n,0≤far j)
    (hmix : ∀ j<n,0≤mix j) (hreg : ∀ j<n,0≤reg j)
    (hstep : ∀ j<n,|full j-kept j-inner j|≤Cp*proj j+Cs*(far j+mix j+reg j))
    (habs : ∀ j<n,ab j≤far j+mix j+reg j) :
    |(∑ j∈range n,full j)-∑ j∈range n,kept j|≤
      |∑ j∈range n,inner j|+Cp*(∑ j∈range n,proj j)+
        Cs*((∑ j∈range n,far j)+(∑ j∈range n,mix j)+(∑ j∈range n,reg j)) ∧
    (∑ j∈range n,ab j)≤
      |∑ j∈range n,inner j|+Cp*(∑ j∈range n,proj j)+
        Cs*((∑ j∈range n,far j)+(∑ j∈range n,mix j)+(∑ j∈range n,reg j)) := by
  have hsum : |∑ j∈range n,(full j-kept j-inner j)|≤
      Cp*(∑ j∈range n,proj j)+Cs*((∑ j∈range n,far j)+(∑ j∈range n,mix j)+(∑ j∈range n,reg j)) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ j∈range n,(Cp*proj j+Cs*(far j+mix j+reg j)) := sum_le_sum fun j hj=>hstep j (mem_range.mp hj)
      _ = _ := by simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  have hsum' := hsum
  simp only [sum_sub_distrib] at hsum'
  refine ⟨?_,?_⟩
  · have h := abs_add_le ((∑ j∈range n,full j)-(∑ j∈range n,kept j)-(∑ j∈range n,inner j)) (∑ j∈range n,inner j)
    rw [sub_add_cancel] at h
    linarith only [h,hsum']
  · have h := sum_le_sum (s:=range n) fun j hj=>habs j (mem_range.mp hj)
    simp only [sum_add_distrib] at h
    have hnon : 0≤(∑ j∈range n,far j)+(∑ j∈range n,mix j)+(∑ j∈range n,reg j) := by
      exact add_nonneg (add_nonneg (sum_nonneg fun j hj=>hfar j (mem_range.mp hj))
        (sum_nonneg fun j hj=>hmix j (mem_range.mp hj))) (sum_nonneg fun j hj=>hreg j (mem_range.mp hj))
    have hP := mul_nonneg hCp (sum_nonneg fun j hj=>hproj j (mem_range.mp hj))
    linarith [mul_le_mul_of_nonneg_right hCs hnon,abs_nonneg (∑ j∈range n,inner j)]


end ChaosF.Proofs
