module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical

/-- A frozen array is not recomputed when its output list is restricted.
Row and column bounds therefore pay only the number of removed labels. -/
theorem frame_fine_pair_restrict {κ : Type*} [DecidableEq κ] (S T : Finset κ) (hT : T⊆S)
    (w : κ→κ→ℝ) (B : ℝ) (hB : 0≤B)
    (hrow : ∀ i∈S,∑ j∈S,|w i j|≤B)
    (hcol : ∀ j∈S,∑ i∈S,|w i j|≤B) :
    |(∑ i∈S,∑ j∈S,w i j)-(∑ i∈T,∑ j∈T,w i j)|≤2*B*((S\T).card:ℝ) := by
  let D := S\T
  have hd : D ∪ T=S := sdiff_union_of_subset hT
  have hdis : Disjoint D T := Finset.disjoint_left.mpr (fun i hi ht=>(mem_sdiff.mp hi).2 ht)
  have hEq : (∑ i∈S,∑ j∈S,w i j)-(∑ i∈T,∑ j∈T,w i j)=
      (∑ i∈D,∑ j∈S,w i j)+(∑ j∈D,∑ i∈T,w i j) := by
    have h₁ : ∑ i∈S,∑ j∈S,w i j=(∑ i∈D,∑ j∈S,w i j)+(∑ i∈T,∑ j∈S,w i j) := by
      calc
        _ = ∑ i∈D∪T,∑ j∈S,w i j := by rw [hd]
        _ = _ := sum_union hdis
    rw [h₁]
    have h₂ : ∑ i∈T,∑ j∈S,w i j=(∑ i∈T,∑ j∈D,w i j)+(∑ i∈T,∑ j∈T,w i j) := by
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      rw [←hd,sum_union hdis]
    rw [h₂,sum_comm (s:=T) (t:=D)]
    ring
  rw [hEq]
  have h₁ : |∑ i∈D,∑ j∈S,w i j|≤(D.card:ℝ)*B := by
    calc
      _ ≤ ∑ i∈D,|∑ j∈S,w i j| := by simpa only [←Real.norm_eq_abs] using norm_sum_le _ _
      _ ≤ ∑ i∈D,B := sum_le_sum fun i hi=>
        (by simpa only [←Real.norm_eq_abs] using norm_sum_le S (fun j=>w i j) : |∑ j∈S,w i j|≤∑ j∈S,|w i j|).trans (hrow i (mem_sdiff.mp hi).1)
      _ = _ := by simp [nsmul_eq_mul]
  have h₂ : |∑ j∈D,∑ i∈T,w i j|≤(D.card:ℝ)*B := by
    calc
      _ ≤ ∑ j∈D,|∑ i∈T,w i j| := by simpa only [←Real.norm_eq_abs] using norm_sum_le _ _
      _ ≤ ∑ j∈D,B := by
        apply sum_le_sum
        intro j hj
        have h : |∑ i∈T,w i j|≤∑ i∈T,|w i j| := by simpa only [←Real.norm_eq_abs] using norm_sum_le T (fun i=>w i j)
        exact h.trans ((sum_le_sum_of_subset_of_nonneg hT (fun i _ _=>abs_nonneg _)).trans (hcol j (mem_sdiff.mp hj).1))
      _ = _ := by simp [nsmul_eq_mul]
  exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by unfold D; ring))

/-- A bounded component containing the support of a row gives the
uniform row bound, even when the target list is adaptive. -/
theorem frame_fine_row_cap {κ : Type*} [DecidableEq κ] (S A : Finset κ) (w : κ→ℝ) (B : ℝ)
    (hB : 0≤B) (m : ℕ) (hA : A.card≤m)
    (hcap : ∀ j∈S,|w j|≤B) (hsupp : ∀ j∈S,w j≠0→j∈A) :
    ∑ j∈S,|w j|≤(m:ℝ)*B := by
  have he : ∑ j∈S,|w j|=∑ j∈S∩A,|w j| := by
    symm
    apply sum_subset inter_subset_left
    intro j hj hnot
    have hz : w j=0 := by by_contra hn; exact hnot (mem_inter.mpr ⟨hj,hsupp j hj hn⟩)
    simp [hz]
  rw [he]
  calc
    _ ≤ ∑ j∈S∩A,B := sum_le_sum fun j hj=>hcap j (mem_inter.mp hj).1
    _ = ((S∩A).card:ℝ)*B := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_le_card inter_subset_right).trans hA) hB

end ChaosF.Proofs
