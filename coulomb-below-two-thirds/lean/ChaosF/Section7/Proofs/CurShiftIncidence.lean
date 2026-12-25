module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.Proofs
open Set Classical

/-- Incidence of a two-leaf star. One fine degree and one weighted
row/column bound suffice, including the source column. No bound on
the number of distant source labels is used. -/
theorem cur_star_incidence {V : Type*} [Fintype V] (A B : V→V→ℝ)
    (hA : ∀ i j,0≤A i j) (hB : ∀ i j,0≤B i j) (D E : ℝ) (hD : 0≤D) (hE : 0≤E)
    (haRow : ∀ i,∑ j,A i j≤D) (haCol : ∀ j,∑ i,A i j≤D)
    (hbRow : ∀ i,∑ k,B i k≤E) (hbCol : ∀ k,∑ i,B i k≤E)
    (l : V) :
    ∑ t∈Finset.univ.filter (fun t : V×V×V=>t.1=l ∨ t.2.1=l ∨ t.2.2=l),
      A t.1 t.2.1*B t.1 t.2.2≤3*D*E := by
  let f := fun t : V×V×V=>A t.1 t.2.1*B t.1 t.2.2
  have hf (t : V×V×V) : 0≤f t := mul_nonneg (hA _ _) (hB _ _)
  have hsplit (t : V×V×V) :
      (if t.1=l ∨ t.2.1=l ∨ t.2.2=l then f t else 0)≤
      (if t.1=l then f t else 0)+(if t.2.1=l then f t else 0)+(if t.2.2=l then f t else 0) := by
    by_cases h1 : t.1=l <;> by_cases h2 : t.2.1=l <;> by_cases h3 : t.2.2=l <;>
      simp only [h1,h2,h3,true_or,false_or,or_false,if_true,if_false,zero_add,add_zero] <;> linarith [hf t]
  have h₁ : (∑ t : V×V×V,if t.1=l then f t else 0)≤D*E := by
    rw [Fintype.sum_prod_type]
    have he : (∑ i : V,∑ t : V×V,if i=l then f (i,t) else 0)=∑ j : V,∑ k : V,A l j*B l k := by
      simp_rw [Fintype.sum_prod_type]
      rw [show (∑ i : V,∑ j : V,∑ k : V,if i=l then f (i,j,k) else 0)=
        ∑ i : V,if i=l then ∑ j : V,∑ k : V,f (i,j,k) else 0 by
        apply Finset.sum_congr rfl; intro i _; split_ifs <;> simp]
      simp [f]
    rw [he]
    simp_rw [←Finset.mul_sum]
    rw [←Finset.sum_mul]
    exact mul_le_mul (haRow l) (hbRow l) (Finset.sum_nonneg fun _ _=>hB _ _) hD
  have h₂ : (∑ t : V×V×V,if t.2.1=l then f t else 0)≤D*E := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have he (i : V) : (∑ j : V,∑ k : V,if j=l then f (i,j,k) else 0)=A i l*∑ k,B i k := by
      rw [show (∑ j : V,∑ k : V,if j=l then f (i,j,k) else 0)=
        ∑ j : V,if j=l then ∑ k : V,f (i,j,k) else 0 by
        apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp]
      simp [f,Finset.mul_sum]
    simp_rw [he]
    calc
      _ ≤ ∑ i,A i l*E := Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (hbRow i) (hA _ _)
      _ = (∑ i,A i l)*E := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (haCol l) hE
  have h₃ : (∑ t : V×V×V,if t.2.2=l then f t else 0)≤D*E := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have he (i j : V) : (∑ k : V,if k=l then f (i,j,k) else 0)=A i j*B i l := by simp [f]
    simp_rw [he,←Finset.sum_mul]
    calc
      _ ≤ ∑ i,D*B i l := Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_right (haRow i) (hB _ _)
      _ = D*(∑ i,B i l) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hbCol l) hD
  rw [Finset.sum_filter]
  change (∑ t : V×V×V,if t.1=l ∨ t.2.1=l ∨ t.2.2=l then f t else 0)≤_
  refine (Finset.sum_le_sum fun t _=>hsplit t).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  linarith

end ChaosF.Proofs
