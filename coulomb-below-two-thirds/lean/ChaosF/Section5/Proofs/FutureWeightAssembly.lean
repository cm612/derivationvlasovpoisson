module
public import ChaosF.Section5.Proofs.FutureWeightBound

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical

/-- Separate the constant part of the visit weight from genuine
future hits. Its contribution is bounded by m times the unweighted
sum of errors, because the number of labels is at most N. -/
theorem future_weight_sum {N : ℕ} (hN : 2≤N) (S : Finset (Fin N))
    (W : Fin N→Fin N→ℝ) (E : Fin N→ℝ) (Hit : Fin N→Fin N→Prop)
    (m C : ℝ) (hm : 0≤m) (hC : 0≤C) (hE : ∀ i∈S,0≤E i)
    (hW : ∀ i∈S,∀ j∈S.erase i,W i j≤m/N+(if Hit i j then C else 0)) :
    (∑ i∈S,∑ j∈S.erase i,W i j*E i)≤
      m*(∑ i∈S,E i)+C*(∑ i∈S,∑ j∈(S.erase i).filter (Hit i),E i) := by
  classical
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have h (i : Fin N) (hi : i∈S) :
      (∑ j∈S.erase i,W i j*E i)≤m*E i+C*(∑ j∈(S.erase i).filter (Hit i),E i) := by
    calc
      _ ≤ ∑ j∈S.erase i,(m/N+(if Hit i j then C else 0))*E i := sum_le_sum fun j hj=>mul_le_mul_of_nonneg_right (hW i hi j hj) (hE i hi)
      _ = ((S.erase i).card:ℝ)*(m/N*E i)+C*(∑ j∈(S.erase i).filter (Hit i),E i) := by
        rw [show (∑ j∈S.erase i,(m/N+(if Hit i j then C else 0))*E i)=
          (∑ j∈S.erase i,m/N*E i)+(∑ j∈S.erase i,(if Hit i j then C else 0)*E i) by simp_rw [add_mul,sum_add_distrib]]
        rw [sum_const,nsmul_eq_mul,mul_sum,sum_filter]
        congr 1
        apply sum_congr rfl
        intro j _
        split_ifs <;> ring
      _ ≤ _ := by
        have hc : ((S.erase i).card:ℝ)≤N := by exact_mod_cast ((Finset.card_le_card (subset_univ (S.erase i))).trans_eq (by simp))
        have hx := mul_le_mul_of_nonneg_right hc (show 0≤m/N*E i by positivity [hE i hi])
        have he : (N:ℝ)*(m/N*E i)=m*E i := by field_simp
        rw [he] at hx
        exact add_le_add_left hx _
  exact (sum_le_sum h).trans_eq (by rw [sum_add_distrib,←mul_sum,←mul_sum])

/-- A bounded visit degree converts the missed-source contribution
into the unweighted sum of those missed-source costs. -/
theorem future_visit_miss {N : ℕ} (S : Finset (Fin N)) (Hit : Fin N→Fin N→Prop)
    (J : Fin N→Fin N→ℝ) (D : Fin N→ℝ) (L : ℝ)
    (hD : ∀ i∈S,0≤D i) (hJ : ∀ i j,0≤J i j)
    (hHit : ∀ i∈S,∀ j∈S.erase i,Hit i j → J i j=1)
    (hRow : ∀ i∈S,∑ j∈S.erase i,J i j≤L) :
    (∑ i∈S,∑ j∈(S.erase i).filter (Hit i),D i)≤L*(∑ i∈S,D i) := by
  classical
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hD i hi)
  calc
    _ = ∑ j∈(S.erase i).filter (Hit i),(1:ℝ) := by simp
    _ = ∑ j∈(S.erase i).filter (Hit i),J i j := sum_congr rfl fun j hj=>(hHit i hi j (mem_filter.mp hj).1 (mem_filter.mp hj).2).symm
    _ ≤ ∑ j∈S.erase i,J i j := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _=>hJ i j)
    _ ≤ _ := hRow i hi

/-- The hit-filtered sum of a nonnegative exterior expression is
bounded by the same expression weighted by the larger visit mask. -/
theorem future_visit_matrix {N : ℕ} (S : Finset (Fin N)) (Hit : Fin N→Fin N→Prop)
    (J : Fin N→Fin N→ℝ) (W : Fin N→ℝ)
    (hW : ∀ i∈S,0≤W i) (hJ : ∀ i j,0≤J i j)
    (hHit : ∀ i∈S,∀ j∈S.erase i,Hit i j → J i j=1) :
    (∑ i∈S,∑ j∈(S.erase i).filter (Hit i),W i)≤∑ i∈S,∑ j∈S.erase i,J i j*W i := by
  classical
  apply sum_le_sum
  intro i hi
  calc
    _ = ∑ j∈(S.erase i).filter (Hit i),J i j*W i := by
      apply sum_congr rfl; intro j hj
      rw [hHit i hi j (mem_filter.mp hj).1 (mem_filter.mp hj).2,one_mul]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _=>mul_nonneg (hJ i j) (hW i hi))

/-- A bound on the per-label comparison immediately adds the three
contributions over true visits. -/
theorem future_visit_pointwise_sum {N : ℕ} (S : Finset (Fin N))
    (Hit : Fin N→Fin N→Prop) (E D B R : Fin N→ℝ) (C : ℝ) (hC : 0≤C)
    (h : ∀ i∈S,E i≤C*(D i+B i+R i)) :
    (∑ i∈S,∑ j∈(S.erase i).filter (Hit i),E i)≤
      C*((∑ i∈S,∑ j∈(S.erase i).filter (Hit i),D i)+
        (∑ i∈S,∑ j∈(S.erase i).filter (Hit i),B i)+
        (∑ i∈S,∑ j∈(S.erase i).filter (Hit i),R i)) := by
  classical
  calc
    _ ≤ ∑ i∈S,∑ j∈(S.erase i).filter (Hit i),C*(D i+B i+R i) :=
      sum_le_sum fun i hi=>sum_le_sum fun j _=>h i hi
    _ = _ := by simp_rw [←mul_sum,sum_add_distrib]
end ChaosF.Proofs
