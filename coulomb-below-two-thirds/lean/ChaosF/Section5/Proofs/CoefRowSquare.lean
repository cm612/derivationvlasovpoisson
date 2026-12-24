module
public import ChaosF.Section5.Proofs.CoefTripleBudget

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical

/-- For a nonnegative matrix with an adaptive retained set, the
sum of squared rows is exactly a directed triple sum. The three
possible incidences cost at most K² each. -/
theorem coef_triple_incidence {N : ℕ} (U : Fin N→Fin N→ℝ)
    (hU : ∀ i j,0 ≤ U i j) (D : Finset (Fin N)) (K : ℝ) (hK : 0 ≤ K)
    (hout : ∀ i∉D,∑ j,U i j≤K) (hin : ∀ j,∑ i∈Dᶜ,U i j≤K) :
    let A := univ.filter (fun p : Fin N×Fin N×Fin N=>p.1∉D)
    let V := fun p : Fin N×Fin N×Fin N=>U p.1 p.2.1*U p.1 p.2.2
    (∑ p∈A,V p) = ∑ i∈Dᶜ,(∑ j,U i j)^2 ∧
      ∀ l,∑ p∈A.filter (fun p=>l∈coefTripleSupport p),V p≤3*K^2 := by
  classical
  intro A V
  have hA : A=Dᶜ ×ˢ (univ : Finset (Fin N×Fin N)) := by
    ext p
    simp [A,Finset.mem_compl]
  have hsum : (∑ p∈A,V p)=∑ i∈Dᶜ,(∑ j,U i j)^2 := by
    rw [hA,Finset.sum_product]
    apply sum_congr rfl
    intro i _
    rw [Fintype.sum_prod_type,pow_two,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [sum_mul]
    apply sum_congr rfl
    intro k _
    exact mul_comm _ _
  refine ⟨hsum,?_⟩
  intro l
  let A₁ := A.filter (fun p=>p.1=l)
  let A₂ := A.filter (fun p=>p.2.1=l)
  let A₃ := A.filter (fun p=>p.2.2=l)
  have hsub : A.filter (fun p=>l∈coefTripleSupport p)⊆A₁∪A₂∪A₃ := by
    intro p hp
    have he : l=p.1 ∨ l=p.2.1 ∨ l=p.2.2 := by simpa [coefTripleSupport] using (mem_filter.mp hp).2
    have ha := (mem_filter.mp hp).1
    rcases he with e|e|e
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ha,e.symm⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ha,e.symm⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨ha,e.symm⟩)
  have h₁ : (∑ p∈A₁,V p)≤K^2 := by
    by_cases hl : l∈D
    · have he : A₁=∅ := by ext p; simp [A₁,A]; intro hp he; exact hp (he.symm ▸ hl)
      rw [he,sum_empty]; positivity
    · have he : A₁=({l} : Finset (Fin N)) ×ˢ (univ : Finset (Fin N×Fin N)) := by ext p; simp only [A₁,A,mem_filter,Finset.mem_univ,true_and,Finset.mem_product,Finset.mem_singleton,and_true]; exact ⟨And.right,fun h=>⟨h.symm ▸ hl,h⟩⟩
      rw [he,Finset.sum_product,sum_singleton,Fintype.sum_prod_type]
      change (∑ j,∑ k,U l j*U l k)≤_
      simp_rw [←mul_sum]
      rw [←sum_mul,←pow_two]
      exact pow_le_pow_left₀ (sum_nonneg fun j _=>hU l j) (hout l hl) 2
  have h₂ : (∑ p∈A₂,V p)≤K^2 := by
    have he : A₂=Dᶜ ×ˢ (({l} : Finset (Fin N)) ×ˢ (univ : Finset (Fin N))) := by ext p; simp only [A₂,A,mem_filter,Finset.mem_univ,true_and,Finset.mem_product,Finset.mem_compl,Finset.mem_singleton,and_true]
    rw [he,Finset.sum_product]
    change (∑ i∈Dᶜ,∑ p∈({l} : Finset (Fin N)) ×ˢ (univ : Finset (Fin N)),U i p.1*U i p.2)≤_
    simp_rw [Finset.sum_product,sum_singleton,←mul_sum]
    calc
      _ ≤ ∑ i∈Dᶜ,U i l*K := sum_le_sum fun i hi=>mul_le_mul_of_nonneg_left (hout i (Finset.mem_compl.mp hi)) (hU _ _)
      _ = (∑ i∈Dᶜ,U i l)*K := by rw [sum_mul]
      _ ≤ K^2 := (mul_le_mul_of_nonneg_right (hin l) hK).trans_eq (by ring)
  have h₃ : (∑ p∈A₃,V p)≤K^2 := by
    have he : A₃=Dᶜ ×ˢ ((univ : Finset (Fin N)) ×ˢ {l}) := by ext p; simp only [A₃,A,mem_filter,Finset.mem_univ,true_and,Finset.mem_product,Finset.mem_compl,Finset.mem_singleton,and_true]
    rw [he,Finset.sum_product]
    change (∑ i∈Dᶜ,∑ p∈(univ : Finset (Fin N)) ×ˢ {l},U i p.1*U i p.2)≤_
    simp_rw [Finset.sum_product,sum_singleton,←sum_mul]
    calc
      _ ≤ ∑ i∈Dᶜ,K*U i l := sum_le_sum fun i hi=>mul_le_mul_of_nonneg_right (hout i (Finset.mem_compl.mp hi)) (hU _ _)
      _ = K*(∑ i∈Dᶜ,U i l) := by rw [mul_sum]
      _ ≤ K^2 := (mul_le_mul_of_nonneg_left (hin l) hK).trans_eq (by ring)
  have hv (p : Fin N×Fin N×Fin N) : 0 ≤ V p := mul_nonneg (hU _ _) (hU _ _)
  have hUnion (X Y : Finset (Fin N×Fin N×Fin N)) : ∑ p∈X∪Y,V p ≤ (∑ p∈X,V p)+∑ p∈Y,V p := by
    have he := sum_union_inter (s₁:=X) (s₂:=Y) (f:=V)
    linarith [sum_nonneg (s:=X∩Y) (f:=V) (fun p _=>hv p)]
  calc
    _ ≤ ∑ p∈A₁∪A₂∪A₃,V p := sum_le_sum_of_subset_of_nonneg hsub (fun p _ _=>hv p)
    _ ≤ (∑ p∈A₁∪A₂,V p)+∑ p∈A₃,V p := hUnion _ _
    _ ≤ (∑ p∈A₁,V p)+(∑ p∈A₂,V p)+∑ p∈A₃,V p :=
      add_le_add_left (hUnion _ _) _
    _ ≤ _ := by linarith only [h₁,h₂,h₃]

end ChaosF.Proofs
