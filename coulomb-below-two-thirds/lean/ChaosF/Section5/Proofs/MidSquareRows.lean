module
public import ChaosF.Section5.Proofs.CoefWeightedRows

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical S5

/-- A bounded symmetric squared envelope can keep every source in
the retained receiving rows, with both row and total-square bounds.
Here the tuple test sees the full original independent array. -/
theorem mid_square_rows {N : ℕ} (F : Phase→Phase→ℝ) (w : Config N)
    (hF : ∀ x y,0≤F x y) (hsym : ∀ x y,F x y=F y x)
    (D₀ : Finset (Fin N)) (K M : ℝ) (hK : 0<K)
    (hrow : ∀ i,∑ j∈univ.filter (fun j=>j≠i ∧ j∉D₀),F (w i) (w j)≤K)
    (n : ℕ) (hTest : FutureTupleBudget coefPairSupport (fun p=>coefPairValue F p w) M n 2) :
    ∃ D : Finset (Fin N),D₀⊆D ∧ (D.card:ℝ)≤2*D₀.card ∧
       (∀ i∉D,∑ j∈univ.erase i,F (w i) (w j)≤2*K) ∧
       (∑ i∈Dᶜ,∑ j∈univ.erase i,F (w i) (w j))≤2*Real.exp 1*M+12*(n:ℝ)*K := by
  let B := fun i j : Fin N=>if i=j then 0 else F (w i) (w j)
  have hB (i j : Fin N) : 0≤B i j := by unfold B; split; exact le_rfl; exact hF _ _
  have hBs (i j : Fin N) : B i j=B j i := by by_cases h : i=j <;> simp [B,h,eq_comm,hsym]
  have hBd (i : Fin N) : B i i=0 := by simp [B]
  have hrB (i : Fin N) : ∑ j∈univ.filter (fun j=>j≠i ∧ j∉D₀),B i j≤K := by
    have he : (∑ j∈univ.filter (fun j=>j≠i ∧ j∉D₀),B i j)=∑ j∈univ.filter (fun j=>j≠i ∧ j∉D₀),F (w i) (w j) := by
      apply sum_congr rfl; intro j hj; simp [B,(mem_filter.mp hj).2.1.symm]
    rw [he]; exact hrow i
  obtain ⟨D,hD,hDc,hout,hin⟩ := coef_weighted_rows B hB hBs hBd D₀ K hK (coef_weighted_row_compl D₀ B hBd K hrB)
  have hrows (i : Fin N) : (∑ j,B i j)=∑ j∈univ.erase i,F (w i) (w j) := by
    rw [←sum_erase_add univ (B i) (mem_univ i),hBd,add_zero]
    exact sum_congr rfl (fun j hj=>by simp [B,(mem_erase.mp hj).1.symm])
  refine ⟨D,hD,hDc,fun i hi=> (hrows i) ▸ hout i hi,?_⟩
  let A := univ.filter (fun p : Fin N×Fin N=>p.1∉D)
  let V := fun p : Fin N×Fin N=>B p.1 p.2
  have hV (p : Fin N×Fin N) : V p=coefPairValue F p w := rfl
  have hInc (i : Fin N) : (∑ p∈univ.filter (fun p : Fin N×Fin N=>p.1∉D ∧ i∈coefPairSupport p),V p)≤3*K := by
    have h1 : (∑ p∈univ.filter (fun p : Fin N×Fin N=>p.1∉D ∧ p.1=i),V p)≤2*K := by
      by_cases hi : i∈D
      · have he : univ.filter (fun p : Fin N×Fin N=>p.1∉D ∧ p.1=i)=∅ := by ext p; simp; aesop
        rw [he,sum_empty]; positivity
      · have he : univ.filter (fun p : Fin N×Fin N=>p.1∉D ∧ p.1=i)=({i}:Finset (Fin N)) ×ˢ (univ:Finset (Fin N)) := by ext p; simp [hi]; aesop
        rw [he,sum_product,sum_singleton]; exact hout i hi
    have h2 : (∑ p∈univ.filter (fun p : Fin N×Fin N=>p.1∉D ∧ p.2=i),V p)≤K := by
      have he : univ.filter (fun p : Fin N×Fin N=>p.1∉D ∧ p.2=i)=Dᶜ ×ˢ ({i}:Finset (Fin N)) := by ext p; simp; aesop
      rw [he,sum_product]; simp only [sum_singleton,V]; exact hin i
    have he : univ.filter (fun p : Fin N×Fin N=>p.1∉D ∧ i∈coefPairSupport p)=
        univ.filter (fun p : Fin N×Fin N=>p.1∉D ∧ p.1=i)∪univ.filter (fun p : Fin N×Fin N=>p.1∉D ∧ p.2=i) := by
      ext p; simp [coefPairSupport,eq_comm]; tauto
    rw [he]
    have hh := sum_union_inter (s₁:=univ.filter (fun p : Fin N×Fin N=>p.1∉D ∧ p.1=i)) (s₂:=univ.filter (fun p : Fin N×Fin N=>p.1∉D ∧ p.2=i)) (f:=V)
    have hz := sum_nonneg (fun p (_:p∈(univ.filter (fun p : Fin N×Fin N=>p.1∉D ∧ p.1=i))∩(univ.filter (fun p : Fin N×Fin N=>p.1∉D ∧ p.2=i)))=>hB p.1 p.2)
    linarith only [hh,hz,h1,h2]
  have htest := future_tuple_budget_subset coefPairSupport (fun p=>coefPairValue F p w) M n 2 hTest A (3*K) (by positivity)
    (fun i=>by simp_rw [←hV]; simpa [A,filter_filter] using hInc i)
  have hsum : (∑ i∈Dᶜ,∑ j∈univ.erase i,F (w i) (w j))=∑ p∈A,coefPairValue F p w := by
    simp_rw [←hrows,←hV]
    have he : A=Dᶜ ×ˢ (univ:Finset (Fin N)) := by ext p; simp [A]
    rw [he,sum_product]
  rw [hsum]
  exact htest.trans_eq (by ring)

end ChaosF.Proofs
