module
public import ChaosF.Section5.Proofs.CoefRowEvent

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical

/-- From all-centre weighted rows into the original complement to
full rows on retained receivers. Symmetry pays for the edges to
the removed source labels, without deleting those sources. -/
theorem coef_weighted_rows {N : ℕ} (U : Fin N→Fin N→ℝ)
    (hU : ∀ i j,0 ≤ U i j) (hSym : ∀ i j,U i j=U j i) (hdiag : ∀ i,U i i=0)
    (D₀ : Finset (Fin N)) (K : ℝ) (hK : 0 < K)
    (hrow : ∀ i,∑ j∈D₀ᶜ,U i j ≤ K) :
    ∃ D : Finset (Fin N),D₀⊆D ∧ (D.card:ℝ)≤2*(D₀.card:ℝ) ∧
      (∀ i∉D,∑ j,U i j≤2*K) ∧ (∀ j,∑ i∈Dᶜ,U i j≤K) := by
  classical
  let B := D₀ᶜ.filter (fun i=>K<∑ j∈D₀,U i j)
  let D := D₀∪B
  have hD : D₀⊆D := subset_union_left
  have hS : (∑ i∈D₀ᶜ,∑ j∈D₀,U i j)≤(D₀.card:ℝ)*K := by
    rw [sum_comm]
    calc
      _ = ∑ j∈D₀,∑ i∈D₀ᶜ,U j i := by apply sum_congr rfl; intro j _; apply sum_congr rfl; intro i _; exact hSym i j
      _ ≤ ∑ _j∈D₀,K := sum_le_sum (fun j _=>hrow j)
      _ = _ := by simp
  have hB : (B.card:ℝ)*K≤(D₀.card:ℝ)*K := by
    calc
      _ = ∑ _i∈B,K := by simp
      _ ≤ ∑ i∈B,∑ j∈D₀,U i j := sum_le_sum fun i hi=>(mem_filter.mp hi).2.le
      _ ≤ ∑ i∈D₀ᶜ,∑ j∈D₀,U i j := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _=>sum_nonneg fun j _=>hU i j)
      _ ≤ _ := hS
  have hB' := le_of_mul_le_mul_right hB hK
  refine ⟨D,hD,?_,?_,?_⟩
  · have he : (D.card:ℝ)≤(D₀.card:ℝ)+B.card := by exact_mod_cast card_union_le D₀ B
    linarith
  · intro i hi
    have h0 : i∉D₀ := fun h=>hi (hD h)
    have h1 : (∑ j∈D₀,U i j)≤K := by
      by_contra! h
      exact hi (mem_union_right _ (mem_filter.mpr ⟨mem_compl.mpr h0,h⟩))
    have he := sum_add_sum_compl D₀ (U i)
    linarith only [he,h1,hrow i]
  · intro j
    have hs : Dᶜ⊆D₀ᶜ := compl_subset_compl.mpr hD
    calc
      _ = ∑ i∈Dᶜ,U j i := sum_congr rfl (fun i _=>hSym i j)
      _ ≤ ∑ i∈D₀ᶜ,U j i := sum_le_sum_of_subset_of_nonneg hs (fun i _ _=>hU j i)
      _ ≤ K := hrow j

/-- Reinsert a missing diagonal in an all-centre row without
changing its value. -/
theorem coef_weighted_row_compl {N : ℕ} (D : Finset (Fin N)) (U : Fin N→Fin N→ℝ)
    (hdiag : ∀ i,U i i=0) (K : ℝ)
    (hrow : ∀ i,∑ j∈univ.filter (fun j=>j≠i ∧ j∉D),U i j≤K) :
    ∀ i,∑ j∈Dᶜ,U i j≤K := by
  intro i
  have he : univ.filter (fun j=>j≠i ∧ j∉D)=Dᶜ.erase i := by ext j; simp [and_comm]
  have h := hrow i
  rw [he] at h
  by_cases hi : i∈Dᶜ
  · have he' := sum_erase_add _ (U i) hi
    rw [hdiag,add_zero] at he'
    rwa [he'] at h
  · simpa [erase_eq_of_notMem hi] using h

end ChaosF.Proofs
