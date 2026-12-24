module
public import ChaosF.Section5.Proofs.FutureActualRows
public import ChaosF.Section5.Proofs.FutureComponentOmit
public import ChaosF.Section5.Proofs.FutureMatrixCS

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset

set_option maxHeartbeats 600000 in
/-- For every frozen source and further target list, the actual
shorter matrix and the masked visit kernel satisfy the requirements
of the adaptive weighted tuple event. -/
theorem future_actual_energy_data {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    {N : ℕ} (I : Step N) (hI : I.InTime E.T) (hh : 0<I.h) (hd : 0<I.d)
    (Z : ℝ→Config N) (back : Bool)
    (δ Λ : ℝ) (hΛ : 0≤Λ) (m₁ : ℕ) (S₀ S O : Finset (Fin N))
    (hS : I.IsContactList E Z δ Λ m₁ S₀) (hO : Disjoint S O)
    (hW : ∀ t∈Icc 0 I.h,I.b-t∈paddedWindow E.T pad)
    (J : Phase→Phase→ℝ) (hJ : ∀ x y,0≤J x y) (hJs : ∀ x y,J x y=J y x) :
    let w := I.ref E Z back I.b
    let J' := futureMasked S (fun i j=>J (w i) (w j))
    let B' := futureMasked S₀ (fun i j=>I.Bker E back I.d (Z (I.from' back) i) (Z (I.from' back) j))
    (∀ i j,0≤J' i j ∧ J' i j≤J (w i) (w j)) ∧
    (∀ i j,0≤B' i j ∧ B' i j≤futureMatrixKernel E I.b I.h I.d (charge N) (w i) (w j)) ∧
    (∀ i,J' i i=0) ∧ (∀ i,B' i i=0) ∧ (∀ i j,J' i j=J' j i) ∧ (∀ i j,B' i j=B' j i) ∧
    (∀ i j,j∈O → J' i j=0) ∧ ∀ i,∑ j,B' i j≤Λ*(charge N/I.d^3) := by
  intro w J' B'
  have hq : 0≤charge N := by unfold charge; positivity
  have hBn (i j : Fin N) := future_actual_matrix hE I hI hh hd back (Z (I.from' back) i) (Z (I.from' back) j) hW
  have hBs := (future_actual_row_matrix_facts I hI hh hd back).2
  have hJrow (i : Fin N) (hi : i∈S) : ∑ j∈S.erase i,J (w i) (w j)≤∑ k : Fin N,∑ l : Fin N,J (w k) (w l) := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _=>hJ _ _)).trans ?_
    exact single_le_sum (f:=fun k=>∑ l : Fin N,J (w k) (w l)) (fun k _=>sum_nonneg fun l _=>hJ _ _) (mem_univ i)
  obtain ⟨_,hJsy,_⟩ := future_masked_facts S (fun i j=>J (w i) (w j)) (fun i j=>hJ _ _) (fun i j=>hJs _ _)
    (∑ k : Fin N,∑ l : Fin N,J (w k) (w l)) (sum_nonneg fun _ _=>sum_nonneg fun _ _=>hJ _ _) hJrow
  obtain ⟨_,hBsy,hBrow⟩ := future_masked_facts S₀ (fun i j=>I.Bker E back I.d (Z (I.from' back) i) (Z (I.from' back) j))
    (fun i j=>(hBn i j).1) (fun i j=>hBs _ _) (Λ*(charge N/I.d^3)) (by positivity)
    (future_actual_rows hE I hI hh hd Z back δ Λ m₁ S₀ hS)
  refine ⟨?_,?_,?_,?_,hJsy,hBsy,?_,hBrow⟩
  · intro i j
    unfold J' futureMasked
    split
    · exact ⟨hJ _ _,le_rfl⟩
    · exact ⟨le_rfl,hJ _ _⟩
  · intro i j
    unfold B' futureMasked
    split
    · exact hBn i j
    · exact ⟨le_rfl,(hBn i j).1.trans (hBn i j).2⟩
  · intro i; simp [J',futureMasked]
  · intro i; simp [B',futureMasked]
  · intro i j hj; have hjS : j∉S := fun h=>Finset.disjoint_left.mp hO h hj; simp [J',futureMasked,hjS]
end ChaosF.Proofs
