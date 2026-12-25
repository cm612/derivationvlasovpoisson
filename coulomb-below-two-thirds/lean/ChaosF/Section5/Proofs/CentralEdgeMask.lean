module
public import ChaosF.Section5.Proofs.CentralEdgeZ

@[expose] public section
namespace ChaosF.Proofs
open Set Classical Finset ChaosF.S5

noncomputable def centralEdgeDegreeMask {N : ℕ} (a : Fin N→Fin N→Phase) (tc : ℝ) (S : Finset (Fin N)) (i k : Fin N) : ℝ :=
  if i∈S ∧ k∈edges a tc i then 1 else 0

noncomputable def centralDMask {N : ℕ} (a : Fin N→Fin N→Phase) (ell tc : ℝ) (S : Finset (Fin N)) (i k : Fin N) : ℝ :=
  if i∈S then ballVisitEdge a ell tc i k else 0

noncomputable def centralZMask {N : ℕ} (a : Fin N→Fin N→Phase) (ell tc : ℝ) (S : Finset (Fin N)) (i k : Fin N) : ℝ :=
  if i∈S then centralEdgeZ a ell tc i k else 0

/-- Incoming and outgoing incidence bounds are on the original
source labels. Symmetrising a receiving mask imposes no deletion on
the third or fourth label. -/
theorem central_edge_mask_rows {N : ℕ} (a : Fin N→Fin N→Phase) (ell tc : ℝ) (S : Finset (Fin N))
    {L : ℝ} (hL : 0≤L)
    (hrow : ∀ i∈S,((edges a tc i).card:ℝ)≤L)
    (hcol : ∀ k,((S.filter (fun i=>k∈edges a tc i)).card:ℝ)≤L) :
    let D := centralDMask a ell tc S
    let Z := centralZMask a ell tc S
    let B := centralEdgeDegreeMask a tc S
    let R := fun i k=>B i k+B k i
    (∀ i k,0≤D i k ∧ D i k≤B i k) ∧ (∀ i k,0≤Z i k ∧ Z i k≤B i k) ∧
    (∀ i k,B i k≤1) ∧ (∀ i,D i i=0) ∧ (∀ i,Z i i=0) ∧
    (∀ i,∑ k,B i k≤L) ∧ (∀ k,∑ i,B i k≤L) ∧
    (∀ i k,0≤R i k ∧ D i k≤R i k ∧ Z i k≤R i k) ∧
    (∀ i k,R i k=R k i) ∧ (∀ i,∑ k,R i k≤2*L) := by
  intro D Z B R
  have hBn (i k : Fin N) : 0≤B i k ∧ B i k≤1 := by unfold B centralEdgeDegreeMask; split <;> norm_num
  have hD (i k : Fin N) : 0≤D i k ∧ D i k≤B i k := by
    by_cases hi : i∈S <;> by_cases hk : k∈edges a tc i <;>
      simp [D,B,centralDMask,ballVisitEdge,centralEdgeDegreeMask,hi,hk,edgeD] <;> positivity
  have hZ (i k : Fin N) : 0≤Z i k ∧ Z i k≤B i k := by
    by_cases hi : i∈S <;> by_cases hk : k∈edges a tc i <;>
      simp [Z,B,centralZMask,centralEdgeZ,centralEdgeDegreeMask,hi,hk,edgeD] <;> positivity
  have hBrow (i : Fin N) : ∑ k,B i k≤L := by
    by_cases hi : i∈S
    · have he : (∑ k,B i k)=((edges a tc i).card:ℝ) := by
        unfold B centralEdgeDegreeMask
        simp only [hi,true_and]
        rw [←sum_filter]
        simp
      rw [he]
      exact hrow i hi
    · simp [B,centralEdgeDegreeMask,hi,hL]
  have hBcol (k : Fin N) : ∑ i,B i k≤L := by
    have he : (∑ i,B i k)=((S.filter (fun i=>k∈edges a tc i)).card:ℝ) := by
      unfold B centralEdgeDegreeMask
      rw [←sum_filter]
      have he' : (univ.filter (fun i=>i∈S ∧ k∈edges a tc i))=S.filter (fun i=>k∈edges a tc i) := by ext i; simp
      rw [he']
      simp
    rw [he]
    exact hcol k
  refine ⟨hD,hZ,fun i k=>(hBn i k).2,?_,?_,hBrow,hBcol,?_,?_,?_⟩
  · intro i; simp [D,centralDMask,ballVisitEdge,edges]
  · intro i; simp [Z,centralZMask,centralEdgeZ,edges]
  · intro i k
    exact ⟨add_nonneg (hBn i k).1 (hBn k i).1,(hD i k).2.trans (le_add_of_nonneg_right (hBn k i).1),
      (hZ i k).2.trans (le_add_of_nonneg_right (hBn k i).1)⟩
  · intro i k; dsimp [R]; ring
  · intro i; unfold R; rw [sum_add_distrib]; linarith [hBrow i,hBcol i]

set_option maxHeartbeats 650000 in
/-- Actual edges imply the shared-source near restriction by the
triangle inequality, with no restriction on the source mark itself. -/
theorem central_edge_mask_near {N : ℕ} (w : Config N) (a : Fin N→Fin N→Phase) (ell tc H : ℝ)
    (hH : 0≤H) (S : Finset (Fin N))
    (hpos : ∀ i∈S,∀ k∈edges a tc i,‖(w i).1-(w k).1‖≤H) :
    ∀ i j,¬‖(w i).1-(w j).1‖≤2*H →
      centralZMask a ell tc S j i=0 ∧ centralZMask a ell tc S i j=0 ∧
        ∀ k,centralDMask a ell tc S i k*centralZMask a ell tc S j k=0 := by
  intro i j hne
  have hne' : ¬‖(w j).1-(w i).1‖≤H := by
    intro hh
    rw [norm_sub_rev] at hh
    exact hne (hh.trans (by linarith))
  have hne'' : ¬‖(w i).1-(w j).1‖≤H := fun hh=>hne (hh.trans (by linarith))
  refine ⟨?_,?_,?_⟩
  · by_cases hj : j∈S <;> by_cases hk : i∈edges a tc j
    · exact (hne' (hpos j hj i hk)).elim
    · simp [centralZMask,centralEdgeZ,hj,hk]
    · simp [centralZMask,hj]
    · simp [centralZMask,hj]
  · by_cases hi : i∈S <;> by_cases hk : j∈edges a tc i
    · exact (hne'' (hpos i hi j hk)).elim
    · simp [centralZMask,centralEdgeZ,hi,hk]
    · simp [centralZMask,hi]
    · simp [centralZMask,hi]
  · intro k
    by_cases hi : i∈S <;> by_cases hj : j∈S <;> by_cases hik : k∈edges a tc i <;> by_cases hjk : k∈edges a tc j
    · exact (hne ((norm_sub_le_norm_sub_add_norm_sub (w i).1 (w k).1 (w j).1).trans (by
        rw [norm_sub_rev ((w k).1) ((w j).1)]; linarith [hpos i hi k hik,hpos j hj k hjk]))).elim
    all_goals simp [centralDMask,centralZMask,ballVisitEdge,centralEdgeZ,hi,hj,hik,hjk]

/-- Full-source row sums of the masks agree with the frozen edge sums
on each retained receiver. -/
theorem central_edge_mask_eq {N : ℕ} (a : Fin N→Fin N→Phase) (ell tc : ℝ)
    (S : Finset (Fin N)) (i : Fin N) (hi : i∈S) :
    (∑ k,centralDMask a ell tc S i k)=rowD a ell tc i ∧
    (∑ k,centralZMask a ell tc S i k)=rowZ a ell tc i ∧
    (∑ k,centralDMask a ell tc S i k*((∑ l,centralZMask a ell tc S i l)-centralZMask a ell tc S i k))=rowB a ell tc i := by
  have hD : (∑ k,centralDMask a ell tc S i k)=rowD a ell tc i := by
    unfold centralDMask ballVisitEdge rowD
    simp only [hi,ite_true]
    rw [←sum_filter]
    congr 1
    ext k; simp
  have hZ : (∑ k,centralZMask a ell tc S i k)=rowZ a ell tc i := by
    unfold centralZMask centralEdgeZ rowZ
    simp only [hi,ite_true]
    rw [←sum_filter]
    congr 1
    ext k; simp
  refine ⟨hD,hZ,?_⟩
  rw [hZ]
  unfold centralDMask centralZMask ballVisitEdge centralEdgeZ rowB
  simp only [hi,ite_true]
  calc
    _ = ∑ k,if k∈edges a tc i then edgeD a ell i k*(rowZ a ell tc i-Real.sqrt (edgeD a ell i k)) else 0 := by
      apply sum_congr rfl
      intro k _
      by_cases hk : k∈edges a tc i <;> simp [hk]
    _ = _ := by rw [←sum_filter]; congr 1; ext k; simp

end ChaosF.Proofs
