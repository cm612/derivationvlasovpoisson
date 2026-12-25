module
public import ChaosF.Section7.Proofs.MatrixFiveSelected

@[expose] public section
namespace ChaosF.Proofs
open Set Finset S6 S7 Classical
set_option backward.isDefEq.respectTransparency false

theorem matrix_near_row_split {V : Type*} [Fintype V] [DecidableEq V]
    (S₀ : Finset V) (D : V→V→ℝ) (hdiag : ∀ i,D i i=0)
    (hsymm : ∀ i j,D i j=D j i)
    (hrow : ∀ i,∑ j,D i j=∑ j∈S₀.erase i,D i j)
    (i j k : V) (hi : i∈S₀) (hj : j∈S₀) (hk : k∈S₀)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    (∑ l,D i l)+(∑ l,D j l)+(∑ l,D k l)=
      2*D i j+2*(D i k+D j k)+
        (∑ l∈((S₀.erase i).erase j).erase k,(D i l+D k l))+
        ∑ l∈((S₀.erase i).erase j).erase k,D j l := by
  let H := ((S₀.erase i).erase j).erase k
  have h₁ : ∑ l,D i l=D i j+D i k+∑ l∈H,D i l := by
    rw [hrow i,←Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hij.symm,hj⟩),
      ←Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hjk.symm,Finset.mem_erase.mpr ⟨hik.symm,hk⟩⟩)]
    ring
  have h₂ : ∑ l,D j l=D i j+D j k+∑ l∈H,D j l := by
    rw [hrow j,←Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hij,hi⟩),
      ←Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hik.symm,Finset.mem_erase.mpr ⟨hjk.symm,hk⟩⟩)]
    rw [Finset.erase_right_comm (s:=S₀) (a:=j) (b:=i),hsymm j i]
    ring
  have h₃ : ∑ l,D k l=D i k+D j k+∑ l∈H,D k l := by
    rw [hrow k,←Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hik,hi⟩),
      ←Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_erase.mpr ⟨hjk,hj⟩⟩)]
    rw [Finset.erase_right_comm (s:=S₀.erase k) (a:=i) (b:=j)]
    have he : ((S₀.erase k).erase j).erase i=H := by
      ext x
      simp [H,Finset.mem_erase]
      tauto
    rw [he,hsymm k i,hsymm k j]
    ring
  rw [h₁,h₂,h₃,Finset.sum_add_distrib]
  ring

theorem matrix_triple_near_rows {V : Type*} [Fintype V] [DecidableEq V]
    (S₀ S : Finset V) (hS : S⊆S₀) (W T D : V→V→ℝ) (hdiag : ∀ i,D i i=0)
    (hsymm : ∀ i j,D i j=D j i) (hrow : ∀ i,∑ j,D i j=∑ j∈S₀.erase i,D i j) :
    matrixTripleSum S W T (fun i j k=>(∑ l,D i l)+(∑ l,D j l)+(∑ l,D k l)) =
      2*matrixTripleSum S W T (fun i j _=>D i j)+2*matrixTripleSum S W T (fun i j k=>D i k+D j k)+
      matrixTripleSum S W T (fun i j k=>∑ l∈((S₀.erase i).erase j).erase k,(D i l+D k l))+
      matrixTripleSum S W T (fun i j k=>∑ l∈((S₀.erase i).erase j).erase k,D j l) := by
  rw [←matrix_triple_sum_scale,←matrix_triple_sum_scale,←matrix_triple_sum_add,←matrix_triple_sum_add,←matrix_triple_sum_add]
  unfold matrixTripleSum
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨hji,hjS⟩ := Finset.mem_erase.mp hj
  obtain ⟨hkj,hk'⟩ := Finset.mem_erase.mp hk
  obtain ⟨hki,hkS⟩ := Finset.mem_erase.mp hk'
  dsimp only
  rw [matrix_near_row_split S₀ D hdiag hsymm hrow i j k (hS hi) (hS hjS) (hS hkS) hji.symm hki.symm hkj.symm]

end ChaosF.Proofs
