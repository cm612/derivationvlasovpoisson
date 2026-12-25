module
public import ChaosF.Section7.Proofs.MatrixTupleIndex
public import ChaosF.Section7.Proofs.MatrixFourNearEvent
public import ChaosF.Section7.Proofs.MatrixLightEvent
public import ChaosF.Section7.Proofs.MatrixCoincidenceAlgebra

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory S6 S7 Classical
set_option backward.isDefEq.respectTransparency false

theorem matrix_bn_eq {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N)
    (S₀ : Finset (Fin N)) {Λ : ℝ} (hp : L.I.Prices F.E back Λ S₀ Z)
    (i j : Fin N) (hi : i∈S₀) (hj : j∈S₀) (hne : i≠j) :
    bn F L back Z S₀ i j=matrixNearPrice L.I F.E back (Z i) (Z j) := by
  unfold bn S7.Ne matrixNearPrice Step.near
  simp [hi,hj,hne,hp.speed i hi,hp.speed j hj]

theorem matrix_bn_nonneg {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N)
    (S₀ : Finset (Fin N)) {Λ : ℝ} (hp : L.I.Prices F.E back Λ S₀ Z)
    (hh : 0<L.I.h) (hab : L.I.a≤L.I.b) (i j : Fin N) :
    0≤bn F L back Z S₀ i j := by
  by_cases h : i∈S₀ ∧ j∈S₀ ∧ i≠j
  · rw [matrix_bn_eq F L back Z S₀ hp i j h.1 h.2.1 h.2.2]
    exact matrix_near_price_nonneg L.I F.E back hh hab _ _
  · unfold bn S7.Ne
    rw [ite_eq_right (fun h' =>h ⟨h'.1,h'.2.1,h'.2.2.1⟩)]

theorem matrix_bn_symm {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N)
    (S₀ : Finset (Fin N)) {Λ : ℝ} (hp : L.I.Prices F.E back Λ S₀ Z) (i j : Fin N) :
    bn F L back Z S₀ i j=bn F L back Z S₀ j i := by
  by_cases h : i∈S₀ ∧ j∈S₀ ∧ i≠j
  · rw [matrix_bn_eq F L back Z S₀ hp i j h.1 h.2.1 h.2.2,
      matrix_bn_eq F L back Z S₀ hp j i h.2.1 h.1 h.2.2.symm]
    exact matrix_near_symm L.I F.E back _ _
  · unfold bn S7.Ne
    rw [ite_eq_right (fun H=>h ⟨H.1,H.2.1,H.2.2.1⟩),
      ite_eq_right (fun H=>h ⟨H.2.1,H.1,H.2.2.1.symm⟩)]

theorem matrix_bn_diag {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N)
    (S₀ : Finset (Fin N)) (i : Fin N) : bn F L back Z S₀ i i=0 := by simp [bn,S7.Ne]

theorem matrix_bn_row {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N)
    (S₀ : Finset (Fin N)) (i : Fin N) :
    ∑ j,bn F L back Z S₀ i j=∑ j∈S₀.erase i,bn F L back Z S₀ i j := by
  rw [←Finset.univ_inter (S₀.erase i), ←Finset.filter_mem_eq_inter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j∈S₀.erase i
  · simp [hj]
  · have h : ¬S7.Ne F L back Z S₀ i j := by
      intro H
      exact hj (Finset.mem_erase.mpr ⟨H.2.2.1.symm,H.2.1⟩)
    simp [hj,bn,h]

theorem matrix_triple_actual_eq {N : ℕ} (F : Pred) (L : Restart N) (back : Bool)
    (Z : Config N) (κ z : ℝ) (i j k : Fin N) (hinj : Function.Injective ![i,j,k])
    (hi : ‖(Z i).2‖≤logScale N^2) (hj : ‖(Z j).2‖≤logScale N^2) :
    matrixTripleActual F L back κ z ![i,j,k] Z=
      Ww F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j * Tw F L back Z (Icc F.α F.θ) i k := by
  unfold matrixTripleActual matrixProbeTuple
  simp only [hinj,true_and,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  by_cases hf : Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j
  · rw [ite_eq_left hf]
    unfold Ww matrixTripleAux matrixTripleWeight
    simp [hf,hi,hj,matrix_theta_eq]
  · simp [hf,Ww]

theorem matrix_four_actual_eq {N : ℕ} (F : Pred) (L : Restart N) (back : Bool)
    (Z : Config N) (κ z : ℝ) (S₀ : Finset (Fin N)) {Λ : ℝ} (hp : L.I.Prices F.E back Λ S₀ Z)
    (i j k l : Fin N) (hinj : Function.Injective ![j,i,k,l])
    (hi : i∈S₀) (hj : j∈S₀) (hl : l∈S₀) (hjl : j≠l) :
    matrixFourActual F L back κ z ![j,i,k,l] Z=
      Ww F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j * Tw F L back Z (Icc F.α F.θ) i k *
        bn F L back Z S₀ j l := by
  rw [←matrix_fine_weight_symm F L back Z κ z j i, matrix_bn_eq F L back Z S₀ hp j l hj hl hjl]
  unfold matrixFourActual matrixProbeTuple
  simp only [hinj,true_and,Matrix.cons_val_zero,Matrix.cons_val_one]
  by_cases hf : Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') j i
  · rw [ite_eq_left hf]
    unfold Ww matrixFourAux matrixFourWeight
    simp [hf,hp.speed i hi,hp.speed j hj,matrix_theta_eq,mul_assoc]
  · simp [hf,Ww]

theorem matrix_five_actual_eq {N : ℕ} (F : Pred) (L : Restart N) (back third : Bool)
    (Z : Config N) (κ z : ℝ) (S₀ : Finset (Fin N)) {Λ : ℝ} (hp : L.I.Prices F.E back Λ S₀ Z)
    (i j k l n : Fin N) (hinj : Function.Injective ![i,j,k,l,n])
    (hi : i∈S₀) (hj : j∈S₀) (hl : l∈S₀) (hn : n∈S₀) (hln : l≠n) :
    matrixFiveActual F L back third κ z ![i,j,k,l,n] Z=
      Ww F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j * Tw F L back Z (Icc F.α F.θ) i k *
        L.I.Bker F.E back L.I.d (Z (if third then k else i)) (Z l) * bn F L back Z S₀ l n := by
  rw [matrix_bn_eq F L back Z S₀ hp l n hl hn hln]
  unfold matrixFiveActual matrixProbeTuple
  simp only [hinj,true_and,Matrix.cons_val_zero,Matrix.cons_val_one]
  by_cases hf : Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j
  · rw [ite_eq_left hf]
    unfold Ww matrixFiveAux matrixFiveWeight
    cases third <;> simp [hf,hp.speed i hi,hp.speed j hj,matrix_theta_eq,mul_assoc]
  · simp [hf,Ww]

end ChaosF.Proofs
