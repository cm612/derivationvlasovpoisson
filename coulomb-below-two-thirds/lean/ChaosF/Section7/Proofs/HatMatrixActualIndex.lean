module
public import ChaosF.Section7.Proofs.HatMatrixFourTest
public import ChaosF.Section7.Proofs.HatMatrixFiveTest
public import ChaosF.Section7.Proofs.MatrixActualIndex
public import ChaosF.Section7.Proofs.HatTestsPairWeights

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000 in
noncomputable def hatMatrixY {N : ℕ} (F : Pred) (L : Restart N) (χ : ℝ→ℝ)
    (p : Config N×(Fin N→Pos)) (i j : Fin N) (t : ℝ) : Pos :=
  ypos F L false (shift p.1 p.2) i j t+
    if F.mult L.I.a (shift p.1 p.2) i j=0 then 0 else Qhat F L χ p.1 (shift p.1 p.2) i j t

set_option maxHeartbeats 750000 in
theorem hat_matrix_fine_iff {N : ℕ} (F : Pred) (L : Restart N) (χ : ℝ→ℝ)
    (p : Config N×(Fin N→Pos)) (κ z : ℝ) (i j : Fin N) :
    hatMatrixFine F L χ p.1 p.2 (κ*z) j i ↔
      Fine F L false (shift p.1 p.2) (hatMatrixY F L χ p) κ z (Icc L.I.b L.T') i j := by
  change Fine F L false (shift p.1 p.2) (hatMatrixY F L χ p) 1 (κ*z) (Icc L.I.b L.T') j i ↔ _
  have hs := hat_tests_fine_symm (F:=F) L χ p.1 (shift p.1 p.2) κ z j i (Icc L.I.b L.T')
  exact (show Fine F L false (shift p.1 p.2) (hatMatrixY F L χ p) 1 (κ*z) (Icc L.I.b L.T') j i ↔
      Fine F L false (shift p.1 p.2) (hatMatrixY F L χ p) κ z (Icc L.I.b L.T') j i by simp [Fine]).trans hs

set_option maxHeartbeats 750000 in
theorem hat_matrix_fine_weight_symm {N : ℕ} (F : Pred) (L : Restart N) (χ : ℝ→ℝ)
    (p : Config N×(Fin N→Pos)) (κ z : ℝ) (i j : Fin N) :
    Ww F L false (shift p.1 p.2) (hatMatrixY F L χ p) κ z (Icc L.I.b L.T') i j =
      Ww F L false (shift p.1 p.2) (hatMatrixY F L χ p) κ z (Icc L.I.b L.T') j i := by
  unfold Ww
  have hs : Fine F L false (shift p.1 p.2) (hatMatrixY F L χ p) κ z (Icc L.I.b L.T') i j ↔ Fine F L false (shift p.1 p.2) (hatMatrixY F L χ p) κ z (Icc L.I.b L.T') j i := hat_tests_fine_symm (F:=F) L χ p.1 (shift p.1 p.2) κ z i j (Icc L.I.b L.T')
  rw [hs]

set_option maxHeartbeats 750000 in
/-- Mask hypothesis is needed only for pairs that actually visit. -/
theorem hat_matrix_triple_actual_eq {N : ℕ} (F : Pred) (L : Restart N) (χ : ℝ→ℝ)
    (p : Config N×(Fin N→Pos)) (κ z B : ℝ) (i j k : Fin N) (hinj : Function.Injective ![i,j,k])
    (hi : ‖(p.1 i).2‖≤logScale N^2) (hj : ‖(p.1 j).2‖≤logScale N^2)
    (hu : ∀ k,‖p.2 k‖≤1)
    (hmask : Fine F L false (shift p.1 p.2) (hatMatrixY F L χ p) κ z (Icc L.I.b L.T') i j→hatMatrixMask F L B j i p.1) :
    hatMatrixTripleActual F L χ κ z B ![i,j,k] p=
      Ww F L false (shift p.1 p.2) (hatMatrixY F L χ p) κ z (Icc L.I.b L.T') i j *
        Tw F L false (shift p.1 p.2) (Icc F.α F.θ) i k := by
  unfold hatMatrixTripleActual hatMatrixProbeTuple hatMatrixTupleEvent
  simp only [hinj,true_and,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,hu]
  rw [hat_matrix_fine_iff F L χ p κ z i j]
  by_cases hf : Fine F L false (shift p.1 p.2) (hatMatrixY F L χ p) κ z (Icc L.I.b L.T') i j
  · rw [ite_eq_left ⟨hmask hf,fun _=>trivial,hf⟩]
    unfold Ww matrixTripleAux matrixTripleWeight hatMatrixActualWeight
    simp [hf,hi,hj,matrix_theta_eq,hatMatrixPhysical,shift]
  · simp [hf,Ww]

set_option maxHeartbeats 750000 in
theorem hat_matrix_four_actual_eq {N : ℕ} (F : Pred) (L : Restart N) (χ : ℝ→ℝ)
    (p : Config N×(Fin N→Pos)) (κ z B : ℝ) (S₀ : Finset (Fin N)) {Λ : ℝ}
    (hp : L.I.Prices F.E false Λ S₀ (shift p.1 p.2))
    (i j k l : Fin N) (hinj : Function.Injective ![j,i,k,l])
    (hi : i∈S₀) (hj : j∈S₀) (hl : l∈S₀) (hjl : j≠l)
    (hu : ∀ k,‖p.2 k‖≤1)
    (hmask : Fine F L false (shift p.1 p.2) (hatMatrixY F L χ p) κ z (Icc L.I.b L.T') i j→hatMatrixMask F L B i j p.1) :
    hatMatrixFourActual F L χ κ z B ![j,i,k,l] p=
      Ww F L false (shift p.1 p.2) (hatMatrixY F L χ p) κ z (Icc L.I.b L.T') i j *
        Tw F L false (shift p.1 p.2) (Icc F.α F.θ) i k * bn F L false (shift p.1 p.2) S₀ j l := by
  rw [matrix_bn_eq F L false (shift p.1 p.2) S₀ hp j l hj hl hjl]
  unfold hatMatrixFourActual hatMatrixProbeTuple hatMatrixTupleEvent
  simp only [hinj,true_and,Matrix.cons_val_zero,Matrix.cons_val_one,hu]
  have hs : Fine F L false (shift p.1 p.2) (hatMatrixY F L χ p) κ z (Icc L.I.b L.T') i j ↔ Fine F L false (shift p.1 p.2) (hatMatrixY F L χ p) κ z (Icc L.I.b L.T') j i := hat_tests_fine_symm (F:=F) L χ p.1 (shift p.1 p.2) κ z i j (Icc L.I.b L.T')
  rw [hat_matrix_fine_iff F L χ p κ z j i,←hs]
  by_cases hf : Fine F L false (shift p.1 p.2) (hatMatrixY F L χ p) κ z (Icc L.I.b L.T') i j
  · rw [ite_eq_left ⟨hmask hf,fun _=>trivial,hf⟩]
    have hi' : ‖(p.1 i).2‖≤logScale N^2 := hp.speed i hi
    have hj' : ‖(p.1 j).2‖≤logScale N^2 := hp.speed j hj
    unfold Ww matrixFourAux matrixFourWeight hatMatrixActualWeight
    simp [hf,hi',hj',matrix_theta_eq,hatMatrixPhysical,shift,mul_assoc]
  · simp [hf,Ww]

set_option maxHeartbeats 750000 in
theorem hat_matrix_five_actual_eq {N : ℕ} (F : Pred) (L : Restart N) (third : Bool) (χ : ℝ→ℝ)
    (p : Config N×(Fin N→Pos)) (κ z B : ℝ) (S₀ : Finset (Fin N)) {Λ : ℝ}
    (hp : L.I.Prices F.E false Λ S₀ (shift p.1 p.2))
    (i j k l n : Fin N) (hinj : Function.Injective ![i,j,k,l,n])
    (hi : i∈S₀) (hj : j∈S₀) (hl : l∈S₀) (hn : n∈S₀) (hln : l≠n)
    (hu : ∀ k,‖p.2 k‖≤1)
    (hmask : Fine F L false (shift p.1 p.2) (hatMatrixY F L χ p) κ z (Icc L.I.b L.T') i j→hatMatrixMask F L B j i p.1) :
    hatMatrixFiveActual F L third χ κ z B ![i,j,k,l,n] p=
      Ww F L false (shift p.1 p.2) (hatMatrixY F L χ p) κ z (Icc L.I.b L.T') i j *
        Tw F L false (shift p.1 p.2) (Icc F.α F.θ) i k *
        L.I.Bker F.E false L.I.d ((shift p.1 p.2) (if third then k else i)) ((shift p.1 p.2) l) *
        bn F L false (shift p.1 p.2) S₀ l n := by
  rw [matrix_bn_eq F L false (shift p.1 p.2) S₀ hp l n hl hn hln]
  unfold hatMatrixFiveActual hatMatrixProbeTuple hatMatrixTupleEvent
  simp only [hinj,true_and,Matrix.cons_val_zero,Matrix.cons_val_one,hu]
  rw [hat_matrix_fine_iff F L χ p κ z i j]
  by_cases hf : Fine F L false (shift p.1 p.2) (hatMatrixY F L χ p) κ z (Icc L.I.b L.T') i j
  · rw [ite_eq_left ⟨hmask hf,fun _=>trivial,hf⟩]
    have hi' : ‖(p.1 i).2‖≤logScale N^2 := hp.speed i hi
    have hj' : ‖(p.1 j).2‖≤logScale N^2 := hp.speed j hj
    unfold Ww matrixFiveAux matrixFiveWeight hatMatrixActualWeight
    cases third <;> simp [hf,hi',hj',matrix_theta_eq,hatMatrixPhysical,shift,mul_assoc]
  · simp [hf,Ww]

end ChaosF.Proofs
