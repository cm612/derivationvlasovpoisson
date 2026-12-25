module
public import ChaosF.Section7.Proofs.OutOHatFiveEvent
public import ChaosF.Section7.Proofs.HatTestsPairWeights
public import ChaosF.Section7.Proofs.ArrHatDefs
public import ChaosF.Section7.Proofs.OutOHatDetInputs

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
set_option backward.isDefEq.respectTransparency false

theorem out_o_hat_five_fine {N : ℕ} (F : Pred) (L : Restart N) (χ : ℝ→ℝ)
    (Zh : Config N) (ξ : Fin N→Pos) (κ z : ℝ) (i j : Fin N) :
    hatMatrixFine F L χ Zh ξ (κ*z) j i ↔
    Fine F L false (shift Zh ξ) (arr_hat_y F L χ Zh (shift Zh ξ)) κ z (Icc L.I.b L.T') i j := by
  unfold hatMatrixFine
  simp only [Fine,one_mul]
  change Fine F L false (shift Zh ξ) (arr_hat_y F L χ Zh (shift Zh ξ)) κ z _ j i ↔ _
  exact hat_tests_fine_symm L χ Zh (shift Zh ξ) κ z j i _

theorem out_o_hat_five_actual_eq {N : ℕ} (F : Pred) (L : Restart N) (third : Bool)
    (χ : ℝ→ℝ) (Zh : Config N) (ξ : Fin N→Pos) (κ z B : ℝ) (i j k l n : Fin N)
    (hinj : Function.Injective ![i,j,k,l,n]) (hξ : ∀ i,‖ξ i‖≤1)
    (hi : ‖(shift Zh ξ i).2‖≤logScale N^2) (hj : ‖(shift Zh ξ j).2‖≤logScale N^2)
    (hmask : Fine F L false (shift Zh ξ) (arr_hat_y F L χ Zh (shift Zh ξ)) κ z (Icc L.I.b L.T') i j →
      hatMatrixMask F L B j i Zh) :
    let Z := shift Zh ξ
    let y := arr_hat_y F L χ Zh Z
    out_o_hat_five_actual F L third χ κ z B ![i,j,k,l,n] (Zh,ξ) =
      Ww F L false Z y κ z (Icc L.I.b L.T') i j * Tw F L false Z (Icc F.α F.θ) i k *
        L.I.Bker F.E false (rr L) (Z (if third then k else i)) (Z l) *
        out_o_mat_near F L false (Z l) (Z n) := by
  intro Z y
  change ‖(Zh i).2‖≤logScale N^2 at hi
  change ‖(Zh j).2‖≤logScale N^2 at hj
  have hiff := out_o_hat_five_fine F L χ Zh ξ κ z i j
  let g (a : Fin 5→Fin N) := hatMatrixMask F L B (a 1) (a 0)
  let a : Fin 5→Fin N := ![i,j,k,l,n]
  let p := (Zh,ξ)
  have hgate : hatMatrixTupleEvent (d:=3) F L χ (κ*z) g a p ↔
      Fine F L false Z y κ z (Icc L.I.b L.T') i j := by
    constructor
    · intro h
      exact hiff.mp h.2.2.2
    · intro h
      exact ⟨hinj,hmask h,hξ,hiff.mpr h⟩
  change (if hatMatrixTupleEvent (d:=3) F L χ (κ*z) g a p then
    hatMatrixActualWeight N 3 _ (fun t=>(Zh (a t),ξ (a t))) else 0) = _
  rw [if_congr hgate rfl rfl]
  by_cases hf : Fine F L false Z y κ z (Icc L.I.b L.T') i j
  · rw [ite_eq_left hf]
    unfold Ww
    rw [ite_eq_left hf]
    unfold hatMatrixActualWeight out_o_mat_five_aux matrixFiveWeight
    change charge N/z^2 * (if ‖(Zh i).2‖≤logScale N^2 ∧ ‖(Zh j).2‖≤logScale N^2 then _ else 0) = _
    rw [ite_eq_left ⟨hi,hj⟩]
    have htheta : matrixTheta F N (L.I.from' false) (Z i) (Z k) = Tw F L false Z (Icc F.α F.θ) i k :=
      (matrix_theta_eq L false Z i k).symm
    have he : a (if third then 2 else 0) = (if third then k else i) := by cases third <;> rfl
    dsimp only
    rw [he]
    change charge N/z^2*(matrixTheta F N (L.I.from' false) (Z i) (Z k) *
      L.I.Bker F.E false (rr L) (Z (if third then k else i)) (Z l) *
      out_o_mat_near F L false (Z l) (Z n)) = _
    rw [htheta]
    ring
  · rw [ite_eq_right hf]
    simp [Ww,hf]

end ChaosF.Proofs
