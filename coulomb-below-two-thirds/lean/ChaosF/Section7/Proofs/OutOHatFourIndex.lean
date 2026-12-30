module
public import ChaosF.Section7.Proofs.OutOHatFourEvent
public import ChaosF.Section7.Proofs.HatTestsPairWeights
public import ChaosF.Section7.Proofs.ArrHatDefs
public import ChaosF.Section7.Proofs.MatrixSelectedSums

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
set_option backward.isDefEq.respectTransparency false

theorem out_o_hat_four_fine {N : ℕ} (F : Pred) (L : Restart N) (χ : ℝ→ℝ)
    (Zh : Config N) (ξ : Fin N→Pos) (κ z : ℝ) (i j : Fin N) :
    hatMatrixFine F L χ Zh ξ (κ*z) j i ↔
    Fine F L false (shift Zh ξ) (arr_hat_y F L χ Zh (shift Zh ξ)) κ z (Icc L.I.b L.T') i j := by
  unfold hatMatrixFine
  simp only [Fine,one_mul]
  change Fine F L false (shift Zh ξ) (arr_hat_y F L χ Zh (shift Zh ξ)) κ z _ j i ↔ _
  exact hat_tests_fine_symm (F := F) L χ Zh (shift Zh ξ) κ z j i _

theorem out_o_hat_four_actual_eq {N : ℕ} (F : Pred) (L : Restart N)
    (χ : ℝ→ℝ) (Zh : Config N) (ξ : Fin N→Pos) (κ z B : ℝ) (i j k l : Fin N)
    (hinj : Function.Injective ![j,i,k,l]) (hξ : ∀ i,‖ξ i‖≤1)
    (hi : ‖(shift Zh ξ i).2‖≤logScale N^2) (hj : ‖(shift Zh ξ j).2‖≤logScale N^2)
    (hmask : Fine F L false (shift Zh ξ) (arr_hat_y F L χ Zh (shift Zh ξ)) κ z (Icc L.I.b L.T') i j →
      hatMatrixMask F L B i j Zh) :
    let Z := shift Zh ξ
    let y := arr_hat_y F L χ Zh Z
    out_o_hat_four_actual F L χ κ z B ![j,i,k,l] (Zh,ξ) =
      Ww F L false Z y κ z (Icc L.I.b L.T') i j * Tw F L false Z (Icc F.α F.θ) i k *
        out_o_mat_near F L false (Z j) (Z l) := by
  intro Z y
  have hiff := out_o_hat_four_fine F L χ Zh ξ κ z j i
  have hs := hat_tests_fine_symm (F := F) L χ Zh Z κ z j i (Icc L.I.b L.T')
  dsimp only at hs
  have he : hatMatrixFine F L χ Zh ξ (κ*z) i j ↔ Fine F L false Z y κ z (Icc L.I.b L.T') i j :=
    hiff.trans hs
  have hg : hatMatrixTupleEvent (d:=2) F L χ (κ*z) (fun a=>hatMatrixMask F L B (a 1) (a 0))
      ![j,i,k,l] (Zh,ξ) ↔
      hatMatrixMask F L B i j Zh ∧ Fine F L false Z y κ z (Icc L.I.b L.T') i j := by
    unfold hatMatrixTupleEvent
    change (Function.Injective ![j,i,k,l] ∧ hatMatrixMask F L B i j Zh ∧
      (∀ i,‖ξ i‖≤1) ∧ hatMatrixFine F L χ Zh ξ (κ*z) i j) ↔ _
    exact ⟨fun h=>⟨h.2.1,he.mp h.2.2.2⟩, fun h=>⟨hinj,h.1,hξ,he.mpr h.2⟩⟩
  unfold out_o_hat_four_actual hatMatrixProbeTuple
  by_cases hf : Fine F L false Z y κ z (Icc L.I.b L.T') i j
  · rw [ite_eq_left (hg.mpr ⟨hmask hf,hf⟩)]
    unfold Ww hatMatrixActualWeight out_o_mat_four_aux matrixFourWeight
    have hphys (a : Fin N) : hatMatrixPhysical N (Zh a, ξ a) = Z a := rfl
    have h2 : (![j,i,k,l] : Fin 4→Fin N) 2 = k := rfl
    have h3 : (![j,i,k,l] : Fin 4→Fin N) 3 = l := rfl
    have hev : ‖(Z j).2‖≤logScale N^2 ∧ ‖(Z i).2‖≤logScale N^2 := ⟨hj,hi⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h2, h3, hphys,
       ite_eq_left hev, ite_eq_left hf, matrix_theta_eq, mul_assoc]
  · rw [ite_eq_right (fun h=>hf (hg.mp h).2)]
    simp [hf,Ww]


theorem out_o_hat_four_selected {N : ℕ} (F : Pred) (L : Restart N)
    (χ : ℝ→ℝ) (Zh : Config N) (ξ : Fin N→Pos) (κ z B : ℝ) (S₀ S : Finset (Fin N)) {Λ : ℝ}
    (hp : L.I.Prices F.E false Λ S₀ (shift Zh ξ)) (hS : S⊆S₀) (hξ : ∀ i, ‖ξ i‖ ≤ 1)
    (hmask : ∀ i ∈ S, ∀ j ∈ S, Fine F L false (shift Zh ξ) (arr_hat_y F L χ Zh (shift Zh ξ))
      κ z (Icc L.I.b L.T') i j → hatMatrixMask F L B i j Zh)
    (hU : ∀ a,0≤out_o_hat_four_actual F L χ κ z B a (Zh,ξ)) :
    let Z := shift Zh ξ
    let y := arr_hat_y F L χ Zh Z
    matrixTripleSum S (fun i j=>Ww F L false Z y κ z (Icc L.I.b L.T') i j)
      (Tw F L false Z (Icc F.α F.θ))
      (fun i j k=>∑ l∈((S₀.erase i).erase j).erase k,out_o_mat_near F L false (Z j) (Z l))≤
      ∑ a∈Finset.univ.filter (fun a : Fin 4→Fin N=>
        (∀ q,a q∈S₀) ∧ a 0∈S ∧ a 1∈S ∧ a 2∈S ∧
        (a 0≠a 3 ∧ L.I.pr F.E false (Z (a 0)) (Z (a 3)) ≤ rr L)),out_o_hat_four_actual F L χ κ z B a (Zh,ξ) := by
  intro Z y
  let W := fun i j=>Ww F L false Z y κ z (Icc L.I.b L.T') i j
  let T := Tw F L false Z (Icc F.α F.θ)
  let U := fun a : Fin 4→Fin N=>out_o_hat_four_actual F L χ κ z B a (Zh,ξ)
  let A := Finset.univ.filter (fun a : Fin 4→Fin N=>Function.Injective a ∧ a 0∈S ∧ a 1∈S ∧ a 2∈S ∧ a 3∈S₀)
  let Near := A.filter (fun a=>L.I.pr F.E false (Z (a 0)) (Z (a 3)) ≤ rr L)
  have hEq : matrixTripleSum S W T (fun i j k=>∑ l∈((S₀.erase i).erase j).erase k,out_o_mat_near F L false (Z j) (Z l))=∑ a∈A,U a := by
    unfold A
    rw [matrix_four_nested S₀ S hS]
    unfold matrixTripleSum
    rw [matrix_swap_two S]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.erase_right_comm (s:=S) (a:=i) (b:=j)]
    apply Finset.sum_congr rfl
    intro k hk
    dsimp only
    rw [Finset.erase_right_comm (s:=S₀) (a:=i) (b:=j),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    obtain ⟨hij,hiS⟩ := Finset.mem_erase.mp hi
    obtain ⟨hki,hk'⟩ := Finset.mem_erase.mp hk
    obtain ⟨hkj,hkS⟩ := Finset.mem_erase.mp hk'
    obtain ⟨hlk,hl'⟩ := Finset.mem_erase.mp hl
    obtain ⟨hli,hl''⟩ := Finset.mem_erase.mp hl'
    obtain ⟨hlj,hlS⟩ := Finset.mem_erase.mp hl''
    unfold U
    rw [out_o_hat_four_actual_eq F L χ Zh ξ κ z B i j k l
      (matrix_four_injective j i k l |>.mpr ⟨hij.symm,hkj.symm,hlj.symm,hki.symm,hli.symm,hlk.symm⟩)
      hξ (hp.speed i (hS hiS)) (hp.speed j (hS hj)) (hmask i hiS j hj)]
  rw [hEq]
  have hB : ∑ a∈A,U a=∑ a∈Near,U a := by
    unfold Near
    rw [Finset.sum_filter (fun a : Fin 4→Fin N=>L.I.pr F.E false (Z (a 0)) (Z (a 3)) ≤ rr L)]
    apply Finset.sum_congr rfl
    intro a ha
    by_cases hh : L.I.pr F.E false (Z (a 0)) (Z (a 3)) ≤ rr L
    · simp [hh]
    · have hzero : U a=0 := by
        unfold U out_o_hat_four_actual hatMatrixProbeTuple hatMatrixActualWeight out_o_mat_four_aux matrixFourWeight
        by_cases he : hatMatrixTupleEvent (d:=2) F L χ (κ*z) (fun a=>hatMatrixMask F L B (a 1) (a 0)) a (Zh,ξ)
        · rw [ite_eq_left he]
          have hn : out_o_mat_near F L false (Z (a 0)) (Z (a 3)) = 0 := ite_eq_right hh
          change charge N / z^2 * (if _ then _ * out_o_mat_near F L false (Z (a 0)) (Z (a 3)) else 0) = 0
          rw [hn]
          simp
        · exact ite_eq_right he
      simp [hh,hzero]
  rw [hB]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _=>hU a)
  intro a ha
  obtain ⟨haA,hnear⟩ := Finset.mem_filter.mp ha
  obtain ⟨hinj,ha0,ha1,ha2,ha3⟩ := (Finset.mem_filter.mp haA).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,ha0,ha1,ha2,?_,hnear⟩
  · intro i
    fin_cases i
    · exact hS ha0
    · exact hS ha1
    · exact hS ha2
    · exact ha3
  · exact fun h=> (by decide : (0:Fin 4)≠3) (hinj h)

end ChaosF.Proofs
