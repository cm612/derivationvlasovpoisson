module
public import ChaosF.Section7.Proofs.MatrixActualIndex
public import ChaosF.Section7.Proofs.OutOMatFourMean
public import ChaosF.Section7.Proofs.MatrixSmallPrice
public import ChaosF.Section7.Proofs.MatrixRowsSplit

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory S6 S7 Classical
set_option backward.isDefEq.respectTransparency false

theorem out_o_mat_four_actual_eq {N : ℕ} (F : Pred) (L : Restart N) (back : Bool)
    (Z : Config N) (κ z : ℝ) (S₀ : Finset (Fin N)) {Λ : ℝ} (hp : L.I.Prices F.E back Λ S₀ Z)
    (i j k l : Fin N) (hinj : Function.Injective ![j,i,k,l])
    (hi : i∈S₀) (hj : j∈S₀) (_hl : l∈S₀) (_hjl : j≠l) :
    out_o_mat_four_actual F L back κ z ![j,i,k,l] Z=
      Ww F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j * Tw F L back Z (Icc F.α F.θ) i k *
        out_o_mat_near F L back (Z j) (Z l) := by
  rw [←matrix_fine_weight_symm F L back Z κ z j i]
  unfold out_o_mat_four_actual matrixProbeTuple
  simp only [hinj,true_and,Matrix.cons_val_zero,Matrix.cons_val_one]
  by_cases hf : Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') j i
  · rw [ite_eq_left hf]
    unfold Ww out_o_mat_four_aux matrixFourWeight
    simp [hf,hp.speed i hi,hp.speed j hj,matrix_theta_eq,mul_assoc]
  · simp [hf,Ww]

theorem out_o_mat_four_selected {N : ℕ} (F : Pred) (L : Restart N) (back : Bool)
    (Z : Config N) (κ z : ℝ) (S₀ S : Finset (Fin N)) {Λ : ℝ}
    (hp : L.I.Prices F.E back Λ S₀ Z) (hS : S⊆S₀)
    (hU : ∀ a,0≤out_o_mat_four_actual F L back κ z a Z) :
    matrixTripleSum S (fun i j=>Ww F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j)
      (Tw F L back Z (Icc F.α F.θ))
      (fun i j k=>∑ l∈((S₀.erase i).erase j).erase k,out_o_mat_near F L back (Z j) (Z l))≤
      ∑ a∈Finset.univ.filter (fun a : Fin 4→Fin N=>
        (∀ q,a q∈S₀) ∧ a 0∈S ∧ a 1∈S ∧ a 2∈S ∧
        (a 0≠a 3 ∧ L.I.pr F.E back (Z (a 0)) (Z (a 3)) ≤ rr L)),out_o_mat_four_actual F L back κ z a Z := by
  let W := fun i j=>Ww F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j
  let T := Tw F L back Z (Icc F.α F.θ)
  let U := fun a : Fin 4→Fin N=>out_o_mat_four_actual F L back κ z a Z
  let A := Finset.univ.filter (fun a : Fin 4→Fin N=>Function.Injective a ∧ a 0∈S ∧ a 1∈S ∧ a 2∈S ∧ a 3∈S₀)
  let B := A.filter (fun a=>L.I.pr F.E back (Z (a 0)) (Z (a 3)) ≤ rr L)
  have hEq : matrixTripleSum S W T (fun i j k=>∑ l∈((S₀.erase i).erase j).erase k,out_o_mat_near F L back (Z j) (Z l))=∑ a∈A,U a := by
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
    rw [out_o_mat_four_actual_eq F L back Z κ z S₀ hp i j k l
      (matrix_four_injective j i k l |>.mpr ⟨hij.symm,hkj.symm,hlj.symm,hki.symm,hli.symm,hlk.symm⟩)
      (hS hiS) (hS hj) hlS hlj.symm]
  rw [hEq]
  have hB : ∑ a∈A,U a=∑ a∈B,U a := by
    unfold B
    rw [Finset.sum_filter (fun a : Fin 4→Fin N=>L.I.pr F.E back (Z (a 0)) (Z (a 3)) ≤ rr L)]
    apply Finset.sum_congr rfl
    intro a ha
    by_cases hh : L.I.pr F.E back (Z (a 0)) (Z (a 3)) ≤ rr L
    · simp [hh]
    · have hzero : U a=0 := by
        unfold U out_o_mat_four_actual matrixProbeTuple out_o_mat_four_aux matrixFourWeight out_o_mat_near
        split_ifs <;> simp_all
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
