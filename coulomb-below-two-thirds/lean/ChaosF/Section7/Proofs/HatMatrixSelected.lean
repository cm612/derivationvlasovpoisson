module
public import ChaosF.Section7.Proofs.HatMatrixActualIndex
public import ChaosF.Section7.Proofs.MatrixSelectedSums
public import ChaosF.Section7.Proofs.MatrixSmallPrice

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory S6 S7 Classical
set_option backward.isDefEq.respectTransparency false

theorem hat_matrix_triple_selected {N : ℕ} (F : Pred) (L : Restart N) (χ : ℝ→ℝ)
    (p : Config N×(Fin N→Pos)) (κ z B₀ : ℝ) (S O : Finset (Fin N))
    (hspeed : ∀ i∈S,‖(p.1 i).2‖≤logScale N^2) (hSO : ∀ i∈S,i∉O)
    (hu : ∀ k,‖p.2 k‖≤1)
    (hmask : ∀ i∈S,∀ j∈S,Fine F L false (shift p.1 p.2) (hatMatrixY F L χ p) κ z (Icc L.I.b L.T') i j→
      hatMatrixMask F L B₀ i j p.1 ∧ hatMatrixMask F L B₀ j i p.1)
    (hU : ∀ a,0≤hatMatrixTripleActual F L χ κ z B₀ a p) :
    matrixTripleSum S (fun i j=>Ww F L false (shift p.1 p.2) (hatMatrixY F L χ p) κ z (Icc L.I.b L.T') i j)
      (Tw F L false (shift p.1 p.2) (Icc F.α F.θ)) (fun _ _ _=>1)≤
      ∑ a∈Finset.univ.filter (fun a : Fin 3→Fin N=>∀ i,a i∉O),hatMatrixTripleActual F L χ κ z B₀ a p := by
  have hEq : matrixTripleSum S (fun i j=>Ww F L false (shift p.1 p.2) (hatMatrixY F L χ p) κ z (Icc L.I.b L.T') i j)
      (Tw F L false (shift p.1 p.2) (Icc F.α F.θ)) (fun _ _ _=>1)=
      ∑ a∈Finset.univ.filter (fun a : Fin 3→Fin N=>Function.Injective a ∧ ∀ i,a i∈S),
        hatMatrixTripleActual F L χ κ z B₀ a p := by
    rw [matrix_triple_nested]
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
    rw [hat_matrix_triple_actual_eq F L χ p κ z B₀ i j k
      (matrix_triple_injective i j k |>.mpr ⟨hji.symm,hki.symm,hkj.symm⟩) (hspeed i hi) (hspeed j hjS) hu (fun hf=>(hmask i hi j hjS hf).2),mul_one]
  rw [hEq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun a ha=>Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,fun r=>hSO _ ((Finset.mem_filter.mp ha).2.2 r)⟩) (fun a _ _=>hU a)

theorem hat_matrix_four_selected {N : ℕ} (F : Pred) (L : Restart N) (χ : ℝ→ℝ)
    (p : Config N×(Fin N→Pos)) (κ z B₀ : ℝ) (S₀ S : Finset (Fin N)) {Λ : ℝ}
    (hp : L.I.Prices F.E false Λ S₀ (shift p.1 p.2)) (hS : S⊆S₀)
    (hu : ∀ k,‖p.2 k‖≤1)
    (hmask : ∀ i∈S,∀ j∈S,Fine F L false (shift p.1 p.2) (hatMatrixY F L χ p) κ z (Icc L.I.b L.T') i j→
      hatMatrixMask F L B₀ i j p.1 ∧ hatMatrixMask F L B₀ j i p.1)
    (hU : ∀ a,0≤hatMatrixFourActual F L χ κ z B₀ a p) :
    matrixTripleSum S (fun i j=>Ww F L false (shift p.1 p.2) (hatMatrixY F L χ p) κ z (Icc L.I.b L.T') i j)
      (Tw F L false (shift p.1 p.2) (Icc F.α F.θ))
      (fun i j k=>∑ l∈((S₀.erase i).erase j).erase k,bn F L false (shift p.1 p.2) S₀ j l)≤
      ∑ a∈Finset.univ.filter (fun a : Fin 4→Fin N=>
        (∀ q,a q∈S₀) ∧ a 0∈S ∧ a 1∈S ∧ a 2∈S ∧
        (a 0≠a 3 ∧ L.I.near F.E false ((shift p.1 p.2) (a 0)) ((shift p.1 p.2) (a 3)))),hatMatrixFourActual F L χ κ z B₀ a p := by
  let W := fun i j=>Ww F L false (shift p.1 p.2) (hatMatrixY F L χ p) κ z (Icc L.I.b L.T') i j
  let T := Tw F L false (shift p.1 p.2) (Icc F.α F.θ)
  let U := fun a : Fin 4→Fin N=>hatMatrixFourActual F L χ κ z B₀ a p
  let A := Finset.univ.filter (fun a : Fin 4→Fin N=>Function.Injective a ∧ a 0∈S ∧ a 1∈S ∧ a 2∈S ∧ a 3∈S₀)
  let B := A.filter (fun a=>L.I.near F.E false ((shift p.1 p.2) (a 0)) ((shift p.1 p.2) (a 3)))
  have hEq : matrixTripleSum S W T (fun i j k=>∑ l∈((S₀.erase i).erase j).erase k,bn F L false (shift p.1 p.2) S₀ j l)=∑ a∈A,U a := by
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
    rw [hat_matrix_four_actual_eq F L χ p κ z B₀ S₀ hp i j k l
      (matrix_four_injective j i k l |>.mpr ⟨hij.symm,hkj.symm,hlj.symm,hki.symm,hli.symm,hlk.symm⟩)
      (hS hiS) (hS hj) hlS hlj.symm hu (fun hf=>(hmask i hiS j hj hf).1)]
  rw [hEq]
  have hB : ∑ a∈A,U a=∑ a∈B,U a := by
    unfold B
    rw [Finset.sum_filter (fun a : Fin 4→Fin N=>L.I.near F.E false ((shift p.1 p.2) (a 0)) ((shift p.1 p.2) (a 3)))]
    apply Finset.sum_congr rfl
    intro a ha
    by_cases hh : L.I.near F.E false ((shift p.1 p.2) (a 0)) ((shift p.1 p.2) (a 3))
    · simp [hh]
    · have hzero : U a=0 := by
        unfold U hatMatrixFourActual hatMatrixProbeTuple hatMatrixActualWeight matrixFourAux matrixFourWeight matrixNearPrice
        simp only [hatMatrixPhysical,shift]
        split_ifs <;> simp_all [Step.near,shift]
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
