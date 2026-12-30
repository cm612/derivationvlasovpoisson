module
public import ChaosF.Section7.Proofs.HatMatrixSelected

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory S6 S7 Classical
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 800000 in
/-- Combine the heavy/light actual five-label witnesses back into
the selected propagation sum, with all auxiliaries in S₀. -/
theorem hat_matrix_five_selected {N : ℕ} (F : Pred) (L : Restart N) (third : Bool) (χ : ℝ→ℝ)
    (p : Config N×(Fin N→Pos)) (κ z B₀ : ℝ) (S₀ S : Finset (Fin N)) {Λ : ℝ}
    (hp : L.I.Prices F.E false Λ S₀ (shift p.1 p.2)) (hS : S⊆S₀)
    (hu : ∀ k,‖p.2 k‖≤1)
    (hmask : ∀ i∈S,∀ j∈S,Fine F L false (shift p.1 p.2) (hatMatrixY F L χ p) κ z (Icc L.I.b L.T') i j→
      hatMatrixMask F L B₀ i j p.1 ∧ hatMatrixMask F L B₀ j i p.1)
    (hU : ∀ a,0≤hatMatrixFiveActual F L third χ κ z B₀ a p) :
    matrixTripleSum S (fun i j=>Ww F L false (shift p.1 p.2) (hatMatrixY F L χ p) κ z (Icc L.I.b L.T') i j)
      (Tw F L false (shift p.1 p.2) (Icc F.α F.θ))
      (fun i j k=>∑ l∈((S₀.erase i).erase j).erase k,∑ n∈(((S₀.erase i).erase j).erase k).erase l,
        L.I.Bker F.E false L.I.d ((shift p.1 p.2) (if third then k else i)) ((shift p.1 p.2) l)*bn F L false (shift p.1 p.2) S₀ l n)≤
      (∑ a∈Finset.univ.filter (fun a : Fin 5→Fin N=>
        (∀ q,a q∈S₀) ∧ a 0∈S ∧ a 1∈S ∧ a 2∈S ∧
        (a (if third then 2 else 0)≠a 3 ∧ L.I.Bker F.E false L.I.d ((shift p.1 p.2) (a (if third then 2 else 0))) ((shift p.1 p.2) (a 3))≤1) ∧
        (a 3≠a 4 ∧ L.I.near F.E false ((shift p.1 p.2) (a 3)) ((shift p.1 p.2) (a 4)))),hatMatrixFiveActual F L third χ κ z B₀ a p)+
      (∑ a∈Finset.univ.filter (fun a : Fin 5→Fin N=>
        (∀ q,a q∈S₀) ∧ a 0∈S ∧ a 1∈S ∧ a 2∈S ∧
        (a (if third then 2 else 0)≠a 3 ∧ 1<L.I.Bker F.E false L.I.d ((shift p.1 p.2) (a (if third then 2 else 0))) ((shift p.1 p.2) (a 3))) ∧
        (a 3≠a 4 ∧ L.I.near F.E false ((shift p.1 p.2) (a 3)) ((shift p.1 p.2) (a 4)))),hatMatrixFiveActual F L third χ κ z B₀ a p) := by
  let W := fun i j=>Ww F L false (shift p.1 p.2) (hatMatrixY F L χ p) κ z (Icc L.I.b L.T') i j
  let T := Tw F L false (shift p.1 p.2) (Icc F.α F.θ)
  let U := fun a : Fin 5→Fin N=>hatMatrixFiveActual F L third χ κ z B₀ a p
  let A := Finset.univ.filter (fun a : Fin 5→Fin N=>Function.Injective a ∧ a 0∈S ∧ a 1∈S ∧ a 2∈S ∧ a 3∈S₀ ∧ a 4∈S₀)
  let B := A.filter (fun a=>L.I.near F.E false ((shift p.1 p.2) (a 3)) ((shift p.1 p.2) (a 4)))
  let Light := fun a : Fin 5→Fin N=>L.I.Bker F.E false L.I.d ((shift p.1 p.2) (a (if third then 2 else 0))) ((shift p.1 p.2) (a 3))≤1
  have hEq : matrixTripleSum S W T (fun i j k=>∑ l∈((S₀.erase i).erase j).erase k,∑ n∈(((S₀.erase i).erase j).erase k).erase l,
      L.I.Bker F.E false L.I.d ((shift p.1 p.2) (if third then k else i)) ((shift p.1 p.2) l)*bn F L false (shift p.1 p.2) S₀ l n)=∑ a∈A,U a := by
    unfold A
    rw [matrix_five_nested S₀ S]
    unfold matrixTripleSum
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro k hk
    dsimp only
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    obtain ⟨hji,hjS⟩ := Finset.mem_erase.mp hj
    obtain ⟨hkj,hk'⟩ := Finset.mem_erase.mp hk
    obtain ⟨hki,hkS⟩ := Finset.mem_erase.mp hk'
    obtain ⟨hlk,hl'⟩ := Finset.mem_erase.mp hl
    obtain ⟨hlj,hl''⟩ := Finset.mem_erase.mp hl'
    obtain ⟨hli,hlS⟩ := Finset.mem_erase.mp hl''
    obtain ⟨hnl,hn'⟩ := Finset.mem_erase.mp hn
    obtain ⟨hnk,hn''⟩ := Finset.mem_erase.mp hn'
    obtain ⟨hnj,hn'''⟩ := Finset.mem_erase.mp hn''
    obtain ⟨hni,hnS⟩ := Finset.mem_erase.mp hn'''
    unfold U
    rw [hat_matrix_five_actual_eq F L third χ p κ z B₀ S₀ hp i j k l n
      ((matrix_five_injective i j k l n).mpr ⟨hji.symm,hki.symm,hli.symm,hni.symm,hkj.symm,hlj.symm,hnj.symm,hlk.symm,hnk.symm,hnl.symm⟩)
      (hS hi) (hS hjS) hlS hnS hnl.symm hu (fun hf=>(hmask i hi j hjS hf).2)]
    ring
  rw [hEq]
  have hB : ∑ a∈A,U a=∑ a∈B,U a := by
    unfold B
    rw [Finset.sum_filter (fun a : Fin 5→Fin N=>L.I.near F.E false ((shift p.1 p.2) (a 3)) ((shift p.1 p.2) (a 4)))]
    apply Finset.sum_congr rfl
    intro a ha
    by_cases hh : L.I.near F.E false ((shift p.1 p.2) (a 3)) ((shift p.1 p.2) (a 4))
    · simp [hh]
    · have hzero : U a=0 := by
        unfold U hatMatrixFiveActual hatMatrixProbeTuple hatMatrixActualWeight matrixFiveAux matrixFiveWeight matrixNearPrice
        simp only [hatMatrixPhysical]
        split_ifs <;> simp_all [Step.near,shift]
      simp [hh,hzero]
  rw [hB,←Finset.sum_filter_add_sum_filter_not B Light U]
  apply add_le_add
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _=>hU a)
    intro a ha
    obtain ⟨hb,hlight⟩ := Finset.mem_filter.mp ha
    obtain ⟨haA,hnear⟩ := Finset.mem_filter.mp hb
    obtain ⟨hinj,ha0,ha1,ha2,ha3,ha4⟩ := (Finset.mem_filter.mp haA).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,ha0,ha1,ha2,⟨?_,hlight⟩,?_,hnear⟩
    · intro i
      fin_cases i <;> first | exact hS ha0 | exact hS ha1 | exact hS ha2 | exact ha3 | exact ha4
    · intro h
      have he := hinj h
      cases third <;> simp at he
    · exact fun h=> (by decide : (3:Fin 5)≠4) (hinj h)
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _=>hU a)
    intro a ha
    obtain ⟨hb,hlight⟩ := Finset.mem_filter.mp ha
    obtain ⟨haA,hnear⟩ := Finset.mem_filter.mp hb
    obtain ⟨hinj,ha0,ha1,ha2,ha3,ha4⟩ := (Finset.mem_filter.mp haA).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,ha0,ha1,ha2,⟨?_,lt_of_not_ge hlight⟩,?_,hnear⟩
    · intro i
      fin_cases i <;> first | exact hS ha0 | exact hS ha1 | exact hS ha2 | exact ha3 | exact ha4
    · intro h
      have he := hinj h
      cases third <;> simp at he
    · exact fun h=> (by decide : (3:Fin 5)≠4) (hinj h)

end ChaosF.Proofs
