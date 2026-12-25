module
public import ChaosF.Section7.Proofs.MatrixActualIndex
public import ChaosF.Section7.Proofs.MatrixSmallPrice

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory S6 S7 Classical
set_option backward.isDefEq.respectTransparency false

noncomputable def matrixTripleSum {V : Type*} [DecidableEq V] (S : Finset V)
    (W T : V→V→ℝ) (H : V→V→V→ℝ) :=
  ∑ i∈S,∑ j∈S.erase i,∑ k∈(S.erase i).erase j,W i j*T i k*H i j k

theorem matrix_triple_sum_mono {V : Type*} [DecidableEq V] (S : Finset V)
    (W T : V→V→ℝ) (hW : ∀ i j,0≤W i j) (hT : ∀ i j,0≤T i j)
    (H H' : V→V→V→ℝ)
    (h : ∀ i∈S,∀ j∈S.erase i,∀ k∈(S.erase i).erase j,H i j k≤H' i j k) :
    matrixTripleSum S W T H≤matrixTripleSum S W T H' :=
  Finset.sum_le_sum fun i hi=>Finset.sum_le_sum fun j hj=>Finset.sum_le_sum fun k hk=>
    mul_le_mul_of_nonneg_left (h i hi j hj k hk) (mul_nonneg (hW _ _) (hT _ _))

theorem matrix_triple_sum_add {V : Type*} [DecidableEq V] (S : Finset V)
    (W T : V→V→ℝ) (H H' : V→V→V→ℝ) :
    matrixTripleSum S W T (fun i j k=>H i j k+H' i j k)=matrixTripleSum S W T H+matrixTripleSum S W T H' := by
  unfold matrixTripleSum
  simp_rw [mul_add,Finset.sum_add_distrib]

theorem matrix_triple_sum_scale {V : Type*} [DecidableEq V] (S : Finset V)
    (W T : V→V→ℝ) (H : V→V→V→ℝ) (c : ℝ) :
    matrixTripleSum S W T (fun i j k=>c*H i j k)=c*matrixTripleSum S W T H := by
  unfold matrixTripleSum
  simp_rw [show ∀ i j k,W i j*T i k*(c*H i j k)=c*(W i j*T i k*H i j k) by intros;ring,←Finset.mul_sum]

theorem matrix_triple_sum_nested {V : Type*} [DecidableEq V] (S : Finset V)
    (W T : V→V→ℝ) (H : V→V→V→ℝ) :
    matrixTripleSum S W T H=∑ i∈S,∑ j∈S.erase i,W i j*∑ k∈(S.erase i).erase j,T i k*H i j k := by
  unfold matrixTripleSum
  simp_rw [mul_assoc,←Finset.mul_sum]

theorem matrix_triple_sum_one {V : Type*} [DecidableEq V] (S : Finset V)
    (W T : V→V→ℝ) (c : ℝ) :
    matrixTripleSum S W T (fun _ _ _=>c)=c*matrixTripleSum S W T (fun _ _ _=>1) := by
  simpa only [mul_one] using matrix_triple_sum_scale S W T (fun _ _ _=>1) c

theorem matrix_triple_selected {N : ℕ} (F : Pred) (L : Restart N) (back : Bool)
    (Z : Config N) (κ z : ℝ) (S O : Finset (Fin N))
    (hspeed : ∀ i∈S,‖(Z i).2‖≤logScale N^2) (hSO : ∀ i∈S,i∉O)
    (hU : ∀ a,0≤matrixTripleActual F L back κ z a Z) :
    matrixTripleSum S (fun i j=>Ww F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j)
      (Tw F L back Z (Icc F.α F.θ)) (fun _ _ _=>1)≤
      ∑ a∈Finset.univ.filter (fun a : Fin 3→Fin N=>∀ i,a i∉O),matrixTripleActual F L back κ z a Z := by
  have hEq : matrixTripleSum S (fun i j=>Ww F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j)
      (Tw F L back Z (Icc F.α F.θ)) (fun _ _ _=>1)=
      ∑ a∈Finset.univ.filter (fun a : Fin 3→Fin N=>Function.Injective a ∧ ∀ i,a i∈S),
        matrixTripleActual F L back κ z a Z := by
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
    rw [matrix_triple_actual_eq F L back Z κ z i j k
      (matrix_triple_injective i j k |>.mpr ⟨hji.symm,hki.symm,hkj.symm⟩) (hspeed i hi) (hspeed j hjS),mul_one]
  rw [hEq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun a ha=>Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,fun r=>hSO _ ((Finset.mem_filter.mp ha).2.2 r)⟩) (fun a _ _=>hU a)

theorem matrix_four_selected {N : ℕ} (F : Pred) (L : Restart N) (back : Bool)
    (Z : Config N) (κ z : ℝ) (S₀ S : Finset (Fin N)) {Λ : ℝ}
    (hp : L.I.Prices F.E back Λ S₀ Z) (hS : S⊆S₀)
    (hU : ∀ a,0≤matrixFourActual F L back κ z a Z) :
    matrixTripleSum S (fun i j=>Ww F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j)
      (Tw F L back Z (Icc F.α F.θ))
      (fun i j k=>∑ l∈((S₀.erase i).erase j).erase k,bn F L back Z S₀ j l)≤
      ∑ a∈Finset.univ.filter (fun a : Fin 4→Fin N=>
        (∀ q,a q∈S₀) ∧ a 0∈S ∧ a 1∈S ∧ a 2∈S ∧
        (a 0≠a 3 ∧ L.I.near F.E back (Z (a 0)) (Z (a 3)))),matrixFourActual F L back κ z a Z := by
  let W := fun i j=>Ww F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j
  let T := Tw F L back Z (Icc F.α F.θ)
  let U := fun a : Fin 4→Fin N=>matrixFourActual F L back κ z a Z
  let A := Finset.univ.filter (fun a : Fin 4→Fin N=>Function.Injective a ∧ a 0∈S ∧ a 1∈S ∧ a 2∈S ∧ a 3∈S₀)
  let B := A.filter (fun a=>L.I.near F.E back (Z (a 0)) (Z (a 3)))
  have hEq : matrixTripleSum S W T (fun i j k=>∑ l∈((S₀.erase i).erase j).erase k,bn F L back Z S₀ j l)=∑ a∈A,U a := by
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
    rw [matrix_four_actual_eq F L back Z κ z S₀ hp i j k l
      (matrix_four_injective j i k l |>.mpr ⟨hij.symm,hkj.symm,hlj.symm,hki.symm,hli.symm,hlk.symm⟩)
      (hS hiS) (hS hj) hlS hlj.symm]
  rw [hEq]
  have hB : ∑ a∈A,U a=∑ a∈B,U a := by
    unfold B
    rw [Finset.sum_filter (fun a : Fin 4→Fin N=>L.I.near F.E back (Z (a 0)) (Z (a 3)))]
    apply Finset.sum_congr rfl
    intro a ha
    by_cases hh : L.I.near F.E back (Z (a 0)) (Z (a 3))
    · simp [hh]
    · have hzero : U a=0 := by
        unfold U matrixFourActual matrixProbeTuple matrixFourAux matrixFourWeight matrixNearPrice
        split_ifs <;> simp_all [Step.near]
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
