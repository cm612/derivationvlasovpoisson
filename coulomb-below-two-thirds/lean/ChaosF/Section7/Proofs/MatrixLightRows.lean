module
public import ChaosF.Section7.Proofs.MatrixLightIncidence
public import ChaosF.Section7.Proofs.MatrixStepKernel
public import ChaosF.Section7.Proofs.MatrixNearMean

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- A matrix restricted to both endpoints of a frozen list, with
zero diagonal. The ambient universe remains unchanged. -/
noncomputable def matrixRowMask {V : Type*} [DecidableEq V] (S : Finset V) (A : V→V→ℝ)
    (i j : V) : ℝ := if i∈S ∧ j∈S.erase i then A i j else 0

theorem matrix_mask_nonneg {V : Type*} [DecidableEq V] (S : Finset V) (A : V→V→ℝ)
    (hA : ∀ i j,0≤A i j) (i j : V) : 0≤matrixRowMask S A i j := by
  unfold matrixRowMask
  split_ifs <;> first | exact hA i j | exact le_rfl

theorem matrix_mask_symm {V : Type*} [DecidableEq V] (S : Finset V) (A : V→V→ℝ)
    (hA : ∀ i j,A i j=A j i) (i j : V) : matrixRowMask S A i j=matrixRowMask S A j i := by
  unfold matrixRowMask
  have he : (i∈S ∧ j∈S.erase i)↔(j∈S ∧ i∈S.erase j) := by
    simp only [Finset.mem_erase,ne_comm (a:=j) (b:=i)]
    tauto
  by_cases h : i∈S ∧ j∈S.erase i
  · rw [ite_eq_left h,ite_eq_left (he.mp h),hA i j]
  · rw [ite_eq_right h,ite_eq_right (fun H=>h (he.mpr H))]

theorem matrix_mask_row {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) (A : V→V→ℝ)
    (K : ℝ) (hK : 0≤K) (hrow : ∀ i∈S,∑ j∈S.erase i,A i j≤K) (i : V) :
    ∑ j,matrixRowMask S A i j≤K := by
  unfold matrixRowMask
  by_cases hi : i∈S
  · simp only [hi,true_and,←Finset.sum_filter]
    rw [Finset.filter_mem_eq_inter,Finset.univ_inter]
    exact hrow i hi
  · simp [hi,hK]

theorem matrix_mask_col {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) (A : V→V→ℝ)
    (K : ℝ) (hK : 0≤K) (hcol : ∀ j∈S,∑ i∈S.erase j,A i j≤K) (j : V) :
    ∑ i,matrixRowMask S A i j≤K := by
  have he (i : V) : matrixRowMask S A i j=matrixRowMask S (fun x y=>A y x) j i := by
    unfold matrixRowMask
    have he' : (i∈S ∧ j∈S.erase i)↔(j∈S ∧ i∈S.erase j) := by
      simp only [Finset.mem_erase,ne_comm (a:=j) (b:=i)]
      tauto
    by_cases h : i∈S ∧ j∈S.erase i
    · rw [ite_eq_left h,ite_eq_left (he'.mp h)]
    · rw [ite_eq_right h,ite_eq_right (fun H=>h (he'.mpr H))]
  simp_rw [he]
  exact matrix_mask_row S _ K hK hcol j

/-- Uniform entry bound for a near price in the frozen list. It
uses the original square-price clause, not a hypothesis on displacements. -/
theorem matrix_near_entry {N : ℕ} (F : Pred) (L : Restart N) (back : Bool)
    (Z : Config N) (S₀ : Finset (Fin N)) (Λ : ℝ) (hN : 2≤N)
    {ΛL : ℝ} (hL : L.Ok F ΛL) (hprices : L.I.Prices F.E back Λ S₀ Z)
    (i j : Fin N) (hi : i∈S₀) (hj : j∈S₀) (hne : i≠j) :
    matrixNearPrice L.I F.E back (Z i) (Z j)≤2*logScale N*Real.sqrt (L.I.h/likelihoodScale N) := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hp : 0<likelihoodScale N := Real.rpow_pos_of_pos hn _
  have hlog : 1≤logScale N := prc_logScale_ge_one hN
  obtain ⟨ht,hth,_,_,_,_⟩ := pth_prop_time hN L hL.level
  have hh : 0<L.I.h := ht.trans_le hth
  have hI : L.I.Scales := by
    rcases hL.level with h|h
    · exact Or.inr (Or.inl ⟨h.1,h.2.1⟩)
    · exact Or.inl ⟨h.1,h.2.1⟩
  unfold matrixNearPrice
  split_ifs with h
  swap
  · positivity
  have hpr : L.I.pr F.E back (Z i) (Z j)≤L.I.h := h.2.2.trans (square_dPlus_le_h L.I hN hI)
  have hpu : L.I.pu F.E back (Z i) (Z j)≤2*logScale N^2 :=
    prc_cell_pu_le F.E L.I back _ _ hlog hh hpr h.1 h.2.1
  have hr : 0<L.I.pr F.E back (Z i) (Z j) :=
    (Real.rpow_pos_of_pos hn _).trans_le (prc_cell_pr_ge_eps L.I F.E back _ _ hL.order)
  have hu : 0<L.I.pu F.E back (Z i) (Z j) := (div_pos hr hh).trans_le (le_max_right _ _)
  have H := (div_le_iff₀ hu).mp (hprices.max₁ i hi j hj hne h.2.2)
  have hq : L.I.pb F.E back (Z i) (Z j)^2≤4*logScale N^2*(L.I.h/likelihoodScale N) := by
    calc
      _≤L.I.h/likelihoodScale N*L.I.pu F.E back (Z i) (Z j) := H
      _≤L.I.h/likelihoodScale N*(2*logScale N^2) := mul_le_mul_of_nonneg_left hpu (div_nonneg hh.le hp.le)
      _≤_ := by nlinarith [mul_nonneg (sq_nonneg (logScale N)) (div_nonneg hh.le hp.le)]
  have hEq : (2*logScale N*Real.sqrt (L.I.h/likelihoodScale N))^2=4*logScale N^2*(L.I.h/likelihoodScale N) := by
    rw [mul_pow,Real.sq_sqrt (div_nonneg hh.le hp.le)]
    ring
  exact le_of_sq_le_sq (hq.trans_eq hEq.symm) (by positivity)

/-- Weighted near row on the original list S₀. -/
theorem matrix_near_row {N : ℕ} (F : Pred) (L : Restart N) (back : Bool)
    (Z : Config N) (S₀ : Finset (Fin N)) (Λ : ℝ) (hΛ : 0≤Λ) (hN : 2≤N)
    {ΛL : ℝ} (hL : L.Ok F ΛL) (hprices : L.I.Prices F.E back Λ S₀ Z)
    (i : Fin N) (hi : i∈S₀) :
    ∑ j∈S₀.erase i,matrixNearPrice L.I F.E back (Z i) (Z j)≤
      Λ*(2*logScale N*Real.sqrt (L.I.h/likelihoodScale N)) := by
  obtain ⟨ht,hth,_,_,_,_⟩ := pth_prop_time hN L hL.level
  have hh := ht.trans_le hth
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hp : 0<likelihoodScale N := Real.rpow_pos_of_pos hn _
  have hlog := prc_logScale_ge_one hN
  let A := (S₀.erase i).filter (fun j=>L.I.near F.E back (Z i) (Z j))
  let U := 2*logScale N*Real.sqrt (L.I.h/likelihoodScale N)
  have hU : 0≤U := by unfold U; positivity
  have he : (∑ j∈S₀.erase i,matrixNearPrice L.I F.E back (Z i) (Z j))=
    ∑ j∈A,matrixNearPrice L.I F.E back (Z i) (Z j) := by
    unfold A
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hj' : L.I.near F.E back (Z i) (Z j)
    · simp [hj']
    · have hn' : ¬ L.I.pr F.E back (Z i) (Z j)≤dPlus L.I.h N := hj'
      have hguard : ¬(‖(Z i).2‖≤logScale N^2 ∧ ‖(Z j).2‖≤logScale N^2 ∧ L.I.pr F.E back (Z i) (Z j)≤dPlus L.I.h N) := fun h=>hn' h.2.2
      rw [ite_eq_right hj',matrixNearPrice,ite_eq_right hguard]
  rw [he]
  calc
    _≤∑ _j∈A,U := Finset.sum_le_sum fun j hj=>matrix_near_entry F L back Z S₀ Λ hN hL hprices i j hi
      (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).2 (Ne.symm (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).1)
    _=(A.card:ℝ)*U := by rw [Finset.sum_const,nsmul_eq_mul]
    _≤_ := mul_le_mul_of_nonneg_right (hprices.degree i hi) hU

theorem matrix_fine_symm {N : ℕ} (F : Pred) (L : Restart N) (back : Bool)
    (Z : Config N) (κ z : ℝ) (i j : Fin N) :
    Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j ↔
    Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') j i := by
  have h (i j : Fin N) :
      Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j →
      Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') j i := by
    rintro ⟨hne,hf⟩
    refine ⟨Ne.symm hne,?_⟩
    exact arr_probe_reverse F (L.I.from' back) L.I.b L.T' κ z i j hf
  exact ⟨h i j,h j i⟩

theorem matrix_fine_weight_symm {N : ℕ} (F : Pred) (L : Restart N) (back : Bool)
    (Z : Config N) (κ z : ℝ) (i j : Fin N) :
    Ww F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j=
    Ww F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') j i := by
  unfold Ww
  have h := matrix_fine_symm F L back Z κ z i j
  by_cases hi : Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j
  · rw [ite_eq_left hi,ite_eq_left (h.mp hi)]
  · rw [ite_eq_right hi,ite_eq_right (fun H=>hi (h.mpr H))]

theorem matrix_fine_weight_row {N : ℕ} (F : Pred) (L : Restart N) (back : Bool)
    (Z : Config N) (κ z Λ : ℝ) (S : Finset (Fin N)) (i : Fin N)
    (hdeg : (((S.erase i).filter (Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i)).card:ℝ)≤Λ) :
    ∑ j∈S.erase i,Ww F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j≤Λ*(charge N/z^2) := by
  unfold Ww
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hdeg (div_nonneg (by unfold charge; positivity) (sq_nonneg _))

theorem matrix_theta_symm (F : Pred) (N : ℕ) (s : ℝ) (z w : Phase) :
    matrixTheta F N s z w=matrixTheta F N s w z := by
  unfold matrixTheta coarseB
  simp only [norm_sub_rev]

theorem matrix_near_symm {N : ℕ} (I : Step N) (E : Env) (back : Bool) (z w : Phase) :
    matrixNearPrice I E back z w=matrixNearPrice I E back w z := by
  have hr : I.pr E back z w=I.pr E back w z := by unfold Step.pr; simp only [norm_sub_rev]
  have hu : I.pu E back z w=I.pu E back w z := by unfold Step.pu; rw [hr,norm_sub_rev]
  unfold matrixNearPrice Step.pb
  by_cases h : ‖z.2‖≤logScale N^2 ∧ ‖w.2‖≤logScale N^2 ∧ I.pr E back z w≤dPlus I.h N
  · have h' : ‖w.2‖≤logScale N^2 ∧ ‖z.2‖≤logScale N^2 ∧ I.pr E back w z≤dPlus I.h N :=
      ⟨h.2.1,h.1,hr ▸ h.2.2⟩
    rw [ite_eq_left h,ite_eq_left h',hr,hu]
  · have h' : ¬(‖w.2‖≤logScale N^2 ∧ ‖z.2‖≤logScale N^2 ∧ I.pr E back w z≤dPlus I.h N) :=
      fun H=>h ⟨H.2.1,H.1,hr.symm ▸ H.2.2⟩
    rw [ite_eq_right h,ite_eq_right h']

end ChaosF.Proofs
