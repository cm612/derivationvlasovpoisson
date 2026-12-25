module
public import ChaosF.Section7.Proofs.CurShiftPairCombined
public import ChaosF.Section7.Proofs.CurShiftPriceDegree
public import ChaosF.Section7.Proofs.CurShiftLocalKernels
public import ChaosF.Section7.Proofs.CurShiftStarTrim

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical
set_option backward.isDefEq.respectTransparency false

/-- A local edge restricted to retained receivers and distinct source
labels. The destination of a force edge need not be retained. -/
noncomputable def curRow (N : ℕ) (S : Finset (Fin N)) (K : Fin N→Fin N→ℝ) (i j : Fin N) : ℝ :=
  if i∈S ∧ i≠j then K i j else 0

noncomputable def curFineMatrix (F : Pred) {N : ℕ} (L : Restart N) (χ : ℝ→ℝ)
    (B r c : ℝ) (f : Bool) (p : Config N×(Fin N→Pos)) (S : Finset (Fin N)) (i j : Fin N) : ℝ :=
  if i∈S ∧ j∈S ∧ i≠j ∧ curShiftFine F L χ B r f p i j then c else 0

theorem cur_row_nonneg {N : ℕ} (S : Finset (Fin N)) (K : Fin N→Fin N→ℝ)
    (hK : ∀ i j,0≤K i j) : ∀ i j,0≤curRow N S K i j := by
  intro i j
  unfold curRow
  split_ifs <;> first | exact hK _ _ | exact le_rfl

theorem cur_row_sum {N : ℕ} (S : Finset (Fin N)) (K : Fin N→Fin N→ℝ) (D : ℝ) (hD : 0≤D)
    (hr : ∀ i∈S,∑ j∈Finset.univ.erase i,K i j≤D)
    (hc : ∀ j,∑ i∈S.erase j,K i j≤D) :
    (∀ i,∑ j,curRow N S K i j≤D) ∧ ∀ j,∑ i,curRow N S K i j≤D := by
  classical
  refine ⟨?_,?_⟩
  · intro i
    by_cases hi : i∈S
    · unfold curRow
      simp only [hi,true_and]
      have he : (Finset.univ.filter fun j : Fin N=>i≠j)=Finset.univ.erase i := by ext j; simp [ne_comm]
      rw [←Finset.sum_filter,he]
      exact hr i hi
    · have H (j : Fin N) : curRow N S K i j=0 := by simp [curRow,hi]
      simp only [H,Finset.sum_const_zero]
      exact hD
  · intro j
    unfold curRow
    rw [←Finset.sum_filter]
    have he : (Finset.univ.filter fun i : Fin N=>i∈S ∧ i≠j)=S.erase j := by ext i; simp [and_comm]
    rw [he]
    exact hc j

/-- A degree bound is a weighted row bound at any scalar price. -/
theorem cur_degree_weight {N : ℕ} (Q : Fin N→Fin N→Prop) (c D : ℝ) (hc : 0≤c)
    (hr : ∀ i,((Finset.univ.filter (Q i)).card:ℝ)≤D)
    (hcol : ∀ j,((Finset.univ.filter (fun i=>Q i j)).card:ℝ)≤D) :
    (∀ i,(∑ j,if Q i j then c else 0)≤D*c) ∧
    ∀ j,(∑ i,if Q i j then c else 0)≤D*c := by
  classical
  constructor
  · intro i
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hr i) hc
  · intro j
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hcol j) hc

/-- The constant dummy source has total weight one after deleting
the two actual endpoints. -/
theorem cur_dummy_sum {N : ℕ} (hN : 3≤N) (i j : Fin N) (hij : i≠j) :
    (∑ _k∈(Finset.univ.erase i).erase j, ((N:ℝ)-2)⁻¹)=1 := by
  have hj : j∈Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩
  have hc : ((Finset.univ.erase i).erase j).card=N-2 := by
    rw [Finset.card_erase_of_mem hj,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
    omega
  rw [Finset.sum_const,nsmul_eq_mul,hc,Nat.cast_sub (by omega)]
  have H : (N:ℝ)≠2 := by exact_mod_cast (show N≠2 by omega)
  simp [sub_ne_zero.mpr H]

theorem cur_dummy_rows {N : ℕ} (hN : 3≤N) (S : Finset (Fin N)) :
    (∀ i,∑ j,curRow N S (fun _ _=>((N:ℝ)-2)⁻¹) i j≤3) ∧
    ∀ j,∑ i,curRow N S (fun _ _=>((N:ℝ)-2)⁻¹) i j≤3 := by
  have hn : (3:ℝ)≤N := by exact_mod_cast hN
  have hd : 0<(N:ℝ)-2 := by linarith
  apply cur_row_sum S _ 3 (by norm_num)
  · intro i hi
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin,Nat.cast_sub (by omega)]
    rw [←div_eq_mul_inv,div_le_iff₀ hd]
    norm_num
    linarith
  · intro j
    rw [Finset.sum_const,nsmul_eq_mul]
    have H : (S.erase j).card≤N := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    refine (mul_le_mul_of_nonneg_right (show ((S.erase j).card:ℝ)≤N from by exact_mod_cast H) (inv_nonneg.mpr hd.le)).trans ?_
    rw [←div_eq_mul_inv,div_le_iff₀ hd]
    linarith

end ChaosF.Proofs
