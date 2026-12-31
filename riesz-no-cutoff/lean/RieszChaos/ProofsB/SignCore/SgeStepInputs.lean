module

public import RieszChaos.ProofsB.SignCore.SgeStepWeight

/-! # Finite-budget package of the graph inputs -/
@[expose] public section

open Finset

namespace RieszChaos.ProofsB

/-- G1, smallness of connected edge sets with at least two required vertices. -/
def SgeG1 : Prop :=
  ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V]
    {ω : Sym2 V → ℝ} {ρ : ℝ}, SgwEdge ω ρ → ρ ≤ 1 → ∀ A : Finset V, 2 ≤ A.card →
      sgwAn ω m A ≤ C * ρ

/-- G2, monotonicity of the edge budget and of the required vertices. -/
def SgeG2 : Prop :=
  ∀ {V : Type} [Fintype V] {ω : Sym2 V → ℝ} (h0 : ∀ e, 0 ≤ ω e) {m n : ℕ}
    (hmn : m ≤ n) {A B : Finset V} (hAB : A ⊆ B) (h1 : sgwAn ω m B ≤ 1),
    0 ≤ sgwAn ω m B ∧ sgwAn ω m B ≤ sgwAn ω n A

/-- G3, joining at a common vertex. -/
def SgeG3 : Prop :=
  ∀ m n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V]
    {ω : Sym2 V → ℝ}, (∀ e, 0 ≤ ω e ∧ ω e ≤ 1) → ∀ A B : Finset V, (A ∩ B).Nonempty →
      sgwAn ω m A * sgwAn ω n B ≤ C * sgwAn ω (m+n) (A ∪ B)

/-- G4, attaching a summed neighbour. -/
def SgeG4 : Prop :=
  ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V]
    {ω : Sym2 V → ℝ} {ρ : ℝ}, SgwEdge ω ρ → ρ ≤ 1 → (∀ A, sgwAn ω m A ≤ 1) →
      ∀ (p : V) (A : Finset V), ∑ q ∈ univ.erase p, ω s(p,q) * sgwAn ω m (insert q A)
        ≤ C * sgwAn ω (m+1) (insert p A)

theorem sge_sgw_nonneg {V : Type*} [Fintype V] {ω : Sym2 V → ℝ}
    (hω : ∀ e, 0 ≤ ω e) (m : ℕ) (A : Finset V) : 0 ≤ sgwAn ω m A := by
  classical
  unfold sgwAn
  split_ifs with h
  · norm_num
  · apply Finset.sum_nonneg
    intro G _
    split_ifs
    · exact Finset.prod_nonneg (fun e _ => hω e)
    · exact le_rfl

set_option maxHeartbeats 600000 in
/-- For a fixed derivative budget one can choose a common multiplication
and summation constant and a common row threshold, all independent of the label type. -/
theorem sge_step_weights_of_G (g1 : SgeG1) (g2 : SgeG2) (g3 : SgeG3) (g4 : SgeG4)
    (M : ℕ) : ∃ ε C D : ℝ, 0 < ε ∧ 0 ≤ D ∧ ∀ {V : Type} [Fintype V] [DecidableEq V]
    {ω : Sym2 V → ℝ} {ρ : ℝ}, SgwEdge ω ρ → ρ ≤ ε → SgeStepWeights ω M C D := by
  classical
  unfold SgeG1 at g1
  unfold SgeG3 at g3
  unfold SgeG4 at g4
  choose a ha using g1
  choose b hb using g3
  choose c hc using g4
  let A := 1 + ∑ i ∈ range (M+1), a i
  let B := 1 + ∑ i ∈ range (M+1), ∑ j ∈ range (M+1), b i j
  let C := ∑ i ∈ range (M+1), c i
  have hA : 1 ≤ A := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => (ha i).1)
  have hB : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => (hb i j).1)
  have hC : 0 ≤ C := Finset.sum_nonneg (fun i _ => (hc i).1)
  have hAp := zero_lt_one.trans_le hA
  refine ⟨A⁻¹, B, C, inv_pos.2 hAp, hC, fun {V} _ _ {ω} {ρ} hw hr => ?_⟩
  have hr' : ρ ≤ 1 := hr.trans (inv_le_one_of_one_le₀ hA)
  have han (i : ℕ) (hi : i ≤ M) (E : Finset V) : sgwAn ω i E ≤ 1 := by
    by_cases hE : E.card ≤ 1
    · simp [sgwAn, hE]
    · have haA : a i ≤ A := (Finset.single_le_sum (fun j _ => (ha j).1)
        (mem_range.2 (Nat.lt_succ_of_le hi))).trans (by
          dsimp [A]
          exact le_add_of_nonneg_left zero_le_one)
      calc
        _ ≤ a i * ρ := (ha i).2 hw hr' E (by omega)
        _ ≤ a i * A⁻¹ := mul_le_mul_of_nonneg_left hr (ha i).1
        _ ≤ A * A⁻¹ := mul_le_mul_of_nonneg_right haA (inv_nonneg.2 hAp.le)
        _ = 1 := mul_inv_cancel₀ hAp.ne'
  refine ⟨hw.nonneg, sge_sgw_nonneg hw.nonneg, hB, ?_, ?_, ?_⟩
  · intro m n X Y hmn hn hXY
    exact (g2 hw.nonneg hmn hXY (han m (hmn.trans hn) Y)).2
  · intro m n X Y hmn hXY
    have hm : m ∈ range (M+1) := mem_range.2 (Nat.lt_succ_of_le ((Nat.le_add_right m n).trans hmn))
    have hn : n ∈ range (M+1) := mem_range.2 (Nat.lt_succ_of_le ((Nat.le_add_left n m).trans hmn))
    have hle : b m n ≤ B :=
      ((Finset.single_le_sum (fun j _ => (hb m j).1) hn).trans
        (Finset.single_le_sum (fun i _ => Finset.sum_nonneg (fun j _ => (hb i j).1)) hm)).trans
        (le_add_of_nonneg_left zero_le_one)
    exact ((hb m n).2 (fun e => ⟨hw.nonneg e, hw.le_one e⟩) X Y hXY).trans
      (mul_le_mul_of_nonneg_right hle (sge_sgw_nonneg hw.nonneg _ _))
  · intro m hm p X
    have hmM : m ≤ M := (Nat.le_succ m).trans hm
    have hcC : c m ≤ C := Finset.single_le_sum (fun i _ => (hc i).1)
      (mem_range.2 (Nat.lt_succ_of_le hmM))
    exact ((hc m).2 hw hr' (han m hmM) p X).trans
      (mul_le_mul_of_nonneg_right hcC (sge_sgw_nonneg hw.nonneg _ _))

#print axioms sge_sgw_nonneg
#print axioms sge_step_weights_of_G

end RieszChaos.ProofsB
