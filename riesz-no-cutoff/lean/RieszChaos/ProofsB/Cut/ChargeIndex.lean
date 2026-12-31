module

public import RieszChaos.ProofsB.Cut.ChargeWeight
public import RieszChaos.ProofsB.Cut.RowPositive
public import RieszChaos.ProofsB.Cut.ChargeMoment

@[expose] public section
namespace RieszChaos.ProofsB
open Finset Set MeasureTheory

variable {N : ℕ}

def cut_charge_factors (p : CutRowPair N) := cut_twoVisitFactors p.1 p.2

abbrev CutChargeIndex (N : ℕ) := Σ p : CutRowPair N, Σ e : ↥(cut_charge_factors p),
  ↥((cut_charge_factors p).erase e.val)

def cut_charge_flip (N : ℕ) : CutChargeIndex N ≃ CutChargeIndex N where
  toFun a := ⟨a.1,⟨a.2.2,(mem_erase.mp a.2.2.property).2⟩,
    ⟨a.2.1,mem_erase.mpr ⟨(mem_erase.mp a.2.2.property).1.symm,a.2.1.property⟩⟩⟩
  invFun a := ⟨a.1,⟨a.2.2,(mem_erase.mp a.2.2.property).2⟩,
    ⟨a.2.1,mem_erase.mpr ⟨(mem_erase.mp a.2.2.property).1.symm,a.2.1.property⟩⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

def cut_charge_marks (a : CutChargeIndex N) : Finset (Fin N) :=
  {a.1.1,a.1.2.val,a.2.1.val.1,a.2.2.val.1}

def cut_charge_first (a : CutChargeIndex N) : Finset (Fin N) :=
  {a.1.1,a.1.2.val,a.2.1.val.1}

noncomputable def cut_charge_piece (D : CutTrial) (n : ℕ) (s : ℝ)
    (a : CutChargeIndex N) (Z : Config N) :=
  ((N:ℝ)⁻¹ * cut_row_late D n N s a.1.1 a.1.2 Z) *
    cut_charge_weight (cut_charge_factors a.1) (cut_twoVisitS D.row a.1.1 a.1.2 Z)
      a.2.1 a.2.2

theorem cut_charge_flip_eq (D : CutTrial) (n : ℕ) (s : ℝ) (a : CutChargeIndex N) (Z : Config N) :
    cut_charge_piece D n s (cut_charge_flip N a) Z = cut_charge_piece D n s a Z := by
  unfold cut_charge_piece cut_charge_weight
  dsimp [cut_charge_flip]
  rw [mul_comm (cut_twoVisitS _ _ _ _ a.2.2.val)]

theorem cut_charge_nonneg (D : CutTrial) (n : ℕ) (s : ℝ) (a : CutChargeIndex N) (Z : Config N) :
    0 ≤ cut_charge_piece D n s a Z := by
  have hs (e) : 0 ≤ cut_twoVisitS D.row a.1.1 a.1.2 Z e := by
    unfold cut_twoVisitS switchS; split <;> norm_num
  unfold cut_charge_piece cut_charge_weight
  have hl : 0 ≤ cut_row_late D n N s a.1.1 a.1.2 Z := integral_nonneg fun _ => abs_nonneg _
  exact mul_nonneg (by positivity) (div_nonneg (mul_nonneg (hs _) (hs _))
    (add_nonneg zero_le_one (sum_nonneg fun e _ => hs e)))

theorem cut_charge_sum_eq (f : CutRowPair N → (Fin N × Bool) → (Fin N × Bool) → ℝ) :
    (∑ a : CutChargeIndex N, f a.1 a.2.1 a.2.2) =
      ∑ p : CutRowPair N, ∑ e ∈ cut_charge_factors p, ∑ d ∈ (cut_charge_factors p).erase e,
        f p e d := by
  unfold CutChargeIndex
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_sigma,← sum_coe_sort (cut_charge_factors p)]
  refine sum_congr rfl fun e _ => ?_
  rw [← sum_coe_sort ((cut_charge_factors p).erase e.val)]

end RieszChaos.ProofsB
