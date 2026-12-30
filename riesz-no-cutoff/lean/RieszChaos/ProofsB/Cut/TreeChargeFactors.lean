module

public import RieszChaos.ProofsB.Cut.TreeChargeForest
public import RieszChaos.ProofsB.Cut.TreeChargeOffsets

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory Finset
open scoped ENNReal

variable {N q : ℕ}

def cut_charge_time {f : Fin q → CutChargeIndex N} (u : Fin q → ℝ) :
    CutChargeEdges f → Option ℝ
  | .inl (t,false) => some (u t)
  | .inl (_,true) => none
  | .inr _ => none

noncomputable def cut_charge_fixed (D : CutTrial) (n : ℕ) (s : ℝ) (a : CutChargeIndex N)
    (u : ℝ) (Z : Config N) : ℝ≥0∞ := ENNReal.ofReal |cut_raw D n N s a.1.1 a.1.2 u Z|

noncomputable def cut_charge_visits (D : CutTrial) (a : CutChargeIndex N) (Z : Config N) : ℝ≥0∞ :=
  ENNReal.ofReal (cut_twoVisitS D.row a.1.1 a.1.2 Z a.2.1) *
    ENNReal.ofReal (cut_twoVisitS D.row a.1.1 a.1.2 Z a.2.2)

theorem cut_charge_switch_nonneg (D : CutTrial) (a : CutChargeIndex N)
    (Z : Config N) (e : Fin N × Bool) : 0 ≤ cut_twoVisitS D.row a.1.1 a.1.2 Z e := by
  unfold cut_twoVisitS switchS
  split <;> norm_num

theorem cut_charge_weight_le (D : CutTrial) (n : ℕ) (s : ℝ) (a : CutChargeIndex N)
    (Z : Config N) :
    ENNReal.ofReal (cut_charge_piece D n s a Z) ≤
      ENNReal.ofReal ((N:ℝ)⁻¹) * ENNReal.ofReal (cut_row_late D n N s a.1.1 a.1.2 Z) *
        cut_charge_visits D a Z := by
  have h₁ : 0 ≤ cut_row_late D n N s a.1.1 a.1.2 Z := integral_nonneg fun _ => abs_nonneg _
  have h₂ : 0 ≤ (N:ℝ)⁻¹ := by positivity
  unfold cut_charge_piece cut_charge_visits cut_charge_weight
  rw [← ENNReal.ofReal_mul (cut_charge_switch_nonneg D a Z _),← ENNReal.ofReal_mul h₂,
    ← ENNReal.ofReal_mul (mul_nonneg h₂ h₁)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (mul_nonneg h₂ h₁))
  exact div_le_self (mul_nonneg (cut_charge_switch_nonneg D a Z _)
    (cut_charge_switch_nonneg D a Z _)) (le_add_of_nonneg_right (sum_nonneg fun _ _ =>
      cut_charge_switch_nonneg D a Z _))

theorem cut_charge_triangle_switches (D : CutTrial) (a : CutChargeIndex N)
    (h : a.2.1.val.1 = a.2.2.val.1) (Z : Config N) :
    cut_charge_visits D a Z =
      ENNReal.ofReal (switchS D.row N (Z a.1.2) (Z a.2.1.val.1)) *
      ENNReal.ofReal (switchS D.row N (Z a.2.1.val.1) (Z a.1.1)) := by
  have hne := (Finset.mem_erase.mp a.2.2.property).1
  have hb : a.2.1.val.2 ≠ a.2.2.val.2 :=
    fun e => hne (Prod.ext h.symm e.symm)
  unfold cut_charge_visits cut_twoVisitS cut_twoVisitMark
  rw [← h]
  cases h₁ : a.2.1.val.2 <;> cases h₂ : a.2.2.val.2
  · exact False.elim (hb (h₁.trans h₂.symm))
  · simp only [Bool.false_eq_true,ite_false,ite_true]
    rw [mul_comm,cut_forest_switch_symm D.row N (Z a.1.1)]
  · simp only [Bool.false_eq_true,ite_false,ite_true]
    rw [cut_forest_switch_symm D.row N (Z a.1.1)]
  · exact False.elim (hb (h₁.trans h₂.symm))

set_option maxHeartbeats 550000 in
theorem cut_charge_active_factors (D : CutTrial) (n : ℕ) (s : ℝ)
    (f : Fin q → CutChargeIndex N)
    (hf : Pairwise (fun i j => Disjoint (cut_charge_marks (f i)) (cut_charge_marks (f j))))
    (u : Fin q → ℝ) (Z : Config N) :
    cut_tube_active D n s (cut_charge_forest f hf) (cut_charge_time u) (cut_charge_seed f) Z =
      (∏ a, cut_charge_fixed D n s (f a) (u a) Z) * ∏ a, cut_charge_visits D (f a) Z := by
  classical
  let P (t : Fin q) := cut_charge_fixed D n s (f t) (u t) Z
  let V (t : Fin q) := ENNReal.ofReal (switchS D.row N (Z (f t).2.1.val.1)
    (Z (cut_charge_parent f (.inl (t,true)))))
  let L (t : CutChargeLeaves f) := ENNReal.ofReal (switchS D.row N (Z (f t).2.2.val.1)
    (Z (cut_charge_parent f (.inr t))))
  let J (t : CutChargeTriangle f) := ENNReal.ofReal (switchS D.row N (Z (f t).1.2) (Z (f t).2.1.val.1))
  have hP (t : Fin q) :
      cut_forest_actual D n N s (cut_charge_child f (.inl (t,false)))
        (cut_charge_parent f (.inl (t,false))) (some (u t)) Z = P t :=
    cut_forest_actual_symm D n N s _ _ _ _
  have hV (t : CutChargeTriangle f) : cut_charge_visits D (f t) Z = J t * V t := by
    rw [cut_charge_triangle_switches D _ t.property]
    simp only [V,cut_charge_parent,ite_eq_left t.property]
    rfl
  have hL (t : CutChargeLeaves f) : cut_charge_visits D (f t) Z = V t * L t := by
    simp only [cut_charge_visits,cut_twoVisitS,V,L,cut_charge_parent,ite_eq_right t.property]
    rw [cut_forest_switch_symm D.row N (Z (f t).2.1.val.1),
      cut_forest_switch_symm D.row N (Z (f t).2.2.val.1)]
  unfold cut_tube_active
  simp only [cut_charge_forest_parent hf,Fintype.prod_sum_type,Fintype.prod_prod_type,Fintype.prod_bool]
  change (∏ a : CutChargeTriangle f, J a) *
    ((∏ a : Fin q, V a * cut_forest_actual D n N s (cut_charge_child f (.inl (a,false)))
      (cut_charge_parent f (.inl (a,false))) (some (u a)) Z) *
      ∏ a : CutChargeLeaves f, L a) = (∏ a, P a) * ∏ a, cut_charge_visits D (f a) Z
  simp_rw [hP,Finset.prod_mul_distrib]
  rw [← Fintype.prod_subtype_mul_prod_subtype
    (fun t : Fin q => (f t).2.1.val.1 = (f t).2.2.val.1) (fun t => cut_charge_visits D (f t) Z)]
  simp_rw [hV,hL,Finset.prod_mul_distrib]
  rw [← Fintype.prod_subtype_mul_prod_subtype
    (fun t : Fin q => (f t).2.1.val.1 = (f t).2.2.val.1) V]
  ring

end RieszChaos.ProofsB
