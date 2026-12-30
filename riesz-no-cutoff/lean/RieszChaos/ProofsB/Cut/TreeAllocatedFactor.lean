module

public import RieszChaos.ProofsB.Cut.TreeAllocation
public import RieszChaos.ProofsB.Cut.TreeShellSymm
public import RieszChaos.ProofsB.Cut.TreeOccurrenceFactor

@[expose] public section
namespace RieszChaos.ProofsB
open Filter Set MeasureTheory Finset
open scoped ENNReal Sym2

/-- A discarded prediction pays its duration bound. Discarding any
unselected switch only removes a factor bounded by one. -/
theorem cut_tree_allocated_factor (D : CutTrial) (n N : ℕ) (s : ℝ) (hN : 1 ≤ N)
    {m : ℕ} {O P S W E : Type}
    [Fintype O] [Fintype P] [Fintype S] [Fintype W] [Fintype E]
    (B : O → CutTreeBlock N) (T : CutForest (N := N) (P ⊕ (S ⊕ W)) m)
    (A : CutTreeAllocation (E := E) B T) (Z : Config N) (C : ℝ≥0∞)
    (hC : ∀ e : E, ENNReal.ofReal (cut_triple_abs_visit D n N s
      (B (A.occurrence (.inr (.inr e)))).i (B (A.occurrence (.inr (.inr e)))).j Z) ≤ C) :
    let F := fun a => cut_tree_integrated_factor D n N s (T.child a) (T.parent (T.child a))
    (∏ a : O, ENNReal.ofReal (cut_tree_block_impulse D n N s (B a) Z)) ≤
      ENNReal.ofReal ((N:ℝ)⁻¹)^Fintype.card O * C^Fintype.card E *
        (((∏ a : P, F (.inl a) true none Z) * ∏ a : S, (F (.inr (.inl a)) true none Z)^2) *
          ∏ a : W, F (.inr (.inr a)) false none Z) := by
  classical
  intro F
  let X := fun a : O => ENNReal.ofReal (cut_triple_abs_visit D n N s (B a).i (B a).j Z)
  let Y := fun a : O => ENNReal.ofReal ((B a).k.elim 1 (fun k => switchS D.row N (Z (B a).i) (Z k)))
  have hY (a : O) : Y a ≤ 1 := by
    dsimp [Y]
    cases (B a).k with
    | none => exact ENNReal.ofReal_one.le
    | some k => exact ENNReal.ofReal_le_one.mpr (cut_triple_switch_le_one D.row N _ _).2
  have hfull (a : P) : X (A.occurrence (.inl a)) = F (.inl a) true none Z :=
    (cut_tree_integrated_factor_eq D n N s _ _ _ _ (A.full_edge a) true none Z).symm
  have hrep (a : S) (b : Bool) :
      X (A.occurrence (.inr (.inl (a,b)))) = F (.inr (.inl a)) true none Z :=
    (cut_tree_integrated_factor_eq D n N s _ _ _ _ (A.repeated_edge a b) true none Z).symm
  have hvis (a : W) : Y (A.visit a) = F (.inr (.inr a)) false none Z := by
    obtain ⟨k,hk,he⟩ := A.visit_edge a
    unfold Y
    rw [hk]
    exact (cut_tree_integrated_factor_eq D n N s _ _ _ _ he false none Z).symm
  have hP (a : O) : 0 ≤ cut_triple_abs_visit D n N s (B a).i (B a).j Z :=
    intervalIntegral.integral_nonneg (signH_pos D.row hN).le (fun _ _ => abs_nonneg _)
  have heq (a : O) : ENNReal.ofReal (cut_tree_block_impulse D n N s (B a) Z) =
      ENNReal.ofReal ((N:ℝ)⁻¹) * (X a * Y a) := by
    unfold cut_tree_block_impulse
    have hN' : 0 ≤ (N:ℝ)⁻¹ := by positivity
    rw [ENNReal.ofReal_mul (mul_nonneg hN' (hP a)),ENNReal.ofReal_mul hN',mul_assoc]
  simp_rw [heq]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Finset.prod_mul_distrib]
  have hX : ∏ a, X a ≤ C^Fintype.card E *
      ((∏ a : P, F (.inl a) true none Z) * ∏ a : S, (F (.inr (.inl a)) true none Z)^2) := by
    have H := cut_tree_occurrence_factor A.occurrence (fun a (_ : Unit) => X a)
      (fun a _ => F (.inr (.inl a)) true none Z) C () hrep hC
    simpa only [hfull] using H
  have hW : ∏ a, Y a ≤ ∏ a : W, F (.inr (.inr a)) false none Z := by
    simp_rw [← hvis]
    rw [← Finset.prod_map]
    exact Finset.prod_le_prod_of_subset_of_le_one (Finset.subset_univ _) (fun a _ _ => hY a)
  exact (mul_le_mul' le_rfl (mul_le_mul' hX hW)).trans_eq (by simp only [mul_assoc])

end RieszChaos.ProofsB
