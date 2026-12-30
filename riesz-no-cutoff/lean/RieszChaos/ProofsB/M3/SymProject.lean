module

public import RieszChaos.Estimates.MicroDefs
public import RieszChaos.ProofsB.ShlL2Kernel

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory
open scoped InnerProductSpace

/-- The raw shell kernel built from a phase symbol. -/
noncomputable def mthree_raw_symbol_shell (α : ℝ) (χ : ℝ → ℝ) (r : ℝ)
    (a : Phase → Pos) (z w : Phase) : ℝ :=
  ⟪a z - a w, shellRieszKernel α χ r (position z - position w)⟫_ℝ

theorem mthree_raw_symbol_shell_comm (α : ℝ) (χ : ℝ → ℝ) (r : ℝ)
    (a : Phase → Pos) (z w : Phase) :
    mthree_raw_symbol_shell α χ r a z w = mthree_raw_symbol_shell α χ r a w z := by
  unfold mthree_raw_symbol_shell
  rw [← neg_sub (position z) (position w), shl_shellRieszKernel_neg, ← neg_sub (a z) (a w),
    inner_neg_left, inner_neg_right, neg_neg]

/-- The mean of the symbol in the other phase slot is the additional
projection required for symbols beyond the velocity score. -/
theorem mthree_symbol_shell_first_mean {μ : Measure Phase} {α r : ℝ} {χ : ℝ → ℝ}
    {a : Phase → Pos} (z : Phase)
    (hK : Integrable (fun w : Phase => shellRieszKernel α χ r (position z - position w)) μ)
    (haK : Integrable (fun w : Phase => ⟪a w,
      shellRieszKernel α χ r (position z - position w)⟫_ℝ) μ) :
    (∫ w, mthree_raw_symbol_shell α χ r a z w ∂μ) =
      ⟪a z, ∫ w, shellRieszKernel α χ r (position z - position w) ∂μ⟫_ℝ -
        ∫ w, ⟪a w, shellRieszKernel α χ r (position z - position w)⟫_ℝ ∂μ := by
  simp only [mthree_raw_symbol_shell, inner_sub_left]
  rw [integral_sub (hK.const_inner _) haK, integral_inner hK]

/-- Symmetry expresses both projections through the same spatial fields. -/
theorem mthree_symbol_shell_centered_eq (μ : Measure Phase) (α : ℝ) (χ : ℝ → ℝ) (r : ℝ)
    (a : Phase → Pos)
    (hK : ∀ x : Pos, Integrable (fun w : Phase => shellRieszKernel α χ r (x - position w)) μ)
    (haK : ∀ x : Pos, Integrable (fun w : Phase => ⟪a w,
      shellRieszKernel α χ r (x - position w)⟫_ℝ) μ)
    (z w : Phase) :
    let F := fun x => ∫ v, shellRieszKernel α χ r (x - position v) ∂μ
    let G := fun x => ∫ v, ⟪a v, shellRieszKernel α χ r (x - position v)⟫_ℝ ∂μ
    let P := fun v => ⟪a v, F (position v)⟫_ℝ - G (position v)
    separatelyCentredKernel μ (mthree_raw_symbol_shell α χ r a) z w =
      mthree_raw_symbol_shell α χ r a z w - P z - P w + ∫ v, P v ∂μ := by
  dsimp
  have h (v : Phase) := mthree_symbol_shell_first_mean v (hK (position v)) (haK (position v))
  have hw : (∫ v, mthree_raw_symbol_shell α χ r a v w ∂μ) =
      ∫ v, mthree_raw_symbol_shell α χ r a w v ∂μ := by
    exact integral_congr_ae (Filter.Eventually.of_forall fun v =>
      mthree_raw_symbol_shell_comm α χ r a v w)
  simp only [separatelyCentredKernel, hw, h]

end RieszChaos.ProofsB
