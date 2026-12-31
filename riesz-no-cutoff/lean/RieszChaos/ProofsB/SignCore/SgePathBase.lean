module

public import RieszChaos.ProofsB.S4.S4Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic

@[expose] public section

namespace RieszChaos.ProofsB

/-- A mixed derivative of a one-mark path vanishes if any direction is supported at a different mark. -/
theorem sge_path_base_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} {P : Phase → Phase} (hP : ContDiff ℝ m P)
    (p : ι) (z : ι → Phase) (a : Fin m → ι × Phase)
    (h : ∃ i, (a i).1 ≠ p) :
    iteratedFDeriv ℝ m (fun w : ι → Phase => P (w p)) z
      (fun i => Pi.single (a i).1 (a i).2) = 0 := by
  obtain ⟨i, hi⟩ := h
  let π : (ι → Phase) →L[ℝ] Phase := ContinuousLinearMap.proj p
  change iteratedFDeriv ℝ m (P ∘ π) z _ = 0
  rw [π.iteratedFDeriv_comp_right hP z le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  apply ContinuousMultilinearMap.map_coord_zero _ i
  change (Pi.single (M := fun _ : ι => Phase) (a i).1 (a i).2) p = 0
  simp [Pi.single_eq_of_ne hi.symm]

/-- Unit coordinate directions retain the one-mark derivative bound. -/
theorem sge_path_base_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} {P : Phase → Phase} (hP : ContDiff ℝ m P)
    (p : ι) (z : ι → Phase) (a : Fin m → ι × Phase) (ha : ∀ i, ‖(a i).2‖ ≤ 1)
    {C : ℝ} (hC : 0 ≤ C) (hD : ‖iteratedFDeriv ℝ m P (z p)‖ ≤ C) :
    ‖iteratedFDeriv ℝ m (fun w : ι → Phase => P (w p)) z
      (fun i => Pi.single (a i).1 (a i).2)‖ ≤ C := by
  let π : (ι → Phase) →L[ℝ] Phase := ContinuousLinearMap.proj p
  change ‖iteratedFDeriv ℝ m (P ∘ π) z _‖ ≤ C
  rw [π.iteratedFDeriv_comp_right hP z le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hv (i : Fin m) : ‖π (Pi.single (a i).1 (a i).2)‖ ≤ 1 := by
    change ‖(Pi.single (M := fun _ : ι => Phase) (a i).1 (a i).2) p‖ ≤ 1
    by_cases hp : p = (a i).1
    · simpa [hp] using ha i
    · simp [Pi.single_eq_of_ne hp]
  calc
    _ ≤ ‖iteratedFDeriv ℝ m P (z p)‖ * ∏ i, ‖π (Pi.single (a i).1 (a i).2)‖ :=
      (iteratedFDeriv ℝ m P (z p)).le_opNorm _
    _ ≤ C * 1 := mul_le_mul hD (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hv i))
      (Finset.prod_nonneg fun _ _ => norm_nonneg _) hC
    _ = C := mul_one C

#print axioms sge_path_base_zero
#print axioms sge_path_base_bound

end RieszChaos.ProofsB
