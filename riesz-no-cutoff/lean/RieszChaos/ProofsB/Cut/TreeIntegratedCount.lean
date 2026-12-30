module

public import RieszChaos.ProofsB.Cut.TreeLabelCount
public import RieszChaos.ProofsB.Cut.TreeComponentBudget
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

namespace RieszChaos.ProofsB

open Finset MeasureTheory

/-- Sum the moments after a forest chart has supplied the per-assignment
cost. The exponent from choosing labels cancels the inverse power of
exactly the same number of distinct marks. -/
theorem cut_tree_integrated_count {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] (μ : Measure Ω) {N : ℕ} (hN : 0 < N)
    (F : (ι → Fin N) → Ω → ℝ) {A e : ℝ} (hA : 0 ≤ A)
    (hF : ∀ a, Integrable (F a) μ)
    (hbound : ∀ a, (∫ z, F a z ∂μ) ≤ A * (N:ℝ) ^ (e - ((univ.image a).card : ℝ))) :
    Integrable (fun z => ∑ a, F a z) μ ∧
      (∫ z, ∑ a, F a z ∂μ) ≤ (Fintype.card (ι → ι → Bool) : ℝ) * A * (N:ℝ)^e := by
  classical
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  refine ⟨integrable_finsetSum _ (fun a _ => hF a), ?_⟩
  rw [integral_finsetSum _ (fun a _ => hF a)]
  refine (cut_tree_sum_by_patterns hN (fun a => ∫ z, F a z ∂μ)
    (mul_nonneg hA (Real.rpow_nonneg hp.le _)) ?_).trans_eq (by ring)
  intro a
  let r := (univ.image a).card
  have ha : (N:ℝ) ^ r * (∫ z, F a z ∂μ) ≤ (N:ℝ)^r * (A*(N:ℝ)^(e-(r:ℝ))) :=
    mul_le_mul_of_nonneg_left (hbound a) (by positivity)
  refine ha.trans_eq ?_
  rw [mul_left_comm, ← Real.rpow_natCast, ← Real.rpow_add hp]
  congr 2
  ring

end RieszChaos.ProofsB
