module

public import RieszChaos.ProofsB.Cut.ChargeDisjoint
public import RieszChaos.ProofsB.Cut.RowIndex

@[expose] public section
namespace RieszChaos.ProofsB
open Finset

/-- Both orientations of a repeated third label cost only one free label. -/
theorem cut_charge_count {N : ℕ} (hN : 0 < N) :
    (∑ a : CutChargeIndex N, ((N:ℝ)^cut_charge_degree a)⁻¹) ≤ 8 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  let w := fun e d : Fin N × Bool => ((N:ℝ)^(if e.1 = d.1 then 3 else 4 : ℕ))⁻¹
  have hw (e : Fin N × Bool) (A : Finset (Fin N × Bool)) :
      ∑ d ∈ A, w e d ≤ 4 * ((N:ℝ)^3)⁻¹ := by
    let g := fun d : Fin N × Bool =>
      (if d.1 = e.1 then ((N:ℝ)^3)⁻¹ else 0) + ((N:ℝ)^4)⁻¹
    calc
      _ ≤ ∑ d ∈ A, g d := by
        refine sum_le_sum fun d _ => ?_
        unfold w g
        by_cases he : e.1 = d.1
        · simp only [if_pos he,if_pos he.symm]
          exact le_add_of_nonneg_right (by positivity)
        · simp [he,Ne.symm he]
      _ ≤ ∑ d, g d := sum_le_sum_of_subset_of_nonneg (subset_univ A)
          (fun d _ _ => by unfold g; split <;> positivity)
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp [g,sum_add_distrib]
        field_simp
        <;> ring
  change (∑ a : CutChargeIndex N, w a.2.1 a.2.2) ≤ _
  rw [cut_charge_sum_eq (fun _ => w)]
  calc
    _ ≤ ∑ _p : CutRowPair N, ∑ _e : Fin N × Bool, 4 * ((N:ℝ)^3)⁻¹ := by
      refine sum_le_sum fun p _ => ?_
      exact (sum_le_sum (fun e _ => hw e ((cut_charge_factors p).erase e))).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity))
    _ = (Fintype.card (CutRowPair N) : ℝ) * ((N:ℝ) * 2 * (4 * ((N:ℝ)^3)⁻¹)) := by
      simp
    _ ≤ ((N:ℝ) * N) * ((N:ℝ) * 2 * (4 * ((N:ℝ)^3)⁻¹)) := by
      exact mul_le_mul_of_nonneg_right (by simpa using (cut_row_pairs_card N).2)
        (by positivity)
    _ = _ := by field_simp <;> ring

end RieszChaos.ProofsB
