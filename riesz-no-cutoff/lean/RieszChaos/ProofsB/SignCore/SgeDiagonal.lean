module

public import RieszChaos.ProofsB.SignCore.SgqDefs
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.Linarith

/-! # Diagonal block inverses from a determinant margin -/
@[expose] public section

namespace RieszChaos.ProofsB

open Metric

theorem sge_inverse_entries (κ : Type*) [Fintype κ] [DecidableEq κ]
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : Matrix κ κ ℝ, (∀ i j, |B i j| ≤ K) →
      |B.det - 1| ≤ 1/2 → IsUnit B.det ∧ ∀ i j, |B⁻¹ i j| ≤ C := by
  let F (A : κ → κ → ℝ) (i j : κ) := (Matrix.of A).adjugate i j
  have hF : Continuous F := by
    have h : Continuous (fun A : κ → κ → ℝ => Matrix.of A) :=
      continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
    exact continuous_pi fun i => continuous_pi fun j => h.matrix_adjugate.matrix_elem i j
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : κ → κ → ℝ) K).exists_bound_of_continuousOn
    hF.continuousOn
  refine ⟨2 * |C|, by positivity, fun B hb hd => ?_⟩
  have hd' : 1/2 ≤ B.det := by linarith [(abs_le.mp hd).1]
  have hp : 0 < B.det := by linarith
  refine ⟨isUnit_iff_ne_zero.mpr hp.ne', fun i j => ?_⟩
  have hB : (fun i j => B i j) ∈ closedBall (0 : κ → κ → ℝ) K := by
    rw [mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg hK).mpr fun i =>
      (pi_norm_le_iff_of_nonneg hK).mpr fun j => by simpa using hb i j
  have ha : |B.adjugate i j| ≤ |C| := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (F (fun i j => B i j) i) j).trans
      ((norm_le_pi_norm (F (fun i j => B i j)) i).trans ((hC _ hB).trans (le_abs_self _)))
  have hi : |B.det⁻¹| ≤ 2 := by
    rw [abs_inv, abs_of_pos hp, inv_le_iff_one_le_mul₀ hp]
    linarith
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv, abs_mul]
  exact mul_le_mul hi ha (abs_nonneg _) (by norm_num)

#print axioms sge_inverse_entries

end RieszChaos.ProofsB
