module

public import RieszChaos.ProofsB.VarSup.SmoothSeries
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

@[expose] public section

namespace RieszChaos.ProofsB

set_option maxHeartbeats 100000 in
/-- The dyadic series on the parameter box depends continuously on its coefficients
in the supremum norm. -/
theorem varSup_series_uniform (D : ℝ) :
    ∃ u : {p : VarSupParams // VarSupBox varSupEll D p} → BoundedContinuousFunction Phase ℝ,
      Continuous u ∧ ∀ p z, u p z = varSupSeries p.val z := by
  let P := {p : VarSupParams // VarSupBox varSupEll D p}
  let mesh (j : ℕ) (i : Fin (varSupEll j)) : BoundedContinuousFunction Phase ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (varSupMesh j i)
      (varSup_mesh_smooth j i).continuous (((2 ^ j : ℕ) : ℝ) ^ 3) (fun z => by
        change ‖varSupBumpAt (2 ^ j) (varSupSite (2 ^ j) i) z‖ ≤ _
        rw [Real.norm_of_nonneg (varSup_bump_nonneg _ _ _)]
        exact varSup_bump_le _ _ _)
  let layer (j : ℕ) (p : P) : BoundedContinuousFunction Phase ℝ :=
    ∑ i, p.val j i • mesh j i
  have hlayer (j : ℕ) (p : P) (z : Phase) : layer j p z = varSupLayer p.val j z := by
    change (BoundedContinuousFunction.evalCLM ℝ z) (∑ i, p.val j i • mesh j i) = _
    simp only [map_sum, map_smul, BoundedContinuousFunction.evalCLM_apply, smul_eq_mul]
    rfl
  have hc (j : ℕ) : Continuous (layer j) := by
    apply continuous_finsetSum
    intro i _
    have hcoord : Continuous (fun p : P => p.val j i) :=
      (PiLp.continuous_apply 2 (fun _ : Fin (varSupEll j) => ℝ) i).comp
        ((continuous_apply j).comp continuous_subtypeVal)
    exact hcoord.smul continuous_const
  obtain ⟨C, -, hbumps⟩ := varSup_bumps_sum 0
  let majorant (j : ℕ) := C * (varSupAmplitude D j * ((2 ^ j : ℕ) : ℝ) ^ 3)
  have hs : Summable majorant := (varSup_summable_amplitude D 3).mul_left C
  have hbound (j : ℕ) (p : P) : ‖layer j p‖ ≤ majorant j := by
    apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
    intro z
    rw [hlayer, varSupLayer]
    calc
      _ ≤ ∑ i, ‖p.val j i * varSupMesh j i z‖ := norm_sum_le _ _
      _ ≤ ∑ i, varSupAmplitude D j * ‖varSupMesh j i z‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul, Real.norm_eq_abs (p.val j i)]
        exact mul_le_mul_of_nonneg_right (p.property j i) (norm_nonneg _)
      _ ≤ majorant j := by
        have hsum : (∑ i, ‖varSupMesh j i z‖) ≤ C * ((2 ^ j : ℕ) : ℝ) ^ 3 := by
          change (∑ i : Fin (varSupDim (2 ^ j)), ‖varSupBumpAt (2 ^ j) (varSupSite (2 ^ j) i) z‖) ≤ _
          simpa only [norm_iteratedFDeriv_zero, Nat.add_zero] using
            hbumps (2 ^ j) (Nat.one_le_pow _ _ (by decide)) z
        rw [← Finset.mul_sum, show majorant j = varSupAmplitude D j *
          (C * ((2 ^ j : ℕ) : ℝ) ^ 3) by dsimp [majorant]; ring]
        exact mul_le_mul_of_nonneg_left hsum (varSup_amplitude_pos D j).le
  refine ⟨fun p => ∑' j, layer j p, continuous_tsum hc hs hbound, ?_⟩
  intro p z
  have hsum : Summable (fun j => layer j p) := Summable.of_norm_bounded hs (fun j => hbound j p)
  change (BoundedContinuousFunction.evalCLM ℝ z) (∑' j, layer j p) = varSupSeries p.val z
  rw [(BoundedContinuousFunction.evalCLM ℝ z).map_tsum hsum]
  exact tsum_congr (fun j => hlayer j p z)

end RieszChaos.ProofsB
