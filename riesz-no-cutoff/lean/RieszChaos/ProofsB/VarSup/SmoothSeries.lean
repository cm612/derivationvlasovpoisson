module

public import RieszChaos.ProofsB.VarSup.SmoothData
public import Mathlib.Analysis.Calculus.SmoothSeries

/-! # Smoothness and uniform derivative bounds for the dyadic series -/

@[expose] public section

namespace RieszChaos.ProofsB

private theorem varSup_layer_smooth (p : VarSupParams) (j : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (varSupLayer p j) := by
  unfold varSupLayer
  exact ContDiff.sum (fun i _ => contDiff_const.mul (varSup_mesh_smooth j i))

private theorem varSup_layer_bound (D : ℝ) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : VarSupParams, VarSupBox varSupEll D p → ∀ j z,
      ‖iteratedFDeriv ℝ r (varSupLayer p j) z‖ ≤
        C * (varSupAmplitude D j * ((2 ^ j : ℕ) : ℝ) ^ (3 + r)) := by
  obtain ⟨C, hC, hbumps⟩ := varSup_bumps_sum r
  refine ⟨C, hC, fun p hp j z => ?_⟩
  have hcoeff (i : Fin (varSupEll j)) : |p j i| ≤ varSupAmplitude D j := hp j i
  have hi (i : Fin (varSupEll j)) :
      ContDiffAt ℝ r (varSupMesh j i) z :=
    ((varSup_mesh_smooth j i).of_le (by simp)).contDiffAt
  have hd (i : Fin (varSupEll j)) :
      iteratedFDeriv ℝ r (fun x => p j i * varSupMesh j i x) z =
        p j i • iteratedFDeriv ℝ r (varSupMesh j i) z :=
    by
      change iteratedFDeriv ℝ r (fun x => p j i • varSupMesh j i x) z = _
      exact iteratedFDeriv_const_smul_apply' (hi i)
  unfold varSupLayer
  rw [iteratedFDeriv_fun_sum_apply (u := Finset.univ) (fun i _ => contDiffAt_const.mul (hi i))]
  calc
    _ ≤ ∑ i, ‖iteratedFDeriv ℝ r (fun x => p j i * varSupMesh j i x) z‖ := norm_sum_le _ _
    _ ≤ ∑ i, varSupAmplitude D j * ‖iteratedFDeriv ℝ r (varSupMesh j i) z‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hd i, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hcoeff i) (norm_nonneg _)
    _ ≤ C * (varSupAmplitude D j * ((2 ^ j : ℕ) : ℝ) ^ (3 + r)) := by
      rw [← Finset.mul_sum, mul_left_comm C]
      exact mul_le_mul_of_nonneg_left
        (hbumps (2 ^ j) (Nat.one_le_pow _ _ (by decide)) z) (varSup_amplitude_pos D j).le

private theorem varSup_layer_majorants (D : ℝ) :
    ∃ v : ℕ → ℕ → ℝ, (∀ r j, 0 ≤ v r j) ∧ (∀ r, Summable (v r)) ∧
      ∀ (r : ℕ) (p : VarSupParams), VarSupBox varSupEll D p → ∀ j z,
        ‖iteratedFDeriv ℝ r (varSupLayer p j) z‖ ≤ v r j := by
  choose C hC hbound using varSup_layer_bound D
  refine ⟨fun r j => C r * (varSupAmplitude D j * ((2 ^ j : ℕ) : ℝ) ^ (3 + r)), ?_, ?_, hbound⟩
  · intro r j
    exact mul_nonneg (hC r)
      (mul_nonneg (varSup_amplitude_pos D j).le (pow_nonneg (Nat.cast_nonneg _) _))
  · intro r
    exact (varSup_summable_amplitude D (3 + r)).mul_left (C r)

theorem varSup_smooth_series_bound (D : ℝ) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : VarSupParams, VarSupBox varSupEll D p → ∀ z : Phase,
      ‖iteratedFDeriv ℝ r (varSupSeries p) z‖ ≤ C := by
  obtain ⟨v, hv, hsum, hbound⟩ := varSup_layer_majorants D
  refine ⟨∑' j, v r j, tsum_nonneg (hv r), fun p hp z => ?_⟩
  unfold varSupSeries
  rw [iteratedFDeriv_tsum_apply (varSup_layer_smooth p)
    (fun k _ => hsum k) (fun k j x _ => hbound k p hp j x) le_top]
  have hn : Summable (fun j => ‖iteratedFDeriv ℝ r (varSupLayer p j) z‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => hbound r p hp j z) (hsum r)
  exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum (fun j => hbound r p hp j z) (hsum r))

theorem varSup_series_smooth {D : ℝ} {p : VarSupParams} (hp : VarSupBox varSupEll D p) :
    ContDiff ℝ (⊤ : ℕ∞) (varSupSeries p) := by
  obtain ⟨v, _, hsum, hbound⟩ := varSup_layer_majorants D
  exact contDiff_tsum (varSup_layer_smooth p)
    (fun r _ => hsum r) (fun r j z _ => hbound r p hp j z)

theorem varSup_layer_summable {D : ℝ} {p : VarSupParams} (hp : VarSupBox varSupEll D p)
    (z : Phase) : Summable (fun j => varSupLayer p j z) := by
  obtain ⟨v, _, hsum, hbound⟩ := varSup_layer_majorants D
  refine .of_norm_bounded (hsum 0) (fun j => ?_)
  simpa only [norm_iteratedFDeriv_zero] using hbound 0 p hp j z

end RieszChaos.ProofsB
