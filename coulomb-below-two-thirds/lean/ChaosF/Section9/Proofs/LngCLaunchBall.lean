module

public import ChaosF.Section9.Proofs.LngALaunchTubeBall

/-! Spatial and phase-space ball counts from the long-interval tube count. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 Set Classical

private lemma lngC_launch_Lc_nonneg {N : ℕ} (hN : 2 ≤ N) (P : Pm) (hp : 0 ≤ P.C) :
    0 ≤ P.Lc N := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 0 ≤ logScale N := by
    unfold logScale RepulsiveChaos.logScale
    exact Real.log_nonneg (by linarith)
  exact mul_nonneg hp (pow_nonneg hlog _)

private lemma lngC_launch_volume (N : ℕ) {r U : ℝ} (hU : 0 < U) :
    (N : ℝ) * (2 * r / U) * (2 * r) ^ 2 * (U * min 1 (U ^ 3)) =
      (N : ℝ) * (2 * r) ^ 3 * min 1 (U ^ 3) := by
  field_simp [hU.ne'] <;> ring

/-- Apply a tube count to one spatial ball when all surviving reference velocities are bounded. -/
lemma lngC_launch_ball {N : ℕ} (hN : 2 ≤ N) (P : Pm) (D : Block N) (Q : Fin N → Prop)
    (g : ℝ) (ht : TubeCounts P D.φ D.t₀ (D.γ 0) D.O Q g)
    (hz : ∀ i, i ∉ D.O → ‖D.γ 0 i‖ ≤ (N : ℝ) ^ P.m)
    (u r U : ℝ) (hu : u ∈ Icc 0 (3 * sc xT N)) (hr : 0 ≤ r) (hU : 0 < U)
    (hl : 2 * r / U ≤ 3 * sc xT N)
    (hb : ∀ x ∈ ({2 * r / U, 2 * r, U} : Set ℝ), (N : ℝ) ^ (-(P.m : ℝ)) ≤ x ∧ x ≤ (N : ℝ) ^ P.m)
    (hp : 0 ≤ P.C) (hg : 0 ≤ g) (hv : ∀ i, i ∉ D.O → ‖(D.bar u i).2‖ ≤ 8 * U) (x : Pos) :
    ((ballCount D.φ D.t₀ (D.γ 0) (live D.O Q) u r x).card : ℝ) ≤
      P.Lc N * (1 + g * (N * (2 * r) ^ 3)) := by
  let S := ballCount D.φ D.t₀ (D.γ 0) (live D.O Q) u r x
  have hS : S ⊆ live D.O Q := Finset.filter_subset _ _
  have hdist (i : Fin N) (hi : i ∈ S) : ‖(D.bar u i).1 - x‖ ≤ r := (Finset.mem_filter.mp hi).2
  have hsurv (i : Fin N) (hi : i ∈ S) : i ∉ D.O := by
    have h := hS hi
    simp only [live, Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact h.1
  have hpos (i : Fin N) (hi : i ∈ S) (j : Fin N) (hj : j ∈ S) :
      ‖(D.bar u i).1 - (D.bar u j).1‖ ≤ 2 * r := by
    have h := norm_sub_le_norm_sub_add_norm_sub (D.bar u i).1 x (D.bar u j).1
    rw [norm_sub_rev x (D.bar u j).1] at h
    linarith only [h, hdist i hi, hdist j hj]
  have hvel (i : Fin N) (hi : i ∈ S) (j : Fin N) (hj : j ∈ S) :
      ‖(D.bar u i).2 - (D.bar u j).2‖ ≤ 16 * U := by
    exact (norm_sub_le _ _).trans (by linarith only [hv i (hsurv i hi), hv j (hsurv j hj)])
  have hcount := lngA_tube_at hN P D Q g ht hz u (2 * r / U) (2 * r) U hu
    (by positivity) hl (by rw [div_mul_cancel₀ _ hU.ne']) hb S hS hpos hvel hp hg hU.le
  rw [lngC_launch_volume N hU] at hcount
  refine hcount.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (lngC_launch_Lc_nonneg hN P hp))
  apply mul_le_mul_of_nonneg_left _ hg
  exact mul_le_of_le_one_right (by positivity) (min_le_left _ _)

/-- The phase-space ball count uses the velocity-volume factor from the tube test. -/
lemma lngC_launch_phase {N : ℕ} (hN : 2 ≤ N) (P : Pm) (D : Block N)
    (ht : TubeCounts P D.φ D.t₀ (D.γ 0) D.O (fun _ => True) 1)
    (hz : ∀ i, i ∉ D.O → ‖D.γ 0 i‖ ≤ (N : ℝ) ^ P.m)
    (u r U : ℝ) (hu : u ∈ Icc 0 (3 * sc xT N)) (hr : 0 ≤ r) (hU : 0 < U)
    (hl : 2 * r / U ≤ 3 * sc xT N)
    (hb : ∀ x ∈ ({2 * r / U, 2 * r, U} : Set ℝ), (N : ℝ) ^ (-(P.m : ℝ)) ≤ x ∧ x ≤ (N : ℝ) ^ P.m)
    (hp : 0 ≤ P.C) (x v : Pos) :
    (((live D.O fun _ => True).filter fun j =>
      ‖(D.bar u j).1 - x‖ ≤ r ∧ ‖(D.bar u j).2 - v‖ ≤ 8 * U).card : ℝ) ≤
      P.Lc N * (1 + N * (2 * r) ^ 3 * U ^ 3) := by
  let S := (live D.O fun _ => True).filter fun j =>
    ‖(D.bar u j).1 - x‖ ≤ r ∧ ‖(D.bar u j).2 - v‖ ≤ 8 * U
  have hS : S ⊆ live D.O (fun _ => True) := Finset.filter_subset _ _
  have hdist (i : Fin N) (hi : i ∈ S) : ‖(D.bar u i).1 - x‖ ≤ r ∧ ‖(D.bar u i).2 - v‖ ≤ 8 * U :=
    (Finset.mem_filter.mp hi).2
  have hpos (i : Fin N) (hi : i ∈ S) (j : Fin N) (hj : j ∈ S) :
      ‖(D.bar u i).1 - (D.bar u j).1‖ ≤ 2 * r := by
    have h := norm_sub_le_norm_sub_add_norm_sub (D.bar u i).1 x (D.bar u j).1
    rw [norm_sub_rev x (D.bar u j).1] at h
    linarith only [h, (hdist i hi).1, (hdist j hj).1]
  have hvel (i : Fin N) (hi : i ∈ S) (j : Fin N) (hj : j ∈ S) :
      ‖(D.bar u i).2 - (D.bar u j).2‖ ≤ 16 * U := by
    have h := norm_sub_le_norm_sub_add_norm_sub (D.bar u i).2 v (D.bar u j).2
    rw [norm_sub_rev v (D.bar u j).2] at h
    linarith only [h, (hdist i hi).2, (hdist j hj).2]
  have hcount := lngA_tube_at hN P D (fun _ => True) 1 ht hz u (2 * r / U) (2 * r) U hu
    (by positivity) hl (by rw [div_mul_cancel₀ _ hU.ne']) hb S hS hpos hvel hp zero_le_one hU.le
  rw [lngC_launch_volume N hU, one_mul] at hcount
  exact hcount.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)))
    (lngC_launch_Lc_nonneg hN P hp))

end ChaosF.Proofs
