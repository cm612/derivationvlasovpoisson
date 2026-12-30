module

public import RieszChaos.ProofsB.VarSup.EncounterBump
public import RieszChaos.ProofsB.VarSup.EncounterIndex

@[expose] public section

namespace RieszChaos.ProofsB

open Metric Set

set_option maxHeartbeats 200000 in
private theorem varSup_baseBump_deriv_eq_zero (r : ℕ) {z : Phase}
    (hz : z ∉ ball (0 : Phase) (1 / 2)) :
    iteratedFDeriv ℝ r varSupBaseBump z = 0 := by
  have hts : tsupport varSupBaseBump ⊆ closedBall (0 : Phase) (1 / 2) := by
    change closure (Function.support varSupBaseBump) ⊆ _
    rw [varSup_baseBump_support_eq]
    exact closure_minimal ball_subset_closedBall isClosed_closedBall
  have hc : Continuous (iteratedFDeriv ℝ r varSupBaseBump) :=
    varSup_baseBump_contDiff.continuous_iteratedFDeriv (by simp)
  have hExt : (closedBall (0 : Phase) (1 / 2))ᶜ ⊆
      (iteratedFDeriv ℝ r varSupBaseBump) ⁻¹' {0} := by
    intro y hy
    exact Function.notMem_support.mp (fun h => hy (hts (support_iteratedFDeriv_subset r h)))
  have hClosed : IsClosed ((iteratedFDeriv ℝ r varSupBaseBump) ⁻¹' {0}) :=
    isClosed_singleton.preimage hc
  have hz' : z ∈ closure ((closedBall (0 : Phase) (1 / 2))ᶜ) := by
    rw [closure_compl, interior_closedBall (0 : Phase) (by norm_num)]
    exact hz
  exact closure_minimal hExt hClosed hz'

set_option maxHeartbeats 200000 in
private theorem varSup_bump_deriv_dist (r : ℕ) {m : ℕ} (hm : 1 ≤ m) {c z : Phase}
    (h : iteratedFDeriv ℝ r (varSupBumpAt m c) z ≠ 0) :
    dist z c < 1 / (2 * (m : ℝ)) := by
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m from hm)
  have hz : (m : ℝ) • (z - c) ∈ ball (0 : Phase) (1 / 2) := by
    by_contra hball
    exact h (by rw [varSup_iteratedFDeriv_bumpAt, varSup_baseBump_deriv_eq_zero r hball,
      smul_zero, smul_zero])
  rw [mem_ball, dist_zero_right, norm_smul_of_nonneg hm_pos.le, ← dist_eq_norm] at hz
  exact (lt_div_iff₀ (by positivity)).mpr (by nlinarith only [hz])

set_option maxHeartbeats 200000 in
/-- At each phase point at most one grid bump has a nonzero derivative of
the given order, so summing the derivative norms preserves the scaling. -/
theorem varSup_bumps_sum (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m → ∀ z : Phase,
      ∑ i : Fin (varSupDim m), ‖iteratedFDeriv ℝ r (varSupBumpAt m (varSupSite m i)) z‖
        ≤ C * (m : ℝ) ^ (3 + r) := by
  obtain ⟨C, hC, hbase⟩ := varSup_baseBump_iteratedFDeriv_bound r
  refine ⟨C, hC, ?_⟩
  intro m hm z
  let A (i : Fin (varSupDim m)) := iteratedFDeriv ℝ r (varSupBumpAt m (varSupSite m i)) z
  change (∑ i, ‖A i‖) ≤ C * (m : ℝ) ^ (3 + r)
  have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  by_cases hex : ∃ i, A i ≠ 0
  · obtain ⟨i, hi⟩ := hex
    have hz (j : Fin (varSupDim m)) (hj : j ≠ i) : A j = 0 := by
      by_contra hne
      have hsep := (varSup_sites_spec hm).2.2.1
        (varSupSite m i) (varSup_site_mem m i) (varSupSite m j) (varSup_site_mem m j)
        (fun h => hj ((varSup_site_injective m h).symm))
      have hd := (dist_triangle_left (varSupSite m i) (varSupSite m j) z)
      have hdi := varSup_bump_deriv_dist r hm hi
      have hdj := varSup_bump_deriv_dist r hm hne
      have hscale : 1 / (m : ℝ) = 2 * (1 / (2 * (m : ℝ))) := by ring
      linarith only [hsep, hd, hdi, hdj, hscale]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun j _ hj => by simp [hz j hj])]
    dsimp only [A]
    rw [varSup_iteratedFDeriv_bumpAt, norm_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg hm0 3),
      Real.norm_of_nonneg (pow_nonneg hm0 r), ← mul_assoc, ← pow_add, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hbase r le_rfl _) (pow_nonneg hm0 _)
  · push Not at hex
    simpa only [hex, norm_zero, Finset.sum_const_zero] using
      (mul_nonneg hC (pow_nonneg hm0 (3 + r)))

end RieszChaos.ProofsB
