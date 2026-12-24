module

public import ChaosF.Section9.Proofs.LngBBall
public import ChaosF.Section9.Proofs.LngBFarOccupation

/-! # Part F, Section 9: instantaneous occupation of the regular exterior (L10100–10119) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block sc)
open S9 (Pm LaunchTests xT xD)
open Set

private lemma lngB_dyadic_unit {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) :
    ∃ K : ℕ, 1 ≤ (2 : ℝ) ^ K * R ∧ (2 : ℝ) ^ K * R ≤ 2 := by
  have hex : ∃ K : ℕ, 1 ≤ (2 : ℝ) ^ K * R := by
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hR (by norm_num : (1 / 2 : ℝ) < 1)
    rw [div_pow, one_pow] at hK
    exact ⟨K, by simpa only [mul_comm] using
      ((div_lt_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) K)).mp hK).le⟩
  let K := Nat.find hex
  refine ⟨K, Nat.find_spec hex, ?_⟩
  by_cases hz : K = 0
  · rw [hz, pow_zero, one_mul]
    linarith
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hz
    have hk' : k < Nat.find hex := by change k < K; omega
    have hlt : (2 : ℝ) ^ k * R < 1 := lt_of_not_ge (Nat.find_min hex hk')
    rw [hk, pow_succ]
    linarith

theorem lngB_occ_bound {N : ℕ} (hN : 2 ≤ N) (D : Block N) (P : Pm) (hp : 0 < P.C)
    (hL : LaunchTests P D) (he : 0 < D.ε) {u : ℝ} (hu : u ∈ Icc 0 (3 * sc xT N))
    (S : Finset (Fin N)) (hs : ∀ j ∈ S, j ∉ D.O)
    (hd : ∀ j ∈ S, ‖(D.γ u j).1 - (D.bar u j).1‖ ≤ 3 * sc xT N * S9.guard D j) (i : Fin N) :
    let R := sc (xT + xD) N
    let M := 10000 * P.Lc N * N
    (∑ j ∈ S.filter (fun j => R < D.r u i j), ((1 + D.r u i j / D.ε) ^ 2)⁻¹ ≤
        (16 * M + N) * D.ε ^ 2) ∧
      ∑ j ∈ S, ((1 + D.r u i j / D.ε) ^ 2)⁻¹ ≤ M * R ^ 3 + (16 * M + N) * D.ε ^ 2 := by
  intro R M
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn : (0 : ℝ) < N := zero_lt_one.trans_le hn1
  have hR : 0 < R := Real.rpow_pos_of_pos hn _
  have hR1 : R ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [xT, xD, eta])
  have hL₀ : 0 ≤ logScale N := zero_le_one.trans (st_logScale_one hN)
  have hC : 0 ≤ P.Lc N := mul_nonneg hp.le (pow_nonneg hL₀ _)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let ρ := fun j => D.r u i j
  let w := fun j => ((1 + ρ j / D.ε) ^ 2)⁻¹
  have hball (y : ℝ) (hy : R ≤ y) : ((S.filter fun j => ρ j ≤ y).card : ℝ) ≤ M * y ^ 3 := by
    have h := lngB_ball hN D P hp hL hu S hs hd (D.γ u i).1 hy
    simpa only [ρ, Block.r, norm_sub_rev (D.γ u i).1, M, mul_assoc] using h
  obtain ⟨K, hK, hK'⟩ := lngB_dyadic_unit hR hR1
  have hfar := lngB_far_occ S ρ hR he hM K hK hK' hball
  refine ⟨hfar, ?_⟩
  change ∑ j ∈ S, w j ≤ M * R ^ 3 + (16 * M + N) * D.ε ^ 2
  have hnear : (∑ j ∈ S.filter (fun j => ρ j ≤ R), w j) ≤ M * R ^ 3 := by
    calc
      _ ≤ ∑ _j ∈ S.filter (fun j => ρ j ≤ R), (1 : ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hj : 0 ≤ ρ j := norm_nonneg _
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (div_nonneg hj he.le)))
      _ = ((S.filter fun j => ρ j ≤ R).card : ℝ) := by simp
      _ ≤ _ := hball R le_rfl
  rw [← Finset.sum_filter_add_sum_filter_not S (fun j => ρ j ≤ R) w]
  exact add_le_add hnear (by simpa only [not_le] using hfar)

#print axioms lngB_occ_bound

end ChaosF.Proofs
