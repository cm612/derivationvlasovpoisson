module

public import ChaosF.Section9.Proofs.LngBBall
public import ChaosF.Section2.Proofs.VirialSoftened

/-! # Part F, Section 9: the exterior annulus between the two cutoffs (L10168–10204) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block sc eb)
open S9 (Pm LaunchTests xT xD xb)
open Set

theorem lngB_ext_shell {N : ℕ} (hN : 2 ≤ N) (D : Block N) (P : Pm) (hp : 0 < P.C)
    (hL : LaunchTests P D) (hζ : Cutoff D.ζ) {u : ℝ} (hu : u ∈ Icc 0 (3 * sc xT N))
    (S : Finset (Fin N)) (hs : ∀ j ∈ S, j ∉ D.O)
    (hd : ∀ j ∈ S, ‖(D.γ u j).1 - (D.bar u j).1‖ ≤ 3 * sc xT N * S9.guard D j) (i : Fin N) :
    (∑ j ∈ Finset.univ.filter (fun j => sc xb N < D.r u i j ∧ D.r u i j ≤ sc eb N), D.F u i j) ≤
      (((Finset.univ \ S).card : ℝ) + 10000 * P.Lc N * N * sc (xT + xD) N ^ 3) *
        (8 * charge N / sc xb N ^ 2) := by
  classical
  let A := Finset.univ.filter (fun j => sc xb N < D.r u i j ∧ D.r u i j ≤ sc eb N)
  let R := sc (xT + xD) N
  let Q := S.filter (fun j => D.r u i j ≤ R)
  let V := 8 * charge N / sc xb N ^ 2
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn : (0 : ℝ) < N := zero_lt_one.trans_le hN₁
  have hε : 0 < D.ε := Real.rpow_pos_of_pos hn _
  have hb : 0 < sc xb N := Real.rpow_pos_of_pos hn _
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hradius : sc eb N ≤ R :=
    Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num [eb, xT, xD, eta])
  have hball : (Q.card : ℝ) ≤ 10000 * P.Lc N * N * R ^ 3 := by
    have h := lngB_ball hN D P hp hL hu S hs hd (D.γ u i).1 (show R ≤ R from le_rfl)
    simpa only [Q, Block.r, norm_sub_rev (D.γ u i).1, mul_assoc] using h
  have hsub : A ⊆ (Finset.univ \ S) ∪ Q := by
    intro j hj
    have hr := (Finset.mem_filter.1 hj).2.2
    by_cases hjs : j ∈ S
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hjs, hr.trans hradius⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨Finset.mem_univ j, hjs⟩)
  have hcard : (A.card : ℝ) ≤ ((Finset.univ \ S).card : ℝ) + (Q.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  change (∑ j ∈ A, D.F u i j) ≤
    (((Finset.univ \ S).card : ℝ) + 10000 * P.Lc N * N * R ^ 3) * V
  calc
    _ ≤ ∑ _j ∈ A, V := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hr : sc xb N < D.r u i j := (Finset.mem_filter.1 hj).2.1
      have hd' : sc xb N ≤ D.ε + D.r u i j := by linarith
      have hden : sc xb N ^ 2 ≤ (D.ε + D.r u i j) ^ 2 :=
        pow_le_pow_left₀ hb.le hd' 2
      change charge N * ‖coreForce D.ζ D.ε ((D.γ u i).1 - (D.γ u j).1)‖ ≤ V
      calc
        _ ≤ charge N * (8 / (D.ε + D.r u i j) ^ 2) :=
          mul_le_mul_of_nonneg_left (coreForce_le_softened_proof D.ζ hζ hε _) hq
        _ ≤ charge N * (8 / sc xb N ^ 2) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden) hq
        _ = V := by dsimp [V]; ring
    _ = (A.card : ℝ) * V := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hcard.trans (add_le_add le_rfl hball)) hV

#print axioms lngB_ext_shell

end ChaosF.Proofs
