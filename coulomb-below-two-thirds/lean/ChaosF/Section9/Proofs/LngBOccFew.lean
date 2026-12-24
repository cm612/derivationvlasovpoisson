module

public import ChaosF.Section9.LongDefs

/-! # Part F, Section 9: the number of slow occupation candidates (L10129–10142) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block sc live ballCount)
open S9 (Pm LaunchTests Sec xT xD xf xo)
open Set Classical

theorem lngB_occ_few {N : ℕ} (hN : 2 ≤ N) (D : Block N) (P : Pm) (hL : LaunchTests P D)
    {a : ℝ} (ha : a ∈ Icc 0 (3 * sc xT N)) (S : Finset (Fin N)) (hs : ∀ j ∈ S, j ∉ D.O)
    (hd : ∀ j ∈ S, ‖(D.γ a j).1 - (D.bar a j).1‖ ≤ 3 * sc xT N * S9.guard D j)
    (hv : ∀ j ∈ S, ‖(D.γ a j).2 - (D.bar a j).2‖ ≤ S9.guard D j) (i : Fin N)
    (hp : ∀ j ∈ S, D.r a i j ≤ 2 * sc (xT + xD) N)
    (hslow : ∀ j ∈ S, ‖(D.γ a j).2 - (D.γ a i).2‖ ≤ 4 * sc xo N) :
    (S.card : ℝ) ≤ 2 * P.Lc N := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hpN : (0 : ℝ) < N := zero_lt_one.trans_le hn
  have hscale {a b : ℝ} (h : a ≤ b) : sc a N ≤ sc b N := Real.rpow_le_rpow_of_exponent_le hn h
  have hmul (x y : ℝ) : sc x N * sc y N = sc (x + y) N := (Real.rpow_add hpN x y).symm
  have hpos (x : ℝ) : 0 < sc x N := Real.rpow_pos_of_pos hpN _
  have hDf : sc (xT + xD) N ≤ sc (xT + xf) N := hscale (by norm_num [xT, xD, xf, eta])
  have hDo : sc xD N ≤ sc xo N := hscale (by norm_num [xD, xo, eta])
  have hdist (j : Fin N) (hj : j ∈ S) :
      ‖(D.bar a j).1 - (D.γ a i).1‖ ≤ 3 * sc xT N * S9.guard D j + 2 * sc (xT + xD) N := by
    have h := norm_sub_le_norm_sub_add_norm_sub (D.bar a j).1 (D.γ a j).1 (D.γ a i).1
    rw [norm_sub_rev (D.bar a j).1 (D.γ a j).1, norm_sub_rev (D.γ a j).1 (D.γ a i).1] at h
    exact h.trans (add_le_add (hd j hj) (hp j hj))
  have secondary : ((S.filter (Sec D)).card : ℝ) ≤ P.Lc N := by
    refine (Nat.cast_le.2 (Finset.card_le_card ?_)).trans (hL.ball_sec a ha (D.γ a i).1)
    intro j hj
    obtain ⟨hjS, hjSec⟩ := Finset.mem_filter.1 hj
    simp only [ballCount, live, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨hs j hjS, hjSec⟩, ?_⟩
    change ‖(D.bar a j).1 - (D.γ a i).1‖ ≤ 100 * sc (xT + xf) N
    have h := hdist j hjS
    rw [S9.guard, ite_eq_left hjSec, mul_assoc, hmul] at h
    linarith [hpos (xT + xf)]
  have ordinary : ((S.filter (fun j => ¬ Sec D j)).card : ℝ) ≤ P.Lc N := by
    refine (Nat.cast_le.2 (Finset.card_le_card ?_)).trans (hL.phase a ha (D.γ a i).1 (D.γ a i).2)
    intro j hj
    obtain ⟨hjS, hjOrd⟩ := Finset.mem_filter.1 hj
    simp only [live, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
    refine ⟨hs j hjS, ?_, ?_⟩
    · have h := hdist j hjS
      rw [S9.guard, ite_eq_right hjOrd, show 3 * sc xT N * (2 * sc xD N) =
        6 * sc (xT + xD) N by rw [← hmul]; ring] at h
      linarith [hpos (xT + xD)]
    · have h := norm_sub_le_norm_sub_add_norm_sub (D.bar a j).2 (D.γ a j).2 (D.γ a i).2
      rw [norm_sub_rev (D.bar a j).2 (D.γ a j).2] at h
      have hh := hv j hjS
      rw [S9.guard, ite_eq_right hjOrd] at hh
      linarith [hslow j hjS, hpos xo]
  have hcard : ((S.filter (Sec D)).card : ℝ) + ((S.filter fun j => ¬ Sec D j).card : ℝ) = (S.card : ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := S) (Sec D)
  linarith

#print axioms lngB_occ_few

end ChaosF.Proofs
