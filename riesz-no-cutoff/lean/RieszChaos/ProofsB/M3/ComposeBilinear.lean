module

public import RieszChaos.Setting.Prelude
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

namespace RieszChaos.ProofsB

variable {D E F G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Bilinear pairing preserves the same per-derivative scale when each input
has that scale. -/
theorem mthree_norm_bilinear_jets (P : E →L[ℝ] F →L[ℝ] G)
    {n : ℕ} {f : D → E} {g : D → F} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g)
    (q : D) {L A B : ℝ} (hL : 0 ≤ L)
    (hA : ∀ j ≤ n, ‖iteratedFDeriv ℝ j f q‖ ≤ A * L ^ j)
    (hB : ∀ j ≤ n, ‖iteratedFDeriv ℝ j g q‖ ≤ B * L ^ j) :
    ∀ k ≤ n, ‖iteratedFDeriv ℝ k (fun y => P (f y) (g y)) q‖ ≤
      ‖P‖ * ((2 : ℝ) ^ k * A * B * L ^ k) := by
  intro k hk
  have hA₀ : 0 ≤ A := by
    simpa using (norm_nonneg (iteratedFDeriv ℝ 0 f q)).trans (hA 0 (Nat.zero_le _))
  have hB₀ : 0 ≤ B := by
    simpa using (norm_nonneg (iteratedFDeriv ℝ 0 g q)).trans (hB 0 (Nat.zero_le _))
  apply (P.norm_iteratedFDeriv_le_of_bilinear hf hg q (by exact_mod_cast hk)).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg P)
  calc
    _ ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (A * B * L ^ k) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      calc
        _ ≤ (k.choose j : ℝ) * (A * L ^ j) * (B * L ^ (k - j)) := by
          gcongr
          · exact hA j (hjk.trans hk)
          · exact hB (k - j) ((Nat.sub_le _ _).trans hk)
        _ = (k.choose j : ℝ) * (A * B * (L ^ j * L ^ (k - j))) := by ring
        _ = _ := by rw [← pow_add, Nat.add_sub_of_le hjk]
    _ = _ := by
      rw [← Finset.sum_mul, show (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ)) =
        (2 : ℝ) ^ k by exact_mod_cast Nat.sum_range_choose k]
      ring

end RieszChaos.ProofsB
