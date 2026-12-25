module

public import ChaosF.Setting.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! # Maximal increments on a finite dyadic grid -/

@[expose] public section

namespace ChaosF.Proofs

private theorem arr_weighted_dyadic_link (F : ℕ → Pos) {d k j : ℕ}
    (hk : k ≤ 2 ^ d) (hj : j ≤ d) :
    ‖F ((k / 2 ^ j) * 2 ^ j) - F ((k / 2 ^ (j+1)) * 2 ^ (j+1))‖ ≤
      Real.sqrt (∑ i ∈ Finset.range (2 ^ (d-j)),
        ‖F ((i+1)*2^j) - F (i*2^j)‖ ^ 2) := by
  let q := k / 2 ^ j
  let i := q / 2 * 2
  have hcoarse : (k / 2 ^ (j+1)) * 2 ^ (j+1) = i * 2 ^ j := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    dsimp [i, q]
    ac_rfl
  change ‖F (q * 2 ^ j) - F ((k / 2 ^ (j+1)) * 2 ^ (j+1))‖ ≤ _
  rw [hcoarse]
  have hbits : q = i ∨ q = i+1 := by dsimp [i]; omega
  rcases hbits with hq | hq
  · rw [hq, sub_self, norm_zero]
    exact Real.sqrt_nonneg _
  · have hgrid : (2 : ℕ) ^ (d-j) * 2 ^ j = 2 ^ d := by
      rw [← pow_add, Nat.sub_add_cancel hj]
    have hi : (i+1) * 2 ^ j ≤ 2 ^ (d-j) * 2 ^ j := by
      rw [← hq, hgrid]
      exact (Nat.div_mul_le_self k (2 ^ j)).trans hk
    have hi' : i + 1 ≤ 2 ^ (d-j) :=
      Nat.le_of_mul_le_mul_right hi (by positivity)
    have hmem : i ∈ Finset.range (2 ^ (d-j)) := Finset.mem_range.mpr (by omega)
    rw [hq, ← Real.sqrt_sq (norm_nonneg (F ((i+1)*2^j) - F (i*2^j)))]
    exact Real.sqrt_le_sqrt
      (Finset.single_le_sum (fun l _ => sq_nonneg (‖F ((l+1)*2^j) - F (l*2^j)‖)) hmem)

/-- Every grid prefix is controlled by the sum of levelwise Euclidean norms. -/
theorem arr_weighted_dyadic (F : ℕ → Pos) (d : ℕ) {k : ℕ} (hk : k ≤ 2 ^ d) :
    ‖F k - F 0‖ ≤ ∑ j ∈ Finset.range (d+1),
      Real.sqrt (∑ i ∈ Finset.range (2 ^ (d-j)),
        ‖F ((i+1)*2^j) - F (i*2^j)‖ ^ 2) := by
  let G := fun j : ℕ => F ((k / 2 ^ j) * 2 ^ j)
  have hstart : G 0 = F k := by simp [G]
  have hk' : k < 2 ^ (d+1) := by
    rw [pow_succ]
    have hp : 0 < (2 : ℕ) ^ d := by positivity
    omega
  have hend : G (d+1) = F 0 := by
    simp [G, Nat.div_eq_of_lt hk']
  calc
    ‖F k - F 0‖ = dist (G 0) (G (d+1)) := by rw [hstart, hend, dist_eq_norm]
    _ ≤ ∑ j ∈ Finset.range (d+1), dist (G j) (G (j+1)) :=
      dist_le_range_sum_dist G (d+1)
    _ ≤ _ := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [dist_eq_norm]
      exact arr_weighted_dyadic_link F hk (by have := Finset.mem_range.mp hj; omega)

end ChaosF.Proofs
