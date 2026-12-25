module

public import RieszChaos.ProofsB.Dense.ClippedGridBlock
public import RieszChaos.ProofsB.Dense.SeriesNeighbourhood

/-! # The sparse powers yield true smooth perturbations uniformly in every parameter -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter

/-- Width (m_j^{-D-j}) pays every fixed derivative of the phase bumps.
After shifting by the derivative order, comparison is geometric. -/
theorem dense_grid_amplitude_summable (m : ℕ→ℕ) (a : ℕ→ℝ)
    (hm : ∀ j,2≤m j) (ha0 : ∀ j,0≤a j) {D : ℝ} (hD : 0≤D)
    (ha : ∀ j,a j≤(m j:ℝ)^(-(D+j))) (d : ℕ) :
    Summable (fun j=>a j*(m j:ℝ)^(3+d)) := by
  apply (summable_nat_add_iff (d+3)).1
  have H : Summable (fun j : ℕ=>(1/2:ℝ)^j) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  apply H.of_nonneg_of_le (fun j=>mul_nonneg (ha0 _) (by positivity))
  intro j
  let l := j+(d+3)
  have hml : (2:ℝ)≤m l := by exact_mod_cast hm l
  have hpos : (0:ℝ)<m l := by linarith
  change a l*(m l:ℝ)^(3+d) ≤ _
  calc
    _ ≤ (m l:ℝ)^(-(D+l))*(m l:ℝ)^(3+d) :=
      mul_le_mul_of_nonneg_right (ha l) (by positivity)
    _ = (m l:ℝ)^(-(D+l)+((3+d:ℕ):ℝ)) := by
      rw [Real.rpow_add hpos,Real.rpow_natCast]
    _ ≤ (m l:ℝ)^(-(j:ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      dsimp [l]
      push_cast
      linarith
    _ ≤ (2:ℝ)^(-(j:ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hml (neg_nonpos.mpr (Nat.cast_nonneg j))
    _ = _ := by
      rw [Real.rpow_neg (by norm_num : 0≤(2:ℝ)),Real.rpow_natCast]
      simp [one_div]

end RieszChaos.ProofsB
