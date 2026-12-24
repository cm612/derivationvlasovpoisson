module

public import ChaosF.Section6.Proofs.DyadicRadii

@[expose] public section

namespace ChaosF.S6

/-- Resolve the inverse-square core into positive nested visit indicators.
Using nested rather than disjoint shells retains the same geometric cap
and leaves the probes as simple ball visits. -/
theorem inverse_square_by_visits (ε ρ : ℝ) (hε : 0 < ε) (hερ : ε ≤ ρ) :
    ∃ k : ℕ, (k : ℝ) + 1 ≤ Real.logb 2 (ρ/ε) + 2 ∧
      (∀ j ≤ k, ε ≤ min ρ (ε * 2^j) ∧ ε * 2^j / 2 ≤ min ρ (ε * 2^j)) ∧
      ∀ r : ℝ, 0 ≤ r →
        (if r ≤ ρ then ((max ε r)^2)⁻¹ else 0) ≤
          ∑ j ∈ Finset.range (k+1),
            if r ≤ min ρ (ε * 2^j) then 4*((min ρ (ε * 2^j))^2)⁻¹ else 0 := by
  obtain ⟨k,hk,hz,hcover⟩ := dyadic_radii ε ρ hε hερ
  refine ⟨k,hk,hz,?_⟩
  intro r hr
  by_cases hρ : r ≤ ρ
  · obtain ⟨j,hj,hj',hj''⟩ := hcover r hr hρ
    let z := min ρ (ε * 2^j)
    have hz0 : 0 < z := hε.trans_le (hz j hj).1
    have hm : 0 < max ε r := hε.trans_le (le_max_left _ _)
    have hzr : z ≤ 2*max ε r := (min_le_right _ _).trans hj''
    have hjt : r ≤ z := hj'
    have hb : ((max ε r)^2)⁻¹ ≤ 4*(z^2)⁻¹ := by
      rw [inv_eq_one_div,←div_eq_mul_inv,div_le_div_iff₀ (pow_pos hm 2) (pow_pos hz0 2),one_mul]
      nlinarith [mul_nonneg (sub_nonneg.mpr hzr)
        (show 0 ≤ 2*max ε r+z by positivity)]
    rw [if_pos hρ]
    refine hb.trans ?_
    have hsum := Finset.single_le_sum (f := fun l : ℕ =>
      if r ≤ min ρ (ε*2^l) then 4*((min ρ (ε*2^l))^2)⁻¹ else 0)
      (fun l _ => by split_ifs <;> positivity) (Finset.mem_range.mpr (by omega : j < k+1))
    simpa [z,hjt] using hsum
  · rw [if_neg hρ]
    exact Finset.sum_nonneg fun j _ => by split_ifs <;> positivity

end ChaosF.S6
