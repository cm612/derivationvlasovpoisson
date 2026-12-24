module

public import ChaosF.MathlibImports

@[expose] public section
namespace ChaosF.S7

/-- Dyadic shell majorant down to the actual regularization radius,
without introducing a singular contribution at zero spatial distance. -/
theorem signed_dyadic_kernel (m K : ℕ) (d y r : ℝ)
    (hd : 0 < d) (hdy : d ≤ y) (hr : 0 ≤ r) (hry : r ≤ y)
    (hK : y/d ≤ (2:ℝ)^K) :
    (1/(d+r)^m) ≤ (2:ℝ)^m *
      ∑ k∈Finset.range (K+1), if r ≤ y/(2:ℝ)^k then 1/(y/(2:ℝ)^k)^m else 0 := by
  classical
  let s := max d r
  have hy : 0 < y := hd.trans_le hdy
  have hs : 0 < s := hd.trans_le (le_max_left _ _)
  have hsy : s ≤ y := max_le hdy hry
  have hrs : r ≤ s := le_max_right _ _
  have hds : d ≤ s := le_max_left _ _
  have hsr : s ≤ d+r := max_le (le_add_of_nonneg_right hr) (le_add_of_nonneg_left hd.le)
  have hsratio : 1 ≤ y/s := (le_div_iff₀ hs).mpr (by simpa using hsy)
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near hsratio (show (1:ℝ)<2 by norm_num)
  have hjK : j ≤ K := by
    apply (pow_le_pow_iff_right₀ (show (1:ℝ)<2 by norm_num)).mp
    exact hj.trans ((div_le_div_of_nonneg_left hy.le hd hds).trans hK)
  let a := y/(2:ℝ)^j
  have ha : 0 < a := by unfold a; positivity
  have hsa : s ≤ a := by
    apply (le_div_iff₀ (by positivity : (0:ℝ)<(2:ℝ)^j)).mpr
    have h' := (le_div_iff₀ hs).mp hj
    linarith
  have has : a ≤ 2*s := by
    apply (div_le_iff₀ (by positivity : (0:ℝ)<(2:ℝ)^j)).mpr
    have h' := (div_lt_iff₀ hs).mp hj'
    rw [pow_succ] at h'
    nlinarith
  have hjm : j∈Finset.range (K+1) := Finset.mem_range.mpr (by omega)
  have hsum : 1/a^m ≤ ∑ k ∈ Finset.range (K+1),
      if r ≤ y/(2:ℝ)^k then 1/(y/(2:ℝ)^k)^m else 0 := by
    have he : (if r ≤ y/(2:ℝ)^j then 1/(y/(2:ℝ)^j)^m else 0) = 1/a^m :=
      if_pos (hrs.trans hsa)
    rw [←he]
    exact Finset.single_le_sum (f:=fun k : ℕ => if r ≤ y/(2:ℝ)^k then 1/(y/(2:ℝ)^k)^m else 0)
      (fun k _ => by split_ifs <;> positivity) hjm
  calc
    _ ≤ 1/s^m := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hs.le hsr _)
    _ ≤ (2:ℝ)^m/a^m := by
      apply (div_le_div_iff₀ (by positivity : 0 < s^m) (by positivity : 0 < a^m)).mpr
      rw [one_mul,←mul_pow]
      exact pow_le_pow_left₀ ha.le has _
    _ = (2:ℝ)^m*(1/a^m) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

end ChaosF.S7
