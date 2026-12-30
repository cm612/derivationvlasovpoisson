module

public import RieszChaos.ProofsB.Cut.SwcDyadic
public import RieszChaos.ProofsB.Cut.SwcWeightedScale

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set S11
open scoped ENNReal

set_option maxHeartbeats 550000 in
/-- Integrate the regularized k2 kernel from the ordinary cubic fibre bound. -/
theorem cut_swc_k2_integral {μ : Measure Phase} {G : Set Phase} (hG : MeasurableSet G)
    {Y : Phase → ℝ} (hY : Measurable Y) (hYn : ∀ z, 0 ≤ Y z)
    {a R d A : ℝ} (ha : 0 < a) (haR : a ≤ R) (hd : 0 ≤ d) (hd1 : d < 1/2) (hA : 0 ≤ A)
    (hball : ∀ r : ℝ, 0 ≤ r → μ (G ∩ {z | Y z ≤ r}) ≤ ENNReal.ofReal (A*r^3)) :
    let g := (G ∩ {z | Y z ≤ 2*R}).indicator (fun z => ENNReal.ofReal ((a+Y z)^(-(2-d))))
    (∫⁻ z, g z ∂μ) ≤ ENNReal.ofReal (8 * A *
      ((2:ℝ)^(1+d) / (1-(1/2:ℝ)^(1+d)) + 8/7) * R^(1+d)) := by
  intro g
  let L := 2*R
  let β := 2-d
  let S (m : ℕ) := L * (1/2 : ℝ)^m
  have hR : 0 < R := ha.trans_le haR
  have hL : 0 < L := by dsimp [L]; positivity
  have hβ : 0 < β := by dsimp [β]; linarith
  have hβ3 : β < 3 := by dsimp [β]; linarith
  have hS (m) : 0 < S m := by dsimp [S]; positivity
  have hzero : μ (G ∩ {z | Y z ≤ 0}) = 0 := by
    have hh := hball 0 le_rfl
    simpa using hh
  have hEq (z : Phase) : g z = ENNReal.ofReal ((a+Y z)^(-β)) *
      (G ∩ {z | Y z ≤ L}).indicator (fun _ => (1:ℝ≥0∞)) z := by
    by_cases hz : z ∈ G ∩ {z | Y z ≤ L}
    · rw [show g z = _ from indicator_of_mem hz _, indicator_of_mem hz, mul_one]
    · rw [show g z = 0 from indicator_of_notMem hz _, indicator_of_notMem hz, mul_zero]
  simp_rw [hEq]
  refine (lintegral_ofReal_rpow_indicator_le_tsum hG hY hYn ha hL hβ hzero).trans ?_
  have hterm (m : ℕ) :
      ENNReal.ofReal ((a+S (m+1))^(-β)) * μ (G ∩ {z | Y z ≤ S m}) ≤
        ENNReal.ofReal (8 * A) * ENNReal.ofReal ((a+S m)^(-β) * (S m)^3) := by
    have hs : S m = 2 * S (m+1) := by dsimp [S]; rw [pow_succ]; ring
    have hnorm : (a+S (m+1))^(-β) ≤ 8 * (a+S m)^(-β) := by
      have hhalf : (a+S m)/2 ≤ a+S (m+1) := by linarith only [hs,ha]
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) hhalf (neg_nonpos.mpr hβ.le)).trans ?_
      rw [Real.div_rpow (by positivity) (by norm_num), div_eq_mul_inv,
        ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), neg_neg, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (calc
          (2:ℝ)^β ≤ (2:ℝ)^(3:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ3.le
          _ = 8 := by norm_num [Real.rpow_natCast])
        (by positivity)
    calc
      _ ≤ ENNReal.ofReal (8 * (a+S m)^(-β)) * ENNReal.ofReal (A*(S m)^3) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal hnorm) (hball (S m) (hS m).le)
      _ = _ := by
        simp only [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8), ENNReal.ofReal_mul hA,
          ENNReal.ofReal_mul (by positivity : 0 ≤ (a+S m)^(-β))]
        ac_rfl
  refine (tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity)
    (summable_dyadic_rpow_mul_cube ha hL.le hβ), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have H := tsum_dyadic_rpow_mul_cube_le ha hL hβ hβ3
  have he : 3 - β = 1 + d := by dsimp [β]; ring
  rw [he, show L = 2*R from rfl, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hR.le] at H
  have hpow : a^(1+d) ≤ R^(1+d) := Real.rpow_le_rpow ha.le haR (by linarith)
  have hSeries : (∑' m, (a+S m)^(-β) * (S m)^3) ≤
      ((2:ℝ)^(1+d)/(1-(1/2:ℝ)^(1+d)) + 8/7)*R^(1+d) := by
    refine H.trans ?_
    calc
      _ ≤ (2:ℝ)^(1+d)*R^(1+d)/(1-(1/2:ℝ)^(1+d)) + (8/7)*R^(1+d) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow (by norm_num))
      _ = _ := by ring
  exact (mul_le_mul_of_nonneg_left hSeries (show 0 ≤ 8*A by positivity)).trans_eq (by ring)

end RieszChaos.ProofsB
