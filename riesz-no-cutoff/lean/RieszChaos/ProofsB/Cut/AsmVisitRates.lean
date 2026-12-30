module

public import RieszChaos.ProofsB.Cut.AsmPairScale
public import RieszChaos.ProofsB.SwiScale

@[expose] public section
namespace RieszChaos.ProofsB

private theorem cut_asm_visit_rpow_one_add {x : ℝ} (hx : 0 < x) (a : ℝ) :
    x*x^a = x^(1+a) := by
  rw [Real.rpow_add hx,Real.rpow_one]

private theorem cut_asm_visit_gain_power (r : ScalesRow) {N : ℕ} (hN : 1 ≤ N) :
    cut_asm_gain_scale r N = (N:ℝ) ^ (if (r.d : ℝ) = 0 then (r.h:ℝ)/2 else -1/12500) := by
  have h₀ : (0:ℝ) < N := by exact_mod_cast hN
  unfold cut_asm_gain_scale S11.transcostHscale
  split_ifs with h
  · unfold signH lengthScale
    rw [← Real.rpow_mul h₀.le]
    congr 1
    ring
  · rfl

set_option maxHeartbeats 550000 in
/-- The two-visit error fits within the E6b gain on both scale rows. -/
theorem cut_asm_two_visit_rate (r : ScalesRow) (hr : IsSignScaleRow r)
    {N : ℕ} (hN : 1 ≤ N) : cut_two_scale r N ≤ 5*cut_asm_gain_scale r N := by
  have h₁ : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h₀ : (0:ℝ) < N := by positivity
  have h2 (x : ℝ) : x^2 = x^(2:ℝ) := (Real.rpow_two x).symm
  have h3 (x : ℝ) : x^3 = x^(3:ℝ) := (Real.rpow_natCast x 3).symm
  have h4 (x : ℝ) : x^4 = x^(4:ℝ) := (Real.rpow_natCast x 4).symm
  rw [cut_asm_visit_gain_power r hN]
  let R := (N:ℝ) ^ (if (r.d : ℝ) = 0 then (r.h:ℝ)/2 else -1/12500)
  change cut_two_scale r N ≤ 5*R
  calc
    _ ≤ R+(R+R+R+R) := by
      unfold cut_two_scale cut_tri_scale
      dsimp only
      rw [swi_theta_eq_rpow r hN]
      simp only [signH,signm,signB,signRstar,lengthScale,h2,h3,h4]
      simp only [mul_add, ← Real.rpow_add h₀, ← Real.rpow_sub h₀, ← Real.rpow_mul h₀.le]
      repeat' apply add_le_add
      all_goals
        unfold R
        apply Real.rpow_le_rpow_of_exponent_le h₁
        rcases hr with rfl | rfl <;> norm_num [predictionP,scalesRowSubcritical,scalesRowCoulomb]
    _ = _ := by ring

set_option maxHeartbeats 550000 in
/-- The six triple second-moment powers, with the triangle term expanded,
fit below the square of the E6b scale on both rows. -/
theorem cut_asm_triple_visit_rate (r : ScalesRow) (hr : IsSignScaleRow r)
    {N : ℕ} (hN : 1 ≤ N) : cut_triple_scale r N ≤ 9*cut_asm_gain_scale r N^2 := by
  have h₁ : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h₀ : (0:ℝ) < N := by positivity
  have h2 (x : ℝ) : x^2 = x^(2:ℝ) := (Real.rpow_two x).symm
  have h3 (x : ℝ) : x^3 = x^(3:ℝ) := (Real.rpow_natCast x 3).symm
  have h4 (x : ℝ) : x^4 = x^(4:ℝ) := (Real.rpow_natCast x 4).symm
  rw [cut_asm_visit_gain_power r hN,h2,← Real.rpow_mul h₀.le]
  let R := (N:ℝ) ^ ((if (r.d : ℝ) = 0 then (r.h:ℝ)/2 else -1/12500)*2)
  change cut_triple_scale r N ≤ 9*R
  calc
    _ ≤ R+R+R+R+R+(R+R+R+R) := by
      unfold cut_triple_scale cut_tri_scale
      dsimp only
      rw [swi_theta_eq_rpow r hN]
      simp only [signH,signm,signB,signRstar,lengthScale,h2,h3,h4]
      simp only [mul_add, add_div, cut_asm_visit_rpow_one_add h₀, ← Real.rpow_add h₀,
        ← Real.rpow_sub h₀, ← Real.rpow_mul h₀.le]
      repeat' apply add_le_add
      all_goals
        unfold R
        apply Real.rpow_le_rpow_of_exponent_le h₁
        rcases hr with rfl | rfl <;> norm_num [predictionP,scalesRowSubcritical,scalesRowCoulomb]
    _ = _ := by ring

end RieszChaos.ProofsB
