module
public import ChaosF.Section6.Proofs.DyadicRadii
public import CoulombCutoff.Infra.Potential.LocalIntegrability

@[expose] public section
namespace ChaosF.S6
open Set MeasureTheory Metric
open CoulombCutoff (Pos)
open scoped ENNReal

private theorem restore_ball_int (r : ℝ) (hr : 0 < r) :
    ∫ _x in ball (0:Pos) r,(1:ℝ) = 4*Real.pi*r^3/3 := by
  have h := CoulombCutoff.integral_rpow_norm_ball (s:=0) (r:=r) (by norm_num) hr
  simpa [Real.rpow_natCast] using h

/-- An inverse cube capped at a positive core radius has logarithmic
mass in a three-dimensional ball. Use nested dyadic balls, which
needs no exact polar integration at the critical power. -/
theorem restore_capped_cube_mass (ε ρ : ℝ) (hε : 0 < ε) (hερ : ε ≤ ρ) :
    (∫⁻ x : Pos, ENNReal.ofReal
      ((closedBall (0:Pos) ρ).indicator (fun y => ((max ε ‖y‖)^3)⁻¹) x)) ≤
      ENNReal.ofReal ((256*Real.pi/3)*(Real.logb 2 (ρ/ε)+2)) := by
  classical
  obtain ⟨k,hk,hz,hcover⟩ := dyadic_radii ε ρ hε hερ
  have hρ : 0 < ρ := hε.trans_le hερ
  let I := Finset.range (k+1)
  let z (j : ℕ) := min ρ (ε*(2:ℝ)^j)
  let g (j : ℕ) := (ball (0:Pos) (2*z j)).indicator (fun _ => 8*((z j)^3)⁻¹)
  let f := (closedBall (0:Pos) ρ).indicator (fun y => ((max ε ‖y‖)^3)⁻¹)
  have hz₀ (j : ℕ) (hj : j ∈ I) : 0 < z j :=
    hε.trans_le (hz j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).1
  have hg (j : ℕ) : Measurable (g j) := measurable_const.indicator measurableSet_ball
  have hg₀ (j : ℕ) (x : Pos) : 0 ≤ g j x := by
    unfold g z
    rw [Set.indicator_apply]
    split_ifs <;> positivity
  have hd (x : Pos) : f x ≤ ∑ j ∈ I, g j x := by
    by_cases hx : x ∈ closedBall (0:Pos) ρ
    · have hr : ‖x‖ ≤ ρ := by simpa [Metric.mem_closedBall,dist_zero_right] using hx
      obtain ⟨j,hj,hjr,hjmax⟩ := hcover ‖x‖ (norm_nonneg _) hr
      have hjI : j ∈ I := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
      have hball : x ∈ ball (0:Pos) (2*z j) := by
        rw [Metric.mem_ball,dist_zero_right]
        exact hjr.trans_lt (by linarith [hz₀ j hjI])
      have hm : 0 < max ε ‖x‖ := hε.trans_le (le_max_left _ _)
      have hzmax : z j ≤ 2*max ε ‖x‖ := (min_le_right _ _).trans hjmax
      have hpow := pow_le_pow_left₀ (hz₀ j hjI).le hzmax 3
      have hsc : ((max ε ‖x‖)^3)⁻¹ ≤ 8*((z j)^3)⁻¹ := by
        rw [inv_eq_one_div,←div_eq_mul_inv,div_le_div_iff₀ (pow_pos hm 3) (pow_pos (hz₀ j hjI) 3),one_mul]
        nlinarith only [hpow]
      unfold f
      rw [indicator_of_mem hx]
      refine hsc.trans ?_
      simpa only [g,indicator_of_mem hball] using Finset.single_le_sum (fun l _ => hg₀ l x) hjI
    · rw [show f x = 0 from indicator_of_notMem hx _]
      exact Finset.sum_nonneg fun j _ => hg₀ j x
  have hgi (j : ℕ) (hj : j ∈ I) : ∫⁻ x : Pos, ENNReal.ofReal (g j x) = ENNReal.ofReal (256*Real.pi/3) := by
    have hi : Integrable (g j) volume :=
      (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_ne_top)
    rw [←ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (hg₀ j))]
    congr 1
    have he : g j = (ball (0:Pos) (2*z j)).indicator (fun _ => (8*((z j)^3)⁻¹)*1) := by simp [g]
    rw [he,integral_indicator measurableSet_ball,integral_const_mul,restore_ball_int _ (by positivity : 0 < 2*z j)]
    field_simp [(hz₀ j hj).ne']
    <;> ring
  calc
    _ ≤ ∫⁻ x : Pos, ENNReal.ofReal (∑ j ∈ I, g j x) :=
      lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hd x)
    _ = ∫⁻ x : Pos, ∑ j ∈ I, ENNReal.ofReal (g j x) := by
      apply lintegral_congr
      intro x
      exact ENNReal.ofReal_sum_of_nonneg (fun j _ => hg₀ j x)
    _ = ∑ j ∈ I, ∫⁻ x : Pos, ENNReal.ofReal (g j x) :=
      lintegral_finsetSum _ (fun j _ => (hg j).ennreal_ofReal)
    _ = ∑ _ ∈ I, ENNReal.ofReal (256*Real.pi/3) := Finset.sum_congr rfl hgi
    _ = ENNReal.ofReal ((256*Real.pi/3)*((k:ℝ)+1)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      simp [I,Finset.sum_const, nsmul_eq_mul,add_mul,mul_add,mul_comm]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hk (by positivity))

end ChaosF.S6
