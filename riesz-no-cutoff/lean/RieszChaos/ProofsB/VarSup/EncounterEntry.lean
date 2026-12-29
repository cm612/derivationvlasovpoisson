module

public import RieszChaos.ProofsB.VarSup.EncounterMass

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Metric Set

set_option maxHeartbeats 150000 in
/-- A kernel lower bound on the two support balls gives a lower bound on the
corresponding entry against the scaled bumps. -/
theorem varSup_entry_lower {α b c : ℝ} {m : ℕ} (hm : 1 ≤ m) (hb : 0 < b) (hc : 0 < c)
    {f : ℝ → Phase → ℝ} [IsFiniteMeasure (vlasovMeasure f 0)]
    (hlow : ∀ z ∈ closedBall (0 : Phase) (2*10+5), c ≤ f 0 z)
    {x y : Phase} (hx : x ∈ closedBall (0 : Phase) (2*10+4))
    (hy : y ∈ closedBall (0 : Phase) (2*10+4))
    (J : Phase → Phase → ℝ)
    (hi : Integrable (Function.uncurry J) ((vlasovMeasure f 0).prod (vlasovMeasure f 0)))
    (hJ : ∀ z ∈ closedBall x (1/(m:ℝ)), ∀ z' ∈ closedBall y (1/(m:ℝ)),
      b*(m:ℝ)^(α-1) ≤ J z z') :
    b * (c * varSupW ^ 2 / 4 ^ 6)^2 * (m:ℝ)^(α-7) ≤
      ∫ p : Phase × Phase, J p.1 p.2 * varSupBumpAt m y p.2 * varSupBumpAt m x p.1
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
  let μ := vlasovMeasure f 0
  let k := b * (m:ℝ)^(α-1)
  let W (p : Phase × Phase) := varSupBumpAt m x p.1 * varSupBumpAt m y p.2
  let L := c * varSupW ^ 2 / 4 ^ 6 * (1 / (m : ℝ)) ^ 3
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hk : 0 ≤ k := mul_nonneg hb.le (Real.rpow_nonneg hm0.le _)
  have hL : 0 ≤ L := by
    dsimp [L]
    positivity
  have hW (p : Phase × Phase) : 0 ≤ W p :=
    mul_nonneg (varSup_bump_nonneg m x p.1) (varSup_bump_nonneg m y p.2)
  have hWm : AEStronglyMeasurable W (μ.prod μ) :=
    (((varSup_bump_contDiff m x).continuous.comp continuous_fst).mul
      ((varSup_bump_contDiff m y).continuous.comp continuous_snd)).aestronglyMeasurable
  have hWb : ∀ᵐ p ∂(μ.prod μ), ‖W p‖ ≤ (m:ℝ)^3 * (m:ℝ)^3 :=
    Filter.Eventually.of_forall fun p => by
      rw [Real.norm_of_nonneg (hW p)]
      exact mul_le_mul (varSup_bump_le m x p.1) (varSup_bump_le m y p.2)
        (varSup_bump_nonneg m y p.2) (by positivity)
  have hWint : Integrable W (μ.prod μ) := Integrable.of_bound hWm _ hWb
  have hJW : Integrable (fun p : Phase × Phase => J p.1 p.2 * W p) (μ.prod μ) :=
    hi.mul_bdd hWm hWb
  have hsupport {a z : Phase} (hz : varSupBumpAt m a z ≠ 0) :
      z ∈ closedBall a (1 / (m:ℝ)) :=
    mem_closedBall.mpr ((varSup_bump_dist hm hz).le.trans
      (div_le_div_of_nonneg_left zero_le_one hm0 (by linarith)))
  have hmain : (∫ p, k * W p ∂(μ.prod μ)) ≤ ∫ p, J p.1 p.2 * W p ∂(μ.prod μ) := by
    refine integral_mono (hWint.const_mul k) hJW fun p => ?_
    by_cases hp : W p = 0
    · simp [hp]
    · exact mul_le_mul_of_nonneg_right
        (hJ p.1 (hsupport (left_ne_zero_of_mul hp)) p.2 (hsupport (right_ne_zero_of_mul hp)))
        (hW p)
  have hmassx : L ≤ ∫ z, varSupBumpAt m x z ∂μ :=
    varSup_mass_ge (show (0 : ℝ) ≤ 10 by norm_num) hc.le hlow hm hx
  have hmassy : L ≤ ∫ z, varSupBumpAt m y z ∂μ :=
    varSup_mass_ge (show (0 : ℝ) ≤ 10 by norm_num) hc.le hlow hm hy
  have heval : (∫ p, W p ∂(μ.prod μ)) =
      (∫ z, varSupBumpAt m x z ∂μ) * (∫ z, varSupBumpAt m y z ∂μ) :=
    integral_prod_mul _ _
  rw [integral_const_mul, heval] at hmain
  have hscale : b * (c * varSupW ^ 2 / 4 ^ 6)^2 * (m:ℝ)^(α-7) = k * (L * L) := by
    dsimp [k, L]
    have hexp : α - 7 = α - 1 - ((6 : ℕ) : ℝ) := by norm_num; ring
    rw [hexp, Real.rpow_sub_natCast hm0.ne']
    field_simp
  rw [hscale]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul hmassx hmassy hL (hL.trans hmassx)) hk).trans (hmain.trans_eq ?_)
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun p => by
    dsimp [W]
    ring

end RieszChaos.ProofsB
