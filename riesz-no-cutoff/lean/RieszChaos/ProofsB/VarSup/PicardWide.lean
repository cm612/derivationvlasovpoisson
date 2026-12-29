module

public import RieszChaos.ProofsB.VarSup.PicardMesh

@[expose] public section

namespace RieszChaos.ProofsB

open VarSupPicard Filter

/-- The enlarged parameter box consists of four times the original box. -/
def VarSupWide (D : ℝ) (p : VarSupParams) : Prop :=
  VarSupBox varSupEll D ((4 : ℝ)⁻¹ • p)

/-- The pointwise series is homogeneous in all its parameter layers. -/
theorem varSup_series_scale (c : ℝ) (p : VarSupParams) :
    varSupSeries (c • p) = c • varSupSeries p := by
  funext z
  have h (j : ℕ) : varSupLayer (c • p) j z = c * varSupLayer p j z := by
    simp [varSupLayer, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
  simp only [varSupSeries, h, Pi.smul_apply, smul_eq_mul, tsum_mul_left]

private theorem scale_update (p : VarSupParams) (j : ℕ) (η : ParameterSpace (varSupEll j)) :
    (4 : ℝ) • Function.update ((4 : ℝ)⁻¹ • p) j ((4 : ℝ)⁻¹ • η) = Function.update p j η := by
  funext k
  by_cases hk : k = j
  · subst k
    norm_num [Pi.smul_apply, Function.update_self, smul_smul]
  · norm_num [Pi.smul_apply, Function.update_of_ne hk, smul_smul]

private theorem wide_background_scale (p : VarSupParams) (j : ℕ) :
    varSupBackground p j = (4 : ℝ) • varSupBackground ((4 : ℝ)⁻¹ • p) j := by
  unfold varSupBackground
  rw [← varSup_series_scale]
  simpa only [smul_zero] using congrArg varSupSeries (scale_update p j 0).symm

set_option maxHeartbeats 150000 in
/-- The enlarged parameter box gives the same perturbation input bounds
with a rescaled background constant. -/
theorem varSup_wide_input (D : ℝ) (M : ℕ) (hM : 6 ≤ M) :
    ∃ C : ℕ → ℝ, (∀ r, 0 ≤ C r) ∧ ∀ᶠ j : ℕ in atTop,
      ∀ p : VarSupParams, VarSupWide D p →
        PerturbInput M (2 ^ j) (varSupEll j) (2 * varSupAmplitude D j) C
          (varSupBackground p j) (varSupMesh j) := by
  choose B hB hb using varSup_smooth_series_bound D
  choose A _ ha using varSup_bumps_sum
  let C (r : ℕ) := max (4 * B r) (A r)
  have hC (r : ℕ) : 0 ≤ C r := (mul_nonneg (by norm_num) (hB r)).trans (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  filter_upwards [varSup_amplitude_small D M, eventually_ge_atTop (1 : ℕ)] with j hsmall hj
  intro p hp
  have hbox := varSup_background_box (show VarSupBox varSupEll D ((4 : ℝ)⁻¹ • p) from hp) j
  have hsmooth := varSup_series_smooth hbox
  have hm : 2 ≤ (2 : ℕ) ^ j := by
    simpa only [pow_one] using (pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hj)
  refine
    { M_ge := hM
      m_ge := hm
      a_pos := mul_pos (by norm_num) (varSup_amplitude_pos D j)
      a_small := hsmall
      const_nonneg := hC
      background_reg := ?_
      bump_reg := fun i => (varSup_mesh_smooth j i).of_le (by simp)
      background_bound := ?_
      bumps_bound := fun r _ z => ?_ }
  · rw [wide_background_scale]
    exact (hsmooth.const_smul (4 : ℝ)).of_le (by simp)
  · intro r _ z
    have hc : ContDiffAt ℝ r (varSupBackground ((4 : ℝ)⁻¹ • p) j) z :=
      hsmooth.contDiffAt.of_le (by simp)
    rw [wide_background_scale, iteratedFDeriv_const_smul_apply hc, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    exact (mul_le_mul_of_nonneg_left (hb r _ hbox z) (by norm_num)).trans (le_max_left _ _)
  · exact (ha r _ (one_le_two.trans hm) z).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

set_option maxHeartbeats 150000 in
/-- Replacing one parameter layer in the enlarged box produces the same
normalized density as the corresponding finite perturbation. -/
theorem varSup_wide_datum (L : ℝ) {D : ℝ} {p : VarSupParams}
    (hp : VarSupWide D p) (j : ℕ) (η : ParameterSpace (varSupEll j)) :
    PerturbDatum L (varSupBackground p j) (varSupMesh j) η =
      varSupDatum L (varSupSeries (Function.update p j η)) := by
  have hsplit : varSupSeries (Function.update p j η) =
      fun z => varSupBackground p j z + ∑ i, η i * varSupMesh j i z := by
    rw [← scale_update p j η, varSup_series_scale, varSup_series_split
      (show VarSupBox varSupEll D ((4 : ℝ)⁻¹ • p) from hp), wide_background_scale p j]
    funext z
    simp only [Pi.smul_apply, smul_eq_mul, mul_add, PiLp.smul_apply,
      mul_assoc, ← Finset.mul_sum]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc, ← mul_assoc]
    norm_num
  rw [hsplit]
  have hw : PerturbWeight L (varSupBackground p j) (varSupMesh j) η =
      varSupTilt L (fun z => varSupBackground p j z + ∑ i, η i * varSupMesh j i z) := by
    funext z
    unfold PerturbWeight varSupTilt
    rw [add_assoc (-japaneseBracket z + Real.sin (L * (velocity z) 0))]
  funext z
  unfold PerturbDatum varSupDatum
  rw [hw]

end RieszChaos.ProofsB
