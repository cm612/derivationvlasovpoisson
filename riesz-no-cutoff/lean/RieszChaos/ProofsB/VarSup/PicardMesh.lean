module

public import RieszChaos.ProofsB.VarSup.PicardInput
public import RieszChaos.ProofsB.VarSup.SmoothSplit

/-! # The dyadic mesh supplies the input for the local perturbation problem -/

@[expose] public section

namespace RieszChaos.ProofsB

open VarSupPicard Filter

theorem varSup_mesh_input (D : ℝ) (M : ℕ) (hM : 6 ≤ M) :
    ∃ C : ℕ → ℝ, (∀ r, 0 ≤ C r) ∧ ∀ᶠ j : ℕ in atTop,
      ∀ p : VarSupParams, VarSupBox varSupEll D p →
        PerturbInput M (2 ^ j) (varSupEll j) (2 * varSupAmplitude D j) C
          (varSupBackground p j) (varSupMesh j) := by
  choose B hB hb using varSup_smooth_series_bound D
  choose A _ ha using varSup_bumps_sum
  let C (r : ℕ) := max (B r) (A r)
  refine ⟨C, fun r => (hB r).trans (le_max_left _ _), ?_⟩
  filter_upwards [varSup_amplitude_small D M, eventually_ge_atTop (1 : ℕ)] with j hsmall hj
  intro p hp
  have hbox := varSup_background_box hp j
  have hm : 2 ≤ (2 : ℕ) ^ j := by
    simpa only [pow_one] using (pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hj)
  refine
    { M_ge := hM
      m_ge := hm
      a_pos := mul_pos (by norm_num) (varSup_amplitude_pos D j)
      a_small := hsmall
      const_nonneg := fun r => (hB r).trans (le_max_left _ _)
      background_reg := (varSup_series_smooth hbox).of_le (by simp)
      bump_reg := fun i => (varSup_mesh_smooth j i).of_le (by simp)
      background_bound := fun r _ z => (hb r _ hbox z).trans (le_max_left _ _)
      bumps_bound := fun r _ z => ?_ }
  exact (ha r _ (one_le_two.trans hm) z).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

theorem varSup_mesh_datum (L : ℝ) {D : ℝ} {p : VarSupParams}
    (hp : VarSupBox varSupEll D p) (j : ℕ) (η : ParameterSpace (varSupEll j)) :
    PerturbDatum L (varSupBackground p j) (varSupMesh j) η =
      varSupDatum L (varSupSeries (Function.update p j η)) := by
  rw [varSup_series_split hp j η]
  have hw : PerturbWeight L (varSupBackground p j) (varSupMesh j) η =
      varSupTilt L (fun z => varSupBackground p j z + ∑ i, η i * varSupMesh j i z) := by
    funext z
    unfold PerturbWeight varSupTilt
    rw [add_assoc (-japaneseBracket z + Real.sin (L * (velocity z) 0))]
  funext z
  unfold PerturbDatum varSupDatum
  rw [hw]

end RieszChaos.ProofsB
