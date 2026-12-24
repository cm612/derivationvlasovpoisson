module
public import RepulsiveChaos.Setting.Basic
public import RepulsiveChaos.Likelihood.ShellProof

/-! Score difference bound (RC4). Upstream of `Blocks/Impulse.lean`; uses the
uniform bound and the Lipschitz bound of the score from `Likelihood/ShellProof.lean`. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

/-- (RC4) Score difference: `‖score f t z - score f t z'‖ ≤ C min(1, ‖z.1-z'.1‖+‖z.2-z'.2‖)`.
The score is bounded by `Cdata` and Lipschitz with constant `Cdata` on phase space
(`shell_score_norm_le`, `shell_score_lip`); the constant is `2|Cdata|+1`, independent of `f`. -/
theorem score_difference_bound (T pad Cdata cdata : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f → ∀ t ∈ paddedWindow T pad, ∀ z z' : Phase,
      ‖score f t z-score f t z'‖ ≤ C*min 1 (‖z.1-z'.1‖+‖z.2-z'.2‖) := by
  refine ⟨2*|Cdata|+1, by positivity, ?_⟩
  intro f hf t ht z z'
  have hC : 0 < Cdata := hf.C_pos
  have hCabs : Cdata ≤ |Cdata| := le_abs_self _
  have hsum0 : 0 ≤ ‖z.1-z'.1‖+‖z.2-z'.2‖ := by positivity
  have hnorm : ‖z - z'‖ ≤ ‖z.1-z'.1‖+‖z.2-z'.2‖ := by
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have hbd : ∀ w, ‖score f t w‖ ≤ Cdata := fun w => shell_score_norm_le hf ht w
  have hL : ‖score f t z - score f t z'‖ ≤ Cdata * ‖z - z'‖ := shell_score_lip hf ht z z'
  have hdiff2 : ‖score f t z - score f t z'‖ ≤ 2*Cdata := by
    calc ‖score f t z - score f t z'‖ ≤ ‖score f t z‖ + ‖score f t z'‖ := norm_sub_le _ _
      _ ≤ 2*Cdata := by linarith [hbd z, hbd z']
  rcases le_total 1 (‖z.1-z'.1‖+‖z.2-z'.2‖) with h1 | h1
  · rw [min_eq_left h1]
    linarith
  · rw [min_eq_right h1]
    have hA : ‖score f t z - score f t z'‖ ≤ Cdata * (‖z.1-z'.1‖+‖z.2-z'.2‖) :=
      le_trans hL (mul_le_mul_of_nonneg_left hnorm hC.le)
    have hB : Cdata * (‖z.1-z'.1‖+‖z.2-z'.2‖) ≤ (2*|Cdata|+1) * (‖z.1-z'.1‖+‖z.2-z'.2‖) :=
      mul_le_mul_of_nonneg_right (by linarith [abs_nonneg Cdata]) hsum0
    linarith

end RepulsiveChaos
