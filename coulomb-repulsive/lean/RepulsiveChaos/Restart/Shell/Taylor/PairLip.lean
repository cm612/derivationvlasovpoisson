module

public import RepulsiveChaos.Restart.Shell.Taylor.FlowLip
public import RepulsiveChaos.Likelihood.ShellProof

/-! Pointwise Lipschitz estimate of the pair term in its first mark (ST8, pair part). -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology

/-- Split of the difference of two inner products. -/
theorem inner_diff_split_le (p p' k k' : Pos) :
    ‖inner ℝ p k - inner ℝ p' k'‖ ≤ ‖p - p'‖ * ‖k‖ + ‖p'‖ * ‖k - k'‖ := by
  have e : inner ℝ p k - inner ℝ p' k' = inner ℝ (p - p') k + inner ℝ p' (k - k') := by
    rw [inner_sub_left, inner_sub_right]; ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_inner_le_norm _ _)
  · exact (norm_inner_le_norm _ _)

/-- The score difference against a fixed mark is bounded by `C` times the minimum of `2` and the distance. -/
theorem score_diff_min_le {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {s : ℝ} (hs : s ∈ paddedWindow T pad) (a b : Phase) :
    ‖score f s a - score f s b‖ ≤ C * min 2 ‖a - b‖ := by
  have hC0 : 0 ≤ C := hf.C_pos.le
  rw [mul_min_of_nonneg _ _ hC0]
  refine le_min ?_ ?_
  · have h1 := shell_score_norm_le hf hs a
    have h2 := shell_score_norm_le hf hs b
    have := norm_sub_le (score f s a) (score f s b)
    linarith
  · exact shell_score_lip hf hs a b

/-- Pointwise pair-term estimate in the first mark. -/
theorem pair_diff_pointwise {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {s : ℝ} (hs : s ∈ paddedWindow T pad) {K : Pos → Pos} {Mk Lk : ℝ}
    (hKb : ∀ x, ‖K x‖ ≤ Mk) (hKL : ∀ x y, ‖K x - K y‖ ≤ Lk * ‖x - y‖) (a a' b : Phase) :
    ‖pairScore f K s a b - pairScore f K s a' b‖ ≤
      C * ‖a - a'‖ * Mk + C * min 2 ‖a' - b‖ * (Lk * ‖a.1 - a'.1‖) := by
  have hC0 : 0 ≤ C := hf.C_pos.le
  unfold pairScore
  have hsplit := inner_diff_split_le (score f s a - score f s b) (score f s a' - score f s b)
    (K (a.1 - b.1)) (K (a'.1 - b.1))
  have hd : (score f s a - score f s b) - (score f s a' - score f s b) = score f s a - score f s a' := by
    abel
  have hk : (a.1 - b.1) - (a'.1 - b.1) = a.1 - a'.1 := by abel
  rw [hd] at hsplit
  refine hsplit.trans ?_
  have h1 : ‖score f s a - score f s a'‖ ≤ C * ‖a - a'‖ := shell_score_lip hf hs a a'
  have h2 := score_diff_min_le hf hs a' b
  have h3 : ‖K (a.1 - b.1) - K (a'.1 - b.1)‖ ≤ Lk * ‖a.1 - a'.1‖ := by
    have := hKL (a.1 - b.1) (a'.1 - b.1)
    rwa [hk] at this
  have hKn : ‖K (a.1 - b.1)‖ ≤ Mk := hKb _
  have hA : ‖score f s a - score f s a'‖ * ‖K (a.1 - b.1)‖ ≤ C * ‖a - a'‖ * Mk :=
    mul_le_mul h1 hKn (norm_nonneg _) (by positivity)
  have hB : ‖score f s a' - score f s b‖ * ‖K (a.1 - b.1) - K (a'.1 - b.1)‖ ≤
      C * min 2 ‖a' - b‖ * (Lk * ‖a.1 - a'.1‖) :=
    mul_le_mul h2 h3 (norm_nonneg _) (by positivity)
  linarith

end RepulsiveChaos
