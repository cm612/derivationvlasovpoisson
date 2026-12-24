module
public import RepulsiveChaos.Blocks.Comparison.Defs
public import RepulsiveChaos.Blocks.Comparison.PairScalar
public import RepulsiveChaos.Blocks.Score
public import RepulsiveChaos.Step.Virial
public import RepulsiveChaos.Infra.Flow.Good

/-! (LW2-5) One pair (plan `BlockTestSplit.lean`, Part LW): the absolute pair work `pairAbs` is bounded by the
pair force `F` (with the score-difference constant of `score_difference_bound`), by `s² + F v`, and `F r ≤ s²`;
the scalar core is `lw_pair_scalar`, the cap on `coreForce` is `virial_core_cap`.
Does not import `Blocks/Endgame.lean`. -/

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open MeasureTheory Set Classical

/-- (LW2-5) One pair: there is `Cs` (depending on the data only) with, for every pair of distinct labels at block time `u` of a block with `RepulsiveData`, `b.σ ∈ (0,1)`, `N ≥ 1`,
(a) `pairAbs b u i j ≤ Cs * physicalPairForce b.δ b.σ (blockPath b u) i j`, (b) `pairAbs b u i j ≤ Cs * (scatterS² + F_ij * pairSpeed (blockPath b u) i j)`, (c) `F_ij * pairDist ≤ scatterS²`.
Route: `|⟨v, w⟩| ≤ ‖v‖‖w‖`, `‖score z - score z'‖ ≤ Cs min 1 (‖Δx‖+‖Δv‖)` (`score_difference_bound`, RC4: `field_score_derivatives` `j = 0, 1`, mean value), `F = q‖coreForce‖`, and for `r = ‖x‖`: `r ≥ ε`: `‖coreForce‖ ≤ r⁻²`, so `F r ≤ q/ε = s²`; `r < ε`: `‖coreForce‖ ≤ r^{-σ} ε^{σ-2}`-type bound from `coreForce` (σ ≤ 1), `F r ≤ q/ε`.
Here `s² = q/ε` (`scatterS` is `√(q/ε)`: `Real.sq_sqrt`).  [~60 lines] -/
theorem pair_abs_facts (T pad Cdata cdata : ℝ) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∀ (N : ℕ), 1 ≤ N → ∀ (b : PhysicalBlock N), RepulsiveData T pad Cdata cdata b.f → 0 < b.σ → b.σ < 1 →
      ∀ u : ℝ, b.t₀ + u ∈ paddedWindow T pad → ∀ i j : Fin N,
        pairAbs b u i j ≤ Cs * physicalPairForce b.δ b.σ (blockPath b u) i j ∧
        pairAbs b u i j ≤ Cs * ((scatterS b.δ N)^2 + physicalPairForce b.δ b.σ (blockPath b u) i j * pairSpeed (blockPath b u) i j) ∧
        physicalPairForce b.δ b.σ (blockPath b u) i j * pairDist (blockPath b u) i j ≤ (scatterS b.δ N)^2 := by
  obtain ⟨C, hC, hsd⟩ := score_difference_bound T pad Cdata cdata
  refine ⟨C, hC, fun N hN b hf hσ hσ' u hu i j => ?_⟩
  have hε : 0 < coreRadius b.δ N := coreRadius_pos hN b.δ
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hs : (scatterS b.δ N)^2 = charge N / coreRadius b.δ N := by
    unfold scatterS
    exact Real.sq_sqrt (div_nonneg hq hε.le)
  have hF : 0 ≤ physicalPairForce b.δ b.σ (blockPath b u) i j := by
    unfold physicalPairForce; positivity
  have hcap : physicalPairForce b.δ b.σ (blockPath b u) i j ≤
      charge N * (4/(coreRadius b.δ N + pairDist (blockPath b u) i j)^2) := by
    unfold physicalPairForce pairDist
    exact mul_le_mul_of_nonneg_left (virial_core_cap hε hσ' ((blockPath b u i).1-(blockPath b u j).1)) hq
  have hscore : ‖score b.f (b.t₀+u) (blockPath b u i) - score b.f (b.t₀+u) (blockPath b u j)‖ ≤
      C * min 1 (pairDist (blockPath b u) i j + pairSpeed (blockPath b u) i j) :=
    hsd b.f hf (b.t₀+u) hu _ _
  have hwork : pairAbs b u i j ≤ physicalPairForce b.δ b.σ (blockPath b u) i j *
      ‖score b.f (b.t₀+u) (blockPath b u i) - score b.f (b.t₀+u) (blockPath b u j)‖ := by
    unfold pairAbs physicalPairForce
    refine (abs_real_inner_le_norm _ _).trans (le_of_eq ?_)
    rw [norm_smul, Real.norm_of_nonneg hq]
  obtain ⟨ha, hb, hc⟩ := lw_pair_scalar (coreRadius b.δ N) (charge N) (pairDist (blockPath b u) i j)
    (pairSpeed (blockPath b u) i j) C (physicalPairForce b.δ b.σ (blockPath b u) i j) (pairAbs b u i j)
    (‖score b.f (b.t₀+u) (blockPath b u i) - score b.f (b.t₀+u) (blockPath b u j)‖)
    hε hq (norm_nonneg _) (norm_nonneg _) hC.le hF (norm_nonneg _) hcap hscore hwork
  refine ⟨ha, ?_, ?_⟩
  · rw [hs]; exact hb
  · rw [hs]; exact hc

end RepulsiveChaos.BlockTestSplit
