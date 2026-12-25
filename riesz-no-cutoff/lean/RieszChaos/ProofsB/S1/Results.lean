module

public import RieszChaos.ProofsB.S1.Scale
public import RieszChaos.ProofsB.S1.SmoothExtend
public import RieszChaos.ProofsB.S1.CrossAux
public import RieszChaos.ProofsB.S1.RadiusDeriv
public import RieszChaos.ProofsB.S1.RadiusGrad
public import RieszChaos.ProofsB.S1.CurlSupport
public import RieszChaos.ProofsB.S1.Divergence
public import RieszChaos.ProofsB.S1.CurlExplicit
public import RieszChaos.ProofsB.S1.Pointwise
public import RieszChaos.ProofsB.S1.CalculusAux
public import RieszChaos.ProofsB.S1.DerivativeBounds
public import RieszChaos.ProofsB.S1.TransitionDeriv
public import RieszChaos.ProofsB.S1.TransitionBound
public import RieszChaos.ProofsB.S1.FinalDeriv

/-!
# Job S1: complete collection of proved `Q_l` estimates

All statements of `S1.Statements` (with the two corrections documented in
`REPORT.md`: the sharp pointwise bound `C |Y|^{-α}` replaces the false
`C B (B+|Y|)^{-(1+α)}`, and the kernel-comparison bound carries the
hypothesis `B ≤ |Y|`) together with the plan-weight form
`C (1 + (B+|Y|)^{-(1+α)})`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace Matrix BigOperators ContDiff

namespace RieszChaos

/-- Plan-weight pointwise bound `|Q_l| ≤ C (1 + (B_l + |Y|)^{-(1+α)})`
(matches `M^l = 1 + (B_l + |Y|)^{-2+d}` in the text, with `α = 1 - d`). -/
lemma predictionQ_norm_le_plan {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) (row : ScalesRow) (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y W : Pos),
      ‖predictionQ α χ row N lval Y W‖ ≤
        C * (1 + (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α))) := by
  obtain ⟨C, hC0, hC⟩ := predictionQ_norm_le_bracket hα hχ row hd hN hl hlh
  refine ⟨C, hC0, ?_⟩
  intro Y W
  have hB : 0 < predictionRadius row N lval W := predictionRadius_pos row hN hl W
  have hLpos : 0 < predictionRadius row N lval W + ‖Y‖ :=
    add_pos_of_pos_of_nonneg hB (norm_nonneg Y)
  have hineq : (predictionRadius row N lval W + ‖Y‖) ^ (-α) ≤
      1 + (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) := by
    rcases le_or_gt 1 (predictionRadius row N lval W + ‖Y‖) with h1 | h1
    · have hle1 : (predictionRadius row N lval W + ‖Y‖) ^ (-α) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith [hα.pos])
      have hpownn : 0 ≤ (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) :=
        Real.rpow_nonneg hLpos.le _
      linarith
    · have hpow : (predictionRadius row N lval W + ‖Y‖) ^ (-α) =
          (predictionRadius row N lval W + ‖Y‖) *
            (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) := by
        have hsum : (1 : ℝ) + (-(1 + α)) = -α := by ring
        calc (predictionRadius row N lval W + ‖Y‖) ^ (-α)
            = (predictionRadius row N lval W + ‖Y‖) ^ ((1 : ℝ) + (-(1 + α))) := by
              rw [hsum]
          _ = (predictionRadius row N lval W + ‖Y‖) ^ (1 : ℝ) *
                (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) :=
              Real.rpow_add hLpos 1 (-(1 + α))
          _ = (predictionRadius row N lval W + ‖Y‖) *
                (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) := by
              rw [Real.rpow_one]
      have hpownn : 0 ≤ (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) :=
        Real.rpow_nonneg hLpos.le _
      have hmul : (predictionRadius row N lval W + ‖Y‖) *
          (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) ≤
          1 * (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) :=
        mul_le_mul_of_nonneg_right h1.le hpownn
      linarith
  calc ‖predictionQ α χ row N lval Y W‖
      ≤ C * (predictionRadius row N lval W + ‖Y‖) ^ (-α) := hC Y W
    _ ≤ C * (1 + (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α))) :=
        mul_le_mul_of_nonneg_left hineq hC0

end RieszChaos
