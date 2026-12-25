module

public import RieszChaos.ProofsB.Target2FinalFix

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace BigOperators ENNReal

namespace RieszChaos.ProofsB

open RieszChaos

noncomputable section

/-- Exact frozen statement of `pathLoss_eq_field_truncated_p32`, closed from
`m16T2_formula_bound` through the pointwise identification of
`pathLossTruncatedTransportField` with `truncatedTransportFormula`. -/
theorem pathLoss_eq_field_truncated_p32_closed {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame 2 T f Φ)
    : ∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ref : PathLossReference) (W : Phase → ℝ),
        (ref = .mixture → IsReferenceMixtureDensity W M) →
        ∀ (N : ℕ), 2 ≤ N →
      ∀ (S : ℝ → Config N → Config N), IsRieszParticleFlow 2 S →
      ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∀ a : ℝ → Phase → ℝ, IsBackwardTest 2 T f Φ a →
        ∀ m : ℕ, 1 ≤ m →
        IsCbOneBound (a s) ((m : ℝ) ^ 4) →
          (Integrable (fun Z : Config N =>
              |pathLossTruncatedTransportField T S Φ a m s Z| ^ (3 / 2 : ℝ))
            (referenceLaw f W N ref s)) ∧
          configLpNorm (referenceLaw f W N ref s) (3 / 2 : ℝ)
              (fun Z : Config N =>
                pathLossTruncatedTransportField T S Φ a m s Z)
            ≤ C * (m : ℝ) ^ 4 * (N : ℝ) ^ (-(1 / 6 : ℝ)) *
                (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) :=
  pathLoss_eq_field_truncated_p32_of_formula_bound hbase hframe
    (m16T2_formula_bound hbase hframe)

end

end RieszChaos.ProofsB
