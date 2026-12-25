module

public import RieszChaos.ProofsB.S2.S2QCloseVolume

/-!
# Conditional mean (1) before `eq:caps`

`E_k |Q_l - K| ≲ l^{1+d}`, uniformly at every offset `t ∈ [0,T+1]` and
conditionally on the fixed mark `ξ`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace RieszChaos

/-- Conditional mean (1) before `eq:caps`:
`E_k |Q_l - K| ≲ l^{1+d}`, uniformly at every offset `t ∈ [0,T+1]` and
conditionally on either mark `ξ`. -/
theorem s2_conditional_Q_close
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd2 : (row.d : ℝ) ≤ 2 - α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ lval : ℝ, IsS2Radius row N lval →
      ∀ t ∈ profileTimeInterval T, ∀ ξ : Phase,
        ∫ z : Phase,
            ‖predictionQ α χ row N lval (ξ.1 - z.1) (ξ.2 - z.2)
              - rieszKernel α (ξ.1 - z.1)‖ ∂(vlasovMeasure f t)
          ≤ C * lval ^ (1 + (row.d : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := s2_Q_close_volume_bound hbase hχ hrow hα hd2
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hC] with N hN
  intro lval hlval t ht ξ
  have hEq : (∫ z : Phase,
        ‖predictionQ α χ row N lval (ξ.1 - z.1) (ξ.2 - z.2)
          - rieszKernel α (ξ.1 - z.1)‖ ∂(vlasovMeasure f t))
      = ∫ z : Phase, f t z *
          ‖predictionQ α χ row N lval (ξ.1 - z.1) (ξ.2 - z.2)
            - rieszKernel α (ξ.1 - z.1)‖ ∂(volume : Measure Phase) := by
    rw [ProofsB.densityPackage_vlasov_integral hbase.toC2 ht
      (fun z : Phase => ‖predictionQ α χ row N lval (ξ.1 - z.1) (ξ.2 - z.2)
        - rieszKernel α (ξ.1 - z.1)‖)]
    simp [smul_eq_mul]
  rw [hEq]
  exact hN lval hlval t ht ξ

end RieszChaos
