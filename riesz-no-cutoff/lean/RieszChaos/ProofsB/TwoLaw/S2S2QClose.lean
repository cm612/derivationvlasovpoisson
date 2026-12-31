module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S2.S2QClose
public import RieszChaos.ProofsB.TwoLaw.DensityBounds
public import RieszChaos.ProofsB.TwoLaw.S2S2QCloseVolume

/-! Version for two laws of
`RieszChaos.ProofsB.S2.S2QClose`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos

theorem s2_conditional_Q_close_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : GPack α T f lawN lawD)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd2 : (row.d : ℝ) ≤ 2 - α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ lval : ℝ, IsS2Radius row N lval →
      ∀ t ∈ profileTimeInterval T, ∀ ξ : Phase,
        ∫ z : Phase,
            ‖predictionQ α χ row N lval (ξ.1 - z.1) (ξ.2 - z.2)
              - rieszKernel α (ξ.1 - z.1)‖ ∂(vlasovMeasure lawD t)
          ≤ C * lval ^ (1 + (row.d : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := s2_Q_close_volume_bound_gen hbase hχ hrow hα hd2
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hC] with N hN
  intro lval hlval t ht ξ
  have hEq : (∫ z : Phase,
        ‖predictionQ α χ row N lval (ξ.1 - z.1) (ξ.2 - z.2)
          - rieszKernel α (ξ.1 - z.1)‖ ∂(vlasovMeasure lawD t))
      = ∫ z : Phase, lawD t z *
          ‖predictionQ α χ row N lval (ξ.1 - z.1) (ξ.2 - z.2)
            - rieszKernel α (ξ.1 - z.1)‖ ∂(volume : Measure Phase) := by
    rw [ProofsB.densityPackage_vlasov_integral_gen hbase ht
      (fun z : Phase => ‖predictionQ α χ row N lval (ξ.1 - z.1) (ξ.2 - z.2)
        - rieszKernel α (ξ.1 - z.1)‖)]
    simp [smul_eq_mul]
  rw [hEq]
  exact hN lval hlval t ht ξ

end RieszChaos
