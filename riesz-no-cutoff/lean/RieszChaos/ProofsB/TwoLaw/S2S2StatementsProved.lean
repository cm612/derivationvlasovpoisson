module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S2.S2StatementsProved
public import RieszChaos.ProofsB.TwoLaw.S2S2CondM
public import RieszChaos.ProofsB.TwoLaw.S2S2QClose

/-! Version for two laws of
`RieszChaos.ProofsB.S2.S2StatementsProved`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos

theorem s2_conditional_Q_close_proved_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : GPack α T f lawN lawD)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd2 : (row.d : ℝ) ≤ 2 - α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ lval : ℝ, IsS2Radius row N lval →
      ∀ t ∈ profileTimeInterval T, ∀ ξ : Phase,
        ∫ z : Phase,
            ‖predictionQ α χ row N lval (ξ.1 - z.1) (ξ.2 - z.2)
              - rieszKernel α (ξ.1 - z.1)‖ ∂(vlasovMeasure lawD t)
          ≤ C * lval ^ (1 + (row.d : ℝ)) :=
  s2_conditional_Q_close_gen hbase hχ hrow hα hd2

theorem s2_conditional_M_proved_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : GPack α T f lawN lawD)
    {chi : ℝ → ℝ} (hχ : SmoothCutoff chi) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd2 : (row.d : ℝ) ≤ 2 - α) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ lval : ℝ, IsS2Radius row N lval →
      ∀ t ∈ profileTimeInterval T, ∀ ξ : Phase,
        ∫ z : Phase,
            predictionM row N lval (ξ.1 - z.1) (ξ.2 - z.2)
              ∂(vlasovMeasure lawD t)
          ≤ C * (N : ℝ) ^ η :=
  s2_conditional_M_gen hbase hχ hrow hα hd2

end RieszChaos
