module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S10.R1.R1LeafJ
public import RieszChaos.ProofsB.TwoLaw.S10R1R1Engine

/-! Version for two laws of
`RieszChaos.ProofsB.S10.R1.R1LeafJ`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S10.R1

open RieszChaos RieszChaos.ProofsB

lemma Jker_le_poly_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} {flow : IndependentVlasovFlow α T f}
    {row : ScalesRow} (hframe : IsVlasovFrame α T f flow.Φ)
    (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hl : IsS2Radius row N lval) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (z z' : Phase) :
    Jker row N lval flow.Φ s z z' ≤ 130 * (N : ℝ) := by
  unfold Jker
  have hK := predictionJKernelOffDiag_le_poly_gen hframe hrow hN hl hs z z'
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h1 : (1 / (N : ℝ)) * predictionJKernelOffDiag row N lval flow.Φ s z z'
      ≤ (1 / (N : ℝ)) * (130 * (N : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_left hK (by positivity)
  have h2 : (1 / (N : ℝ)) * (130 * (N : ℝ) ^ 2) = 130 * (N : ℝ) := by
    field_simp [ne_of_gt hNpos]
  linarith

end RieszChaos.ProofsB.S10.R1
