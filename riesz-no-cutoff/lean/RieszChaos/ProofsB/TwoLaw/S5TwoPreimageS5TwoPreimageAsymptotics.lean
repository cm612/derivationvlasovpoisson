module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S5.TwoPreimage.S5TwoPreimageAsymptotics
public import RieszChaos.ProofsB.TwoLaw.S5LocalS5LocalDerivBase

/-! Version for two laws of
`RieszChaos.ProofsB.S5.TwoPreimage.S5TwoPreimageAsymptotics`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open Filter Topology
open scoped Real BigOperators

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S5TwoPreimage

open RieszChaos

theorem eventually_vlasovField_lipschitz_absorption_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : GPath α T f)
    (row : ScalesRow) (hrow : IsSignScaleRow row) :
    ∀ᶠ N : ℕ in atTop,
      ∃ K : ℝ, 1 ≤ K ∧
        (∀ t ∈ profileTimeInterval T, ∀ z z' : Phase,
          ‖vlasovField α f t z - vlasovField α f t z'‖ ≤ K * ‖z - z'‖) ∧
        K * Real.exp K * signH row N ≤ 1 := by
  obtain ⟨K, hK1, hKL⟩ := exists_vlasovField_lipschitz_base_gen hf
  filter_upwards [eventually_exp_mul_signH_le_one row hrow K] with N hN
  exact ⟨K, hK1, hKL, hN⟩

end RieszChaos.ProofsB.S5TwoPreimage
