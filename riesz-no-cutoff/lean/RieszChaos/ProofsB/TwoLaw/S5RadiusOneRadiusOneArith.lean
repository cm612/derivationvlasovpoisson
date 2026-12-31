module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S5.RadiusOne.RadiusOneArith
public import RieszChaos.ProofsB.TwoLaw.S5RadiusOneRadiusOnePrelim

/-! Version for two laws of
`RieszChaos.ProofsB.S5.RadiusOne.RadiusOneArith`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.M2RadiusOne

open RieszChaos

noncomputable def m2Dstar_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : GPath α T f)
    (row : ScalesRow) (N : ℕ) (C C1 : ℝ) : ℝ :=
  max (m2IndependentDerivBound_gen (α := α) (T := T) (f := f) hf)
    (2 / (1 - 9 * C1 * ((C + 1) * predictionTarget row N 0)))

lemma eventually_m2Dstar_le_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : GPath α T f)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    {M : ℝ} (hM : 0 ≤ M) :
    ∀ᶠ N : ℕ in atTop,
      m2Dstar_gen (α := α) (T := T) (f := f) hf row N 1 M ≤
        max (m2IndependentDerivBound_gen (α := α) (T := T) (f := f) hf) 4 := by
  have hT0lim := tendsto_predictionTarget_zero_zero row hrow
  have hKsmall := eventually_const_mul_le_one
    (f := fun N : ℕ => predictionTarget row N 0)
    (a := 36 * M) hT0lim
  filter_upwards [hKsmall, eventually_ge_atTop 1] with N hK hN
  let Dind := m2IndependentDerivBound_gen (α := α) (T := T) (f := f) hf
  let K : ℝ := 9 * M * ((1 + 1 : ℝ) * predictionTarget row N 0)
  have hT0pos : 0 < predictionTarget row N 0 := predictionTarget_pos row hrow hN 0
  have hKnonneg : 0 ≤ K := by
    dsimp [K]
    positivity
  have hKle : K ≤ 1 / 2 := by
    dsimp [K]
    nlinarith
  have hden : 1 - K ≥ 1 / 2 := by linarith
  have hfrac : 2 / (1 - K) ≤ 4 := by
    have hpos : 0 < 1 - K := by linarith
    rw [div_le_iff₀ hpos]
    linarith
  have hDindnonneg : 0 ≤ Dind := m2IndependentDerivBound_nonneg_gen hf
  change max Dind (2 / (1 - K)) ≤ max Dind 4
  exact max_le_max (le_refl Dind) hfrac

end RieszChaos.ProofsB.M2RadiusOne
