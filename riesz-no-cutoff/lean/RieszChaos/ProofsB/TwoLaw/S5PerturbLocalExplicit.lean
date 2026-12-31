module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S5.Perturb.LocalExplicit
public import RieszChaos.ProofsB.TwoLaw.S5LocalS5IndependentDerivExplicit

/-! Version for two laws of
`RieszChaos.ProofsB.S5.Perturb.LocalExplicit`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.S5Perturb

open RieszChaos

noncomputable def independentScaledPathDerivInputExplicit_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hf : GPath α T f) (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    {b h lval : ℝ} (hb : 0 < b) (_hl : 0 < lval) (hhpos : 0 < h) (hh1 : h ≤ 1)
    (hbh : b ≤ h) :
    ScaledPathDerivInput b h lval (fun r z => independentPath Φ s r z) 1 where
  D := fun m => if m = 1 then independentScaledDerivBoundExplicit_gen (α := α) (T := T) (f := f) hf else 0
  D_nonneg := fun m => by
    by_cases hm : m = 1
    · simp only [hm, ↓reduceIte]
      exact independentScaledDerivBoundExplicit_nonneg_gen (α := α) (T := T) (f := f) hf
    · simp [hm]
  contDiff := fun r hr =>
    contDiff_scaledPath_independent hΦ hs hh1 hr
  deriv := fun r hr m hm1 hmj z => by
    have hm : m = 1 := by omega
    subst hm
    simp only [↓reduceIte]
    rw [pow_zero, mul_one, norm_iteratedFDeriv_one]
    exact independentScaledDerivBoundExplicit_spec_gen (α := α) (T := T) (f := f) (Φ := Φ)
      hf hΦ hs hT hb hhpos hh1 hbh r hr z

end RieszChaos.S5Perturb
