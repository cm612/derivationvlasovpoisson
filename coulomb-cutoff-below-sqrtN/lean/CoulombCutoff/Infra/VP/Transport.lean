module

public import CoulombCutoff.Infra.VP.Characteristics
public import CoulombCutoff.Setting.Data
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Transport along characteristics

Realises "`f_t = f_s ∘ φ_{s,t}`", conservation of the measure `f_t dz` along characteristics and
positivity of `f_t` (infrastructure I4; nodes A.I4.2, A.I4.3; R4.2.1 first step, R4.4.1, R4.4.3,
R4.4.17a). With `φ s t z` the position at `s` of the characteristic through `z` at `t`:
`f s (φ s t z) = f t z`; `φ s t` preserves Lebesgue measure on `Phase` (Liouville for the
time-dependent field `(v, E_t(x))`, needs A.I2.3) and pushes `f_t dz` to `f_s dz`.
Differs from the paper: positivity of `f_t` (all `t`) is made explicit, from the datum's.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- `f` is constant along characteristics (A.I4.2): `f_s (φ_{s,t} z) = f_t z`. -/
theorem vpSolution_comp_characteristic {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) {φ : ℝ → ℝ → Phase → Phase}
    (h : IsVlasovCharacteristic ω f φ) (s t : ℝ) (z : Phase) : f s (φ s t z) = f t z := by
  sorry

/-- Positivity of the solution at all times (A.I4.2; part of the regularity needed in R4.2.1):
`f_t > 0` if `f_0 = f_in` is a short datum. -/
theorem vpSolution_pos {ω c M B : ℝ} (hω : ω = 1 ∨ ω = -1) {fin : Phase → ℝ}
    (hfin : IsShortDatum c M B fin) {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f)
    (hf0 : f 0 = fin) (t : ℝ) (z : Phase) : 0 < f t z := by
  sorry

/-- Liouville for the characteristic flow (A.I4.3, needs A.I2.3): `φ_{s,t}` preserves Lebesgue
measure on `Phase`. The uniform Lipschitz bound on `E_t` is a hypothesis (REVIEW_FINDINGS F7); it
is discharged by `eq:bounds` (`∇E_t` bounded, `vp_bounds`) after transport. -/
theorem measurePreserving_characteristic {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) {K : NNReal}
    (hLip : ∀ t, LipschitzWith K (selfField ω f t)) {φ : ℝ → ℝ → Phase → Phase}
    (h : IsVlasovCharacteristic ω f φ) (s t : ℝ) :
    MeasurePreserving (φ s t) volume volume := by
  sorry

/-- `φ_{s,t}` pushes `f_t dz` to `f_s dz` (A.I4.3); the Lipschitz hypothesis on `E_t` is as in
`measurePreserving_characteristic`. -/
theorem map_characteristic_eq {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) {K : NNReal}
    (hLip : ∀ t, LipschitzWith K (selfField ω f t)) {φ : ℝ → ℝ → Phase → Phase}
    (h : IsVlasovCharacteristic ω f φ) (s t : ℝ) :
    (volume.withDensity fun z => ENNReal.ofReal (f t z)).map (φ s t) =
      volume.withDensity fun z => ENNReal.ofReal (f s z) := by
  sorry

end CoulombCutoff
