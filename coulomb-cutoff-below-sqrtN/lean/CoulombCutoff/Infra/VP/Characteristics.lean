module

public import CoulombCutoff.Setting.VlasovPoisson

/-!
# Characteristics of a classical solution

Realises "classical Vlasov--Poisson theory: characteristics `φ_{t,s}`" (infrastructure I4; node
A.I4.1; rev4 `eq:bounds` discussion, R4.2.1 and R4.4.1). `φ s t z` is the position at time `s` of the
characteristic through `z` at time `t` (`IsVlasovCharacteristic`). A classical solution has a jointly
continuous bounded field `E`, `C¹` in `x` with `∇ₓE` jointly continuous (REVIEW_FINDINGS F7), so
the characteristic field `(v, E(t, x))` is `C¹` in `(x, v)` with locally bounded derivative and
sublinear growth: existence, uniqueness and the group law follow from the classical Picard--Lindelöf
theory (Mathlib; infrastructure A.I1.3), without the Osgood argument.
Differs from the paper: the paper takes the flow for granted; here existence, uniqueness and the
group law are separate statements.

Main declarations: `exists_vlasovCharacteristic`, `IsVlasovCharacteristic.unique`,
`IsVlasovCharacteristic.comp`.
-/

@[expose] public section

namespace CoulombCutoff

/-- Existence of the characteristic flow of a classical solution (A.I4.1). -/
theorem exists_vlasovCharacteristic {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) : ∃ φ, IsVlasovCharacteristic ω f φ := by
  sorry

/-- Uniqueness of the characteristic flow (A.I4.1; classical Picard--Lindelöf, the field being locally Lipschitz in `z`). -/
theorem IsVlasovCharacteristic.unique {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) {φ φ' : ℝ → ℝ → Phase → Phase}
    (h : IsVlasovCharacteristic ω f φ) (h' : IsVlasovCharacteristic ω f φ') : φ = φ' := by
  sorry

/-- Group law `φ_{s,t} ∘ φ_{t,r} = φ_{s,r}` (A.I4.1). -/
theorem IsVlasovCharacteristic.comp {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) {φ : ℝ → ℝ → Phase → Phase}
    (h : IsVlasovCharacteristic ω f φ) (s t r : ℝ) (z : Phase) :
    φ s t (φ t r z) = φ s r z := by
  sorry

/-- Joint continuity of the characteristic flow in `(s, t, z)` (A.I4.1). -/
theorem IsVlasovCharacteristic.continuous {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) {φ : ℝ → ℝ → Phase → Phase}
    (h : IsVlasovCharacteristic ω f φ) :
    Continuous (fun p : ℝ × ℝ × Phase => φ p.1 p.2.1 p.2.2) := by
  sorry

end CoulombCutoff
