module

public import CoulombCutoff.Setting.VlasovPoisson

/-!
# Characteristics of a classical solution

Realises "classical Vlasov--Poisson theory: characteristics `φ_{t,s}`" (infrastructure I4; node
A.I4.1; rev4 `eq:bounds` discussion, R4.2.1 and R4.4.1). `φ s t z` is the position at time `s` of the
characteristic through `z` at time `t` (`IsVlasovCharacteristic`). Since a classical solution only
has bounded density, its field `E` is a priori log-Lipschitz; existence and uniqueness need the
Osgood argument (infrastructure A.I1.6, A.I1.3) and the log-Lipschitz estimate (A.I3.3), to be
imported when those directories exist.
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

/-- Uniqueness of the characteristic flow (A.I4.1; Osgood, A.I1.6). -/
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
