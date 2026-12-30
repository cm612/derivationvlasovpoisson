module

public import ChaosF.Section4.FrameDefs
public import ChaosF.Gen.Defs

/-! # Work bounds for a general velocity field (prefix `gwk_`): the interfaces.

`P f s` relates a density `f` and a velocity field `s`; the near and outer work statements of the frame, with the
score replaced by `s`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set RepulsiveChaos

/-- The near work bound at the mesh times, for every relation `P` between density and velocity field. -/
def gwk_Near (ζ χ : ℝ → ℝ) (T pad : ℝ) (P : (ℝ → Phase → ℝ) → (ℝ → Phase → Pos) → Prop) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ c : ℝ, 0 < c ∧ ∃ mt N₀ : ℕ, ∀ E : Env, ∀ s : ℝ → Phase → Pos, P E.f s →
    ReferenceFlow T pad E.f E.φ → BetaRange E.β → E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt (fun Z te =>
        |∫ u in (0 : ℝ)..te, scoreSumS s E.f (nearK E χ N) u (Z u)| ≤ (N : ℝ) ^ (-c) * likelihoodScale N)

/-- The outer work bound with the stop, for every relation `P` between density and velocity field. -/
def gwk_Outer (ζ χ : ℝ → ℝ) (T pad : ℝ) (P : (ℝ → Phase → ℝ) → (ℝ → Phase → Pos) → Prop) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 0 < B → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, ∀ s : ℝ → Phase → Pos, P E.f s →
    ReferenceFlow T pad E.f E.φ → BetaRange E.β → E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      productLaw E.f 0 N {Z₀ | ∃ t ∈ Icc 0 (General.stopTime (E.K N) E.f T (B * likelihoodScale N) Z₀),
        (N : ℝ) ^ (-c) * likelihoodScale N + C * (∫ u in (0 : ℝ)..t, (likelihoodScale N + max 0 (likelihood E.ζ E.β E.f u Z₀))) <
          |∫ u in (0 : ℝ)..t, scoreSumS s E.f (fun x => E.K N x - nearK E χ N x) u (particleFlow E.ζ E.β u Z₀)|} ≤
      ENNReal.ofReal (Real.exp (-c * likelihoodScale N))

end ChaosF
