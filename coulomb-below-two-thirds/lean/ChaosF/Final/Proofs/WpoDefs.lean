module

public import ChaosF.Final.Proofs.WeaDefs
public import ChaosF.Gen.Defs

/-! # Job WPO: the work bound for a smooth potential, as the input of `wpo_weak_of_pot`

`WorkPot ζ β T pad C₀ c₀ Cs`: the work bound `|∫_0^t S_s(Z_u) du| ≤ Cw p` (with the core kernel `coreForce`) holds with
probability `≥ 1 - C e^{-c p}` for every datum `f` of `ChaosData` and every potential `h` whose velocity `s = ∇_v h` is a
`PotData` field with bound `Cs`.  The potential keeps the padding `pad` of the datum: the mollification in `wpo_B` acts in
the phase variables only, so the time window is unchanged. -/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set intervalIntegral
open scoped ENNReal ContDiff

/-- The main work bound of a potential, for the data of a class `Cls` (the input of `wpo_weak_of_potG`). -/
def WorkPotG (ζ : ℝ → ℝ) (β T pad : ℝ) (Cls : (ℝ → Phase → ℝ) → Prop) (Cs : ℝ) : Prop :=
  ∃ Cw C c : ℝ, 0 < Cw ∧ 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, Cls f →
    ∀ (h : ℝ → Phase → ℝ) (s : ℝ → Phase → Pos), PotData T pad Cs h s → ∀ N : ℕ, 2 ≤ N →
      (productLaw f 0 N) {Z₀ : Config N | ¬ ∀ t ∈ Icc 0 T,
          |∫ u in (0 : ℝ)..t, scoreSumS s f (coreForce ζ (coreRadius β N)) u (particleFlow ζ β u Z₀)| ≤
            Cw * likelihoodScale N} ≤ ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N))

/-- The main work bound of a potential on the class `ChaosData` (`WorkPotG` with `Cls = ChaosData`). -/
def WorkPot (ζ : ℝ → ℝ) (β T pad C₀ c₀ Cs : ℝ) : Prop :=
  WorkPotG ζ β T pad (fun f => ChaosData T pad C₀ c₀ f) Cs

end ChaosF
