module

public import RieszChaos.ProofsB.MaxwellLayer.MxeA

/-! # The initial layer: the statements of the assembly -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw

/-- The linearised interaction is the centred kernel of the score. -/
def MxzKernel : Prop := ∀ {T : ℝ} {f : ℝ → Phase → ℝ}, PolyProfile T f →
  ∀ s ∈ profileTimeInterval T, bKernel (linearisedKernel 2 f) s =
    separatelyCentredKernel (vlasovMeasure f s) (ker (velocityScore f s) (rieszKernel 2))

/-- Decomposition of the linearised interaction with a Taylor formula for the score. -/
def MxzSplit : Prop := ∀ {T : ℝ} {f : ℝ → Phase → ℝ}, PolyProfile T f → ∀ {β u : ℝ}
  {c : Pos → Pos} {a : Phase → Pos} {k : ℕ} {M : ℝ}, Continuous c → Continuous a →
    (∀ x, ‖c x‖ ≤ M * (1 + ‖x‖) ^ k) → (∀ z, ‖a z‖ ≤ M * japaneseBracket z ^ k) →
    ∀ s ∈ profileTimeInterval T,
      (∀ z, velocityScore f s z = -β • velocity z + s • c (position z) + u • a z) →
      ∀ {N : ℕ} (Z : Config N), pairKernelAverage (bKernel (linearisedKernel 2 f) s) Z =
        -β * B f s velocity (rieszKernel 2) Z +
          s * B f s (fun z => c (position z)) (rieszKernel 2) Z + u * B f s a (rieszKernel 2) Z

/-- Additivity in the vector field for the velocity part. -/
def MxzSplitField : Prop := ∀ {T : ℝ} {f : ℝ → Phase → ℝ}, PolyProfile T f →
  ∀ χ : ℝ → ℝ, SmoothCutoff χ → ∀ τ r : ℝ, 0 < r → r ≤ τ → ∀ s ∈ profileTimeInterval T,
    ∀ {N : ℕ} (Z : Config N),
      B f s velocity (fun y => rieszKernel 2 y + gradient (Y χ τ r) y) Z =
        B f s velocity (rieszKernel 2) Z + B f s velocity (gradient (Y χ τ r)) Z

/-- A smooth truncation of the identity. -/
def MxzTrunc : Prop := ∃ Λ : ℝ → ℝ, ContDiff ℝ 1 Λ ∧ (∀ x, |x| ≤ 1 → deriv Λ x = 1) ∧
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |Λ x| ≤ C ∧ |Λ x| ≤ C * |x| ∧ |deriv Λ x| ≤ C

/-- The estimate for one particle number and one time scale. The constants do not depend on them. -/
def MxzOne : Prop := ∀ {β T : ℝ} {ρ₀ : Pos → ℝ} {f : ℝ → Phase → ℝ}, MaxwellProfile β ρ₀ T f →
  ∀ (c : Pos → Pos) (a : {τ : ℝ // 0 < τ ∧ 2 * τ ≤ T + 1} → ℝ → Phase → Pos),
    ContDiff ℝ (⊤ : ℕ∞) c →
    (∀ n : ℕ, ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x, ‖iteratedFDeriv ℝ n c x‖ ≤ C * (1 + ‖x‖) ^ k) →
    SymbolFamily T a →
    (∀ τ, ∀ s ∈ Icc (0 : ℝ) (2 * τ.1), ∀ z : Phase,
      velocityScore f s z = -β • velocity z + s • c (position z) + τ.1 ^ 2 • a τ s z) →
    ∀ G : ℝ, 0 ≤ G → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N : ℕ) (S : ℝ → Config N → Config N), IsRieszParticleFlow 2 S →
        ∀ τ : {τ : ℝ // 0 < τ ∧ 2 * τ ≤ T + 1}, 1 ≤ N → τ.1 ≤ 1 →
          τ.1 ≤ (N : ℝ) ^ (-coulombOmega / 3) → 2 * rad N τ.1 ≤ τ.1 → Good T f ε S (a τ) G →
          ∀ t : ℝ, 0 ≤ t → t ≤ T → t ≤ τ.1 →
            tvDistPaper (particleLaw S (f 0) t) (productLaw f t N) ≤
              C * (Real.sqrt τ.1 + τ.1 ^ 3 * (N : ℝ) ^ (coulombOmega + ε))

/-- The conclusion for sequences of flows and times. -/
def MxzSeq : Prop := ∀ {β T : ℝ} {ρ₀ : Pos → ℝ} {f : ℝ → Phase → ℝ},
  MaxwellProfile β ρ₀ T f → SymbolInput T f → ∀ ε : ℝ, 0 < ε →
    ∀ S : (N : ℕ) → ℝ → Config N → Config N, (∀ N, IsRieszParticleFlow 2 (S N)) →
    ∀ t : ℕ → ℝ, (∀ N, t N ∈ Icc (0 : ℝ) T) → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      tvDistPaper (particleLaw (S N) (f 0) (t N)) (productLaw f (t N) N) ≤
        C * (N : ℝ) ^ ε * ((N : ℝ) ^ (-coulombOmega) + Real.sqrt (t N) +
          t N ^ 3 * (N : ℝ) ^ coulombOmega)

end RieszChaos.ProofsB.Mxw
