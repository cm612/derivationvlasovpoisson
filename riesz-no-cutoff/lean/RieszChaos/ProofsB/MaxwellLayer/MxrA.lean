module

public import RieszChaos.ProofsB.MaxwellLayer.MxtC
public import RieszChaos.ProofsB.MaxwellLayer.MxfB3

/-! # Functions of time and phase with polynomial jets

`MxrJet T j G`: every phase derivative of `G s` is jointly continuous in `(s,z)` and bounded by
`s^j` times a polynomial. The statements below are the rules of calculus for such functions, and
their application to the solution of the Vlasov equation. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw

/-- Smooth functions of the phase whose derivatives of all orders are jointly continuous in time
and phase, and bounded by `s^j` times a polynomial weight. -/
structure MxrJet {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (T : ℝ) (j : ℕ)
    (G : ℝ → Phase → F) : Prop where
  smooth : ∀ s ∈ profileTimeInterval T, ContDiff ℝ (⊤ : ℕ∞) (G s)
  cont : ∀ n : ℕ, ContinuousOn (fun p : ℝ × Phase => iteratedFDeriv ℝ n (G p.1) p.2)
    (profileTimeInterval T ×ˢ (univ : Set Phase))
  bound : ∀ n : ℕ, ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T, ∀ z : Phase,
    ‖iteratedFDeriv ℝ n (G s) z‖ ≤ C * s ^ j * japaneseBracket z ^ k

/-- The same with rapid decay. -/
structure MxrDecay {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (T : ℝ) (j : ℕ)
    (G : ℝ → Phase → F) : Prop where
  smooth : ∀ s ∈ profileTimeInterval T, ContDiff ℝ (⊤ : ℕ∞) (G s)
  cont : ∀ n : ℕ, ContinuousOn (fun p : ℝ × Phase => iteratedFDeriv ℝ n (G p.1) p.2)
    (profileTimeInterval T ×ˢ (univ : Set Phase))
  bound : ∀ n k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T, ∀ z : Phase,
    japaneseBracket z ^ k * ‖iteratedFDeriv ℝ n (G s) z‖ ≤ C * s ^ j

/-- Rule 1: sums. -/
def MxrAdd : Prop := ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} {j : ℕ}
  {G H : ℝ → Phase → F}, 0 < T → MxrJet T j G → MxrJet T j H →
    MxrJet T j (fun s z => G s z + H s z)

/-- Rule 2: continuous bilinear maps. -/
def MxrBilin : Prop := ∀ {E F K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup K] [NormedSpace ℝ K] {T : ℝ}
  {i j : ℕ} {G : ℝ → Phase → E} {H : ℝ → Phase → F} (b : E →L[ℝ] F →L[ℝ] K), 0 < T →
    MxrJet T i G → MxrJet T j H → MxrJet T (i + j) (fun s z => b (G s z) (H s z))

/-- Rule 3: the phase derivative. -/
def MxrDeriv : Prop := ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} {j : ℕ}
  {G : ℝ → Phase → F}, MxrJet T j G → MxrJet T j (fun s z => fderiv ℝ (G s) z)

/-- Rule 4: the time integral gains one power of time. -/
def MxrInt : Prop := ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {T : ℝ} {j : ℕ} {G : ℝ → Phase → F}, 0 < T → MxrJet T j G →
    MxrJet T (j + 1) (fun s z => ∫ r in (0 : ℝ)..s, G r z)

/-- Rule 4 with decay. -/
def MxrIntDecay : Prop := ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {T : ℝ} {j : ℕ} {G : ℝ → Phase → F}, 0 < T → MxrDecay T j G →
    MxrDecay T (j + 1) (fun s z => ∫ r in (0 : ℝ)..s, G r z)

/-- The logarithm of the density. -/
def MxrLog : Prop := ∀ {β T : ℝ} {ρ₀ : Pos → ℝ} {f : ℝ → Phase → ℝ}, MaxwellProfile β ρ₀ T f →
  MxrJet T 0 (fun s z => Real.log (f s z))

/-- The density. -/
def MxrDensity : Prop := ∀ {β T : ℝ} {ρ₀ : Pos → ℝ} {f : ℝ → Phase → ℝ},
  MaxwellProfile β ρ₀ T f → MxrDecay T 0 f

/-- The density moves by the first power of time. -/
def MxrDensityDiff : Prop := ∀ {β T : ℝ} {ρ₀ : Pos → ℝ} {f : ℝ → Phase → ℝ},
  MaxwellProfile β ρ₀ T f → MxrDecay T 1 (fun s z => f s z - f 0 z)

/-- The Coulomb field of a density with rapid decay. -/
def MxrField : Prop := ∀ {T : ℝ} {j : ℕ} {g : ℝ → Phase → ℝ}, 0 < T → MxrDecay T j g →
  MxrJet T j (fun s z => rieszField 2 g s (position z))

/-- The Vlasov equation for the logarithm, integrated in time. -/
def MxrTime : Prop := ∀ {β T : ℝ} {ρ₀ : Pos → ℝ} {f : ℝ → Phase → ℝ}, MaxwellProfile β ρ₀ T f →
  ∀ s ∈ profileTimeInterval T, ∀ z : Phase, Real.log (f s z) - Real.log (f 0 z) =
    ∫ r in (0 : ℝ)..s, mxtGen f r (fun w => Real.log (f r w)) z

/-- The remainder of the Taylor formula. -/
def MxrRem : Prop := ∀ {β T : ℝ} {ρ₀ : Pos → ℝ} {f : ℝ → Phase → ℝ}, MaxwellProfile β ρ₀ T f →
  MxrJet T 2 (mxtRem f)

end RieszChaos.ProofsB.Mxw
