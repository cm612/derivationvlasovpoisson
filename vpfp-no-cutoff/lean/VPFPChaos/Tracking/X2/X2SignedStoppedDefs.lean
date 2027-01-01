module

public import VPFPChaos.Tracking.X2.X2SignedStoppedBase

/-!
# X2: named objects for the stopped signed Dynkin identity

These definitions extract the local functions used in
`trkX2_dynkin_killed_signed_stopped` so that the long proof can be split
across modules at declaration boundaries.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos.Dynkin CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set Classical
open scoped NNReal ENNReal

/-- The stopped clock process of a stopped system. -/
noncomputable def trkX2_signedS {U : Type*} [MeasurableSpace U] {k N : ℕ} {hk : k ≤ N}
    {σ : ℝ} {ν : Measure U} {W : Measure C(ℝ≥0, Pos)} {ζ : Samp U N → ℝ≥0∞}
    {Z : ℝ≥0 → Samp U N → Fin k → Phase} {b : ℝ≥0 → Samp U N → Fin k → Pos}
    {C M : ℝ} (hS : StoppedSys hk σ ν W ζ Z b C M) :
    ℝ≥0 → Samp U N → ℝ :=
  trkX2_stopClock hk hS

/-- `Lfun r p = G p * exp(-A r p) * ψ(Z r p)`, the time-slice weight. -/
noncomputable def trkX2_signedLfun {U : Type*} [MeasurableSpace U] {k N : ℕ}
    (G : Samp U N → ℝ) (A : ℝ≥0 → Samp U N → ℝ)
    (Z : ℝ≥0 → Samp U N → Fin k → Phase) (ψ : (Fin k → Phase) → ℝ)
    (r : ℝ≥0) (p : Samp U N) : ℝ :=
  G p * (Real.exp (-A r p) * ψ (Z r p))

/-- `Sprod q = S q.1⁺ q.2` on the interval `(s,t]`, else zero. -/
noncomputable def trkX2_signedSprod {U : Type*} [MeasurableSpace U] {N : ℕ}
    (s t : ℝ≥0) (S : ℝ≥0 → Samp U N → ℝ) (q : ℝ × Samp U N) : ℝ :=
  if q.1 ∈ Set.Ioc (s : ℝ) (t : ℝ) then S q.1.toNNReal q.2 else 0

/-- The time measure restricted to `(s,t]`. -/
noncomputable def trkX2_signedMuT (s t : ℝ≥0) : Measure ℝ :=
  volume.restrict (Set.Ioc (s : ℝ) (t : ℝ))

/-- The product measure on time `(s,t]` and the sample space. -/
noncomputable def trkX2_signedMu {U : Type*} [MeasurableSpace U] {N : ℕ}
    (s t : ℝ≥0) (P : Measure (Samp U N)) : Measure (ℝ × Samp U N) :=
  (trkX2_signedMuT s t).prod P

/-- Real part of the main time-space integrand. -/
noncomputable def trkX2_signedRealUmain {U : Type*} [MeasurableSpace U] {k N : ℕ}
    (σ : ℝ) (G : Samp U N → ℝ) (A : ℝ≥0 → Samp U N → ℝ) (ζ : Samp U N → ℝ≥0∞)
    (Z : ℝ≥0 → Samp U N → Fin k → Phase) (b : ℝ≥0 → Samp U N → Fin k → Pos)
    (c : ℝ≥0 → Samp U N → ℝ) (ψ : (Fin k → Phase) → ℝ) (s t : ℝ≥0)
    (q : ℝ × Samp U N) : ℝ :=
  if q.1 ∈ Set.Ioc (s : ℝ) (t : ℝ) then
    if live (ζ q.2) q.1 then
      G q.2 * Real.exp (-A q.1.toNNReal q.2) *
        (genK σ ψ (Z q.1.toNNReal q.2) (b q.1.toNNReal q.2)
          - c q.1.toNNReal q.2 * ψ (Z q.1.toNNReal q.2))
    else 0
  else 0

/-- Complexification of `trkX2_signedRealUmain`. -/
noncomputable def trkX2_signedUmain {U : Type*} [MeasurableSpace U] {k N : ℕ}
    (σ : ℝ) (G : Samp U N → ℝ) (A : ℝ≥0 → Samp U N → ℝ) (ζ : Samp U N → ℝ≥0∞)
    (Z : ℝ≥0 → Samp U N → Fin k → Phase) (b : ℝ≥0 → Samp U N → Fin k → Pos)
    (c : ℝ≥0 → Samp U N → ℝ) (ψ : (Fin k → Phase) → ℝ) (s t : ℝ≥0)
    (q : ℝ × Samp U N) : ℂ :=
  ((trkX2_signedRealUmain σ G A ζ Z b c ψ s t q : ℝ) : ℂ)

/-- Real part of the shift integrand. -/
noncomputable def trkX2_signedRealUshift {U : Type*} [MeasurableSpace U] {k N : ℕ}
    (G : Samp U N → ℝ) (A : ℝ≥0 → Samp U N → ℝ) (ζ : Samp U N → ℝ≥0∞)
    (Z : ℝ≥0 → Samp U N → Fin k → Phase) (ψ : (Fin k → Phase) → ℝ)
    (s t : ℝ≥0) (q : ℝ × Samp U N) : ℝ :=
  if q.1 ∈ Set.Ioc (s : ℝ) (t : ℝ) then
    if live (ζ q.2) q.1 then
      G q.2 * Real.exp (-A q.1.toNNReal q.2) * ψ (Z q.1.toNNReal q.2)
    else 0
  else 0

/-- Complexification of `trkX2_signedRealUshift`. -/
noncomputable def trkX2_signedUshift {U : Type*} [MeasurableSpace U] {k N : ℕ}
    (G : Samp U N → ℝ) (A : ℝ≥0 → Samp U N → ℝ) (ζ : Samp U N → ℝ≥0∞)
    (Z : ℝ≥0 → Samp U N → Fin k → Phase) (ψ : (Fin k → Phase) → ℝ)
    (s t : ℝ≥0) (q : ℝ × Samp U N) : ℂ :=
  ((trkX2_signedRealUshift G A ζ Z ψ s t q : ℝ) : ℂ)

/-- Parameter integral for a fixed time slice. -/
noncomputable def trkX2_signedIL {U : Type*} [MeasurableSpace U] {N : ℕ}
    (P : Measure (Samp U N)) (L : ℝ≥0 → Samp U N → ℝ)
    (S : ℝ≥0 → Samp U N → ℝ) (r : ℝ≥0) (C : ℂ) : ℂ :=
  ∫ p, ((L r p : ℝ) : ℂ) * Complex.exp (-C * (S r p : ℂ)) ∂P

/-- Parameter integral of the main time-space integrand. -/
noncomputable def trkX2_signedRmain {U : Type*} [MeasurableSpace U] {N : ℕ}
    (mu : Measure (ℝ × Samp U N)) (Umain : ℝ × Samp U N → ℂ)
    (Sprod : ℝ × Samp U N → ℝ) (C : ℂ) : ℂ :=
  ∫ q, Umain q * Complex.exp (-C * (Sprod q : ℂ)) ∂mu

/-- Parameter integral of the shift time-space integrand. -/
noncomputable def trkX2_signedRshift {U : Type*} [MeasurableSpace U] {N : ℕ}
    (mu : Measure (ℝ × Samp U N)) (Ushift : ℝ × Samp U N → ℂ)
    (Sprod : ℝ × Samp U N → ℝ) (C : ℂ) : ℂ :=
  ∫ q, Ushift q * Complex.exp (-C * (Sprod q : ℂ)) ∂mu

/-- Entire parameter function whose zeros are the desired identity. -/
noncomputable def trkX2_signedRfun {U : Type*} [MeasurableSpace U] {N : ℕ}
    (IL : ℝ≥0 → ℂ → ℂ) (Rmain Rshift : ℂ → ℂ) (t s : ℝ≥0) (C : ℂ) : ℂ :=
  IL t C - IL s C - Rmain C + C * Rshift C

/-- Main shifted time integrand `F1j`. -/
noncomputable def trkX2_signedF1j {U : Type*} [MeasurableSpace U] {k N : ℕ}
    (σ : ℝ) (A : ℝ≥0 → Samp U N → ℝ) (S : ℝ≥0 → Samp U N → ℝ) (ζ : Samp U N → ℝ≥0∞)
    (Z : ℝ≥0 → Samp U N → Fin k → Phase) (b : ℝ≥0 → Samp U N → Fin k → Pos)
    (c : ℝ≥0 → Samp U N → ℝ) (ψ : (Fin k → Phase) → ℝ)
    (x : ℝ) (q : ℝ × Samp U N) : ℝ :=
  if live (ζ q.2) q.1 then
    Real.exp (-(A q.1.toNNReal q.2 + x * S q.1.toNNReal q.2)) *
      (genK σ ψ (Z q.1.toNNReal q.2) (b q.1.toNNReal q.2)
        - c q.1.toNNReal q.2 * ψ (Z q.1.toNNReal q.2))
  else 0

/-- Shift time integrand `F2j`. -/
noncomputable def trkX2_signedF2j {U : Type*} [MeasurableSpace U] {k N : ℕ}
    (A : ℝ≥0 → Samp U N → ℝ) (S : ℝ≥0 → Samp U N → ℝ) (ζ : Samp U N → ℝ≥0∞)
    (Z : ℝ≥0 → Samp U N → Fin k → Phase) (ψ : (Fin k → Phase) → ℝ)
    (x : ℝ) (q : ℝ × Samp U N) : ℝ :=
  if live (ζ q.2) q.1 then
    Real.exp (-(A q.1.toNNReal q.2 + x * S q.1.toNNReal q.2)) * ψ (Z q.1.toNNReal q.2)
  else 0

/-- Uniform bound for `trkX2_signedUmain`. -/
noncomputable def trkX2_signedBoundMain (B Cc t : ℝ) (k : ℕ) (K M C σ : ℝ) : ℝ :=
  |B| * Real.exp (Cc * t) * ((k : ℝ) * K * (M + C + 3 * |σ|) + Cc * K)

/-- Uniform bound for `trkX2_signedUshift`. -/
noncomputable def trkX2_signedBoundShift (B Cc t K : ℝ) : ℝ :=
  |B| * (Real.exp (Cc * t) * K)

end VPFPChaos.Tracking.X2
