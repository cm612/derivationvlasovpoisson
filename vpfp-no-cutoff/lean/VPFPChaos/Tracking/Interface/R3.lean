module

public import VPFPChaos.Tracking.Interface.R1
public import VPFPChaos.Tracking.Interface.R2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Interface R3: division by time on the good event

This file states the target of block R3 of `VPFP-tracking.tex` (L712-728): for
`e_i(h) = sup_{s ≤ h} d_i(s)` one has first
`‖e(h)‖_{ℓ_N^p} ≲_p ∫_0^h ℬ_p(t) dt`, and, dividing by `h` on the good event
`𝒢 = {τ > T}`, the bound
`‖1_𝒢 sup_{0 < h ≤ T} ‖e(h)‖_{ℓ_N^p}/h‖_{L^p(ℙ)} ≲_p ℓ`.
The objects `ℬ_p`, `𝒢` and `dev` are those of `R1`, `R2` and the frozen
`Statements.lean`; there are no proofs in this file.

Main declarations: `trkR3E`, `trkR3ENorm`, `trkR3SupFn`, `trkR3IndSup`,
`trkR3Epath`, `trkR3Main`, `trkR3All`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Interface

open CoulombCutoff MeasureTheory Set Classical
open scoped NNReal ENNReal

/-- `e_i(h) = sup_{0 ≤ s ≤ h} d_i(s)`, in `[0,∞]`. -/
noncomputable def trkR3E (N : ℕ) (Z : Config N × Noise N → ℝ → Config N)
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase) (ω : Config N × Noise N)
    (i : Fin N) (h : ℝ) : ℝ≥0∞ :=
  ⨆ s ∈ Icc (0 : ℝ) h, dev Z γ ω i s

/-- `‖e(h)‖_{ℓ_N^p}`. -/
noncomputable def trkR3ENorm (N : ℕ) (p : ℝ)
    (Z : Config N × Noise N → ℝ → Config N)
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase) (ω : Config N × Noise N)
    (h : ℝ) : ℝ≥0∞ :=
  avgNorm p (fun i : Fin N => trkR3E N Z γ ω i h)

/-- `sup_{0 < h ≤ T} ‖e(h)‖_{ℓ_N^p}/h`. -/
noncomputable def trkR3SupFn (N : ℕ) (p T : ℝ)
    (Z : Config N × Noise N → ℝ → Config N)
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase) (ω : Config N × Noise N) : ℝ≥0∞ :=
  ⨆ h ∈ Ioc (0 : ℝ) T, trkR3ENorm N p Z γ ω h / ENNReal.ofReal h

/-- The integrand of the final R3 bound: `1_𝒢 sup_{0<h≤T} ‖e(h)‖_{ℓ_N^p}/h`. -/
noncomputable def trkR3IndSup (N : ℕ) (φ : Pos → ℝ) (m b _M M0 : ℝ) (p T : ℝ)
    (E : ℝ → Pos → Pos) (Z : Config N × Noise N → ℝ → Config N)
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase)
    (ω : Config N × Noise N) : ℝ≥0∞ := by
  classical
  exact if trkR2Good φ m N b M0 T E Z ω then trkR3SupFn N p T Z γ ω else 0

/-- **R3 first estimate (`L715`).** Almost surely, for every `0 < h ≤ T`,
`‖e(h)‖_{ℓ_N^p} ≤ C ∫_0^h ℬ_p(t) dt`, with the time integral understood as a
Lebesgue integral in `[0,∞]`. -/
def trkR3Epath : Prop :=
  ∀ (T C0 m κ : ℝ), 0 < T → 3 < m → 0 < κ →
    ∀ (φ : Pos → ℝ), trkR1IsMollifier φ →
      ∀ (M M0 : ℝ), 0 < M → 0 < M0 →
        ∀ (b : ℝ), 0 < b →
          ∃ L0 : ℝ, 0 < L0 ∧ 2 * b + 1 < L0 ∧
            ∀ (p : ℝ), 1 < p → p < 3 / 2 →
              ∃ C : ℝ, 0 < C ∧
                ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
                  ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
                    (E : ℝ → Pos → Pos)
                    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
                    IsData T C0 m κ ν fIn W E γ →
                    ∀ Z : Config N × Noise N → ℝ → Config N,
                      Solves T ν fIn W Z →
                        ∀ᵐ ω ∂(sampleLaw N fIn W),
                          ∀ h ∈ Ioc (0 : ℝ) T,
                            trkR3ENorm N p Z γ ω h
                              ≤ ENNReal.ofReal C *
                                  ∫⁻ t, trkR2Bp φ M p fIn W γ Z t ω
                                    ∂(volume.restrict (Ioc (0 : ℝ) h))

/-- **R3 target (`L726-728`).** On the good event,
`‖1_𝒢 sup_{0 < h ≤ T} ‖e(h)‖_{ℓ_N^p}/h‖_{L^p(ℙ)} ≲_p ℓ`. -/
def trkR3Main : Prop :=
  ∀ (T C0 m κ : ℝ), 0 < T → 3 < m → 0 < κ →
    ∀ (φ : Pos → ℝ), trkR1IsMollifier φ →
      ∀ (M M0 : ℝ), 0 < M → 0 < M0 →
        ∀ (b : ℝ), 0 < b →
          ∃ L0 : ℝ, 0 < L0 ∧ 2 * b + 1 < L0 ∧
            ∀ (p : ℝ), 1 < p → p < 3 / 2 →
              ∃ C : ℝ, 0 < C ∧
                ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
                  ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
                    (E : ℝ → Pos → Pos)
                    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
                    IsData T C0 m κ ν fIn W E γ →
                    ∀ Z : Config N × Noise N → ℝ → Config N,
                      Solves T ν fIn W Z →
                        lpNorm (sampleLaw N fIn W) p
                            (trkR3IndSup N φ m b M M0 p T E Z γ)
                          ≤ ENNReal.ofReal (C * trkR1Ell N)

/-- The exported bundle of block R3: the `e(h)` estimate and the division by time. -/
def trkR3All : Prop := trkR3Epath ∧ trkR3Main

end VPFPChaos.Tracking.Interface
