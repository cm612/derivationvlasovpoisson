module

public import VPFPChaos.Hierarchy.Energy

/-!
# Interface H1: the energy inequality for a general exponent with a source

Target of `harness/tracking/PLAN.md`, block H1 (frozen `VPFP-tracking.tex`, L297-345):
for a natural exponent `q ≥ 3`, a nonnegative measure-valued weak subsolution of the
transport--diffusion equation with drift `b`, killing rate `W`, flux `J` and an additive
nonnegative source density `S` satisfies the weighted `L^q` energy inequality. The
constant of the quadratic flux term is the explicit `q(q-1)/(2σ) + q/2`; the source
contributes the extra term `q ∫ g^{q-1} S w`.

The statement is the exact general-`q` and source-bearing analogue of
`VPFPChaos.Hierarchy.energy_inequality` (`Hierarchy/Energy.lean`, specialized there to
`p = 256` and `S = 0`).

Main declarations: `trkH1Weak`, `trkH1All`.
-/

@[expose] public section

open CoulombCutoff MeasureTheory Set Function
open scoped NNReal ENNReal

namespace VPFPChaos.Tracking.Interface

open VPFPChaos.Dynkin

/-- The weak formulation of the transport--diffusion equation with drift `b`, killing
rate `W`, additive source density `S` and flux `J`, tested against nonnegative smooth
compactly supported functions, with `g t` the density at time `t`. -/
def trkH1Weak (k : ℕ) (σ : ℝ) (T : ℝ) (b : (Fin k → Phase) → Fin k → Pos)
    (Wf S : ℝ → (Fin k → Phase) → ℝ) (J : ℝ → Fin k → (Fin k → Phase) → Pos)
    (g : ℝ → (Fin k → Phase) → ℝ) : Prop :=
  ∀ ψ : (Fin k → Phase) → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → (∀ z, 0 ≤ ψ z) →
    ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      ∫ z, ψ z * g t z ≤ (∫ z, ψ z * g s z)
        + ∫ u in s..t, ((∫ z, (genK σ ψ z (b z) - Wf u z * ψ z) * g u z)
          + (∫ z, S u z * ψ z)
          + ∑ i : Fin k, ∫ z, inner ℝ (J u i z)
              (gradient (fun v => ψ (Function.update z i ((z i).1, v))) (z i).2))

/-- **H1**: the natural-`q` (`q ≥ 3`) weighted energy inequality with source density
`S ≥ 0`, explicit in `q` and `σ = ν`. -/
def trkH1All : Prop :=
  ∀ (k : ℕ) (σ : ℝ), 0 < σ → ∀ (q : ℕ), 3 ≤ q →
  ∀ (T : ℝ), 0 ≤ T →
  ∀ (b : (Fin k → Phase) → Fin k → Pos) (Lb : ℝ≥0),
    LipschitzWith Lb b →
    (∀ z z' : Fin k → Phase, (∀ i, (z i).1 = (z' i).1) → b z = b z') →
  ∀ (Wf S : ℝ → (Fin k → Phase) → ℝ),
    Measurable (fun p : ℝ × (Fin k → Phase) => Wf p.1 p.2) →
    (∀ u z, 0 ≤ Wf u z) →
    (∃ CW : ℝ, ∀ u ∈ Icc (0 : ℝ) T, ∀ z, Wf u z ≤ CW) →
    Measurable (fun p : ℝ × (Fin k → Phase) => S p.1 p.2) →
    (∀ u z, 0 ≤ S u z) →
    (∃ CS : ℝ, ∀ u ∈ Icc (0 : ℝ) T, ∀ z, S u z ≤ CS) →
  ∀ (J : ℝ → Fin k → (Fin k → Phase) → Pos),
    (∀ i, Measurable fun p : ℝ × (Fin k → Phase) => J p.1 i p.2) →
    (∀ i, ∃ CJ : ℝ, ∀ u ∈ Icc (0 : ℝ) T,
      ∫⁻ z, (‖J u i z‖₊ : ℝ≥0∞) ^ (q : ℝ) ≤ ENNReal.ofReal CJ) →
  ∀ (g : ℝ → (Fin k → Phase) → ℝ),
    Measurable (fun p : ℝ × (Fin k → Phase) => g p.1 p.2) →
    (∀ u z, 0 ≤ g u z) →
    (∃ Cg : ℝ, ∀ u ∈ Icc (0 : ℝ) T, ∀ z, g u z ≤ Cg) →
    (∃ 𝒦 : Set (Fin k → Phase), IsCompact 𝒦 ∧
      ∀ u ∈ Icc (0 : ℝ) T, ∀ z, z ∉ 𝒦 → g u z = 0) →
  ∀ (w : ℝ → (Fin k → Phase) → ℝ),
    ContDiff ℝ 2 (fun p : ℝ × (Fin k → Phase) => w p.1 p.2) →
    (∀ u z, 0 < w u z) →
    trkH1Weak k σ T b Wf S J g →
  ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
    ∫ z, g t z ^ q * w t z ≤ (∫ z, g s z ^ q * w s z)
      + ∫ u in s..t, ((∫ z, g u z ^ q * w u z *
          ((fderiv ℝ (fun r : ℝ => w r z) u 1 + (∑ i : Fin k,
              (inner ℝ (z i).2 (gradient (fun x => w u (Function.update z i (x, (z i).2))) (z i).1)
              + inner ℝ (b z i) (gradient (fun v => w u (Function.update z i ((z i).1, v))) (z i).2)
              + σ * Laplacian.laplacian (fun v => w u (Function.update z i ((z i).1, v))) (z i).2))) / w u z
            + ((q : ℝ) / 2) * ∑ i : Fin k,
                ‖gradient (fun v => Real.log (w u (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2
            - (q : ℝ) * Wf u z))
        + (∫ z, (q : ℝ) * g u z ^ (q - 1) * S u z * w u z)
        + ((q : ℝ) * ((q : ℝ) - 1) / (2 * σ) + (q : ℝ) / 2) * ∑ i : Fin k,
            ∫ z, g u z ^ (q - 2) * ‖J u i z‖ ^ 2 * w u z)

end VPFPChaos.Tracking.Interface
