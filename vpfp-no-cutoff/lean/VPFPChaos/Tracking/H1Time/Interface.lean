module

public import VPFPChaos.Tracking.Interface.H1

/-!
# H1 with a time-dependent drift: proposed interface (P2)

Proposed replacement for `VPFPChaos.Tracking.Interface.H1` after repair P2 of
`harness/tracking/ORDERS.md`: the drift is a jointly measurable family
`b : ℝ → (Fin k → Phase) → Fin k → Pos`, spatially Lipschitz with one constant `Lb`
for every time `u`, velocity-independent at each `u`, and uniformly bounded on
compact phase sets for `u ∈ [0, T]`.

The definitions below are the exact statements to be proved; the old static
statements `trkH1Weak` and `trkH1All` are recovered as a corollary of
`trkH1AllTime` in `H1Time.LimitAll`.
-/

@[expose] public section

open CoulombCutoff MeasureTheory Set Function
open scoped NNReal ENNReal

namespace VPFPChaos.Tracking.H1Time

open VPFPChaos.Dynkin

/-- The weak formulation of the transport--diffusion equation with a time-dependent
drift `b`, killing rate `W`, additive source density `S` and flux `J`, tested against
nonnegative smooth compactly supported functions, with `g t` the density at time `t`. -/
def trkH1WeakTime (k : ℕ) (σ : ℝ) (T : ℝ) (b : ℝ → (Fin k → Phase) → Fin k → Pos)
    (Wf S : ℝ → (Fin k → Phase) → ℝ) (J : ℝ → Fin k → (Fin k → Phase) → Pos)
    (g : ℝ → (Fin k → Phase) → ℝ) : Prop :=
  ∀ ψ : (Fin k → Phase) → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → (∀ z, 0 ≤ ψ z) →
    ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      ∫ z, ψ z * g t z ≤ (∫ z, ψ z * g s z)
        + ∫ u in s..t, ((∫ z, (genK σ ψ z (b u z) - Wf u z * ψ z) * g u z)
          + (∫ z, S u z * ψ z)
          + ∑ i : Fin k, ∫ z, inner ℝ (J u i z)
              (gradient (fun v => ψ (Function.update z i ((z i).1, v))) (z i).2))

/-- **H1 (P2 repair)**: the natural-`q` (`q ≥ 3`) weighted energy inequality with a
time-dependent drift `b`, source density `S ≥ 0`, explicit in `q` and `σ = ν`. -/
def trkH1AllTime : Prop :=
  ∀ (k : ℕ) (σ : ℝ), 0 < σ → ∀ (q : ℕ), 3 ≤ q →
  ∀ (T : ℝ), 0 ≤ T →
  ∀ (b : ℝ → (Fin k → Phase) → Fin k → Pos) (Lb : ℝ≥0),
    (∀ u, LipschitzWith Lb (b u)) →
    (∀ u : ℝ, ∀ z z' : Fin k → Phase, (∀ i, (z i).1 = (z' i).1) → b u z = b u z') →
    Measurable (fun p : ℝ × (Fin k → Phase) => b p.1 p.2) →
    (∀ K : Set (Fin k → Phase), IsCompact K →
      ∃ Mb : ℝ, ∀ u ∈ Icc (0 : ℝ) T, ∀ z ∈ K, ‖b u z‖ ≤ Mb) →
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
    trkH1WeakTime k σ T b Wf S J g →
  ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
    ∫ z, g t z ^ q * w t z ≤ (∫ z, g s z ^ q * w s z)
      + ∫ u in s..t, ((∫ z, g u z ^ q * w u z *
          ((fderiv ℝ (fun r : ℝ => w r z) u 1 + (∑ i : Fin k,
              (inner ℝ (z i).2 (gradient (fun x => w u (Function.update z i (x, (z i).2))) (z i).1)
              + inner ℝ (b u z i) (gradient (fun v => w u (Function.update z i ((z i).1, v))) (z i).2)
              + σ * Laplacian.laplacian (fun v => w u (Function.update z i ((z i).1, v))) (z i).2))) / w u z
            + ((q : ℝ) / 2) * ∑ i : Fin k,
                ‖gradient (fun v => Real.log (w u (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2
            - (q : ℝ) * Wf u z))
        + (∫ z, (q : ℝ) * g u z ^ (q - 1) * S u z * w u z)
        + ((q : ℝ) * ((q : ℝ) - 1) / (2 * σ) + (q : ℝ) / 2) * ∑ i : Fin k,
            ∫ z, g u z ^ (q - 2) * ‖J u i z‖ ^ 2 * w u z)

end VPFPChaos.Tracking.H1Time
