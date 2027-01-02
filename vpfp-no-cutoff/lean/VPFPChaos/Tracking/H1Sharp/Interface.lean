module

public import VPFPChaos.Tracking.H1Time.Interface

/-!
# The weighted energy inequality H1 with an error of first order in `q`
-/

@[expose] public section

namespace VPFPChaos.Tracking.H1Sharp

open CoulombCutoff MeasureTheory Set Function
open scoped NNReal ENNReal
open VPFPChaos.Tracking.H1Time

/-- **H1, sharp in `q`** (repair P10): as `trkH1AllTime`, but the weight error is that of the conjugated
Laplacian. With `P_i = ∇_{v_i} log w` it is `σ (|P|²/q - ((q-2)/q) Δ_v log w) + |P|²/(2q)` in place of
`σ Δ_v w / w + (q/2) |P|²`. For `w = exp(q λ 𝔥) 𝒲` this is at most `6 q λ² |v|²`, of first order in `q`, and
is absorbed by `λ' = -64 λ²`; the error in `trkH1AllTime` is of order `q³ λ² |v|²` and is not. -/
def trkH1SharpTime : Prop :=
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
))) / w u z
            + σ * ∑ i : Fin k, (
                ‖gradient (fun v => Real.log (w u (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2 / (q : ℝ)
                - (((q : ℝ) - 2) / (q : ℝ)) *
                  Laplacian.laplacian (fun v => Real.log (w u (Function.update z i ((z i).1, v)))) (z i).2)
            + (1 / (2 * (q : ℝ))) * ∑ i : Fin k,
                ‖gradient (fun v => Real.log (w u (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2
            - (q : ℝ) * Wf u z))
        + (∫ z, (q : ℝ) * g u z ^ (q - 1) * S u z * w u z)
        + ((q : ℝ) * ((q : ℝ) - 1) / (2 * σ) + (q : ℝ) / 2) * ∑ i : Fin k,
            ∫ z, g u z ^ (q - 2) * ‖J u i z‖ ^ 2 * w u z)

end VPFPChaos.Tracking.H1Sharp
