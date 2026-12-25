module

public import ChaosF.Final.Proofs.ThcM
public import ChaosF.Final.Proofs.ThcRate
public import ChaosF.Final.Proofs.ThcCont

/-! # Thermal part: the stop-free integrated bound along the flow (items (1), (2) wired into `thc_M_integrate`).

`thc_M_chain`: with the constant `B0` of `thc_rate` (rate versus score sum) and the continuity `thc_cont`, the integrated
estimate of `thc_M_integrate` holds with no extra hypothesis, for every good datum `Z0`, `N >= 2`, `beta` in `BetaRange`,
thermal `f`, and `t` in `[0,T]`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set

/-- The integrated estimate `|M_t - M_0| <= |int scoreSumS(thc_A)| + int B0 (1 + meanspeed)` with `B0` from `thc_rate`. -/
theorem thc_M_chain {γ T pad C c : ℝ} (hC0 : 0 < C) (ζ : ℝ → ℝ) (hζ : Cutoff ζ) :
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ β : ℝ, BetaRange β → ∀ f : ℝ → Phase → ℝ, ThermalData γ T pad C c f →
      ∀ N : ℕ, 2 ≤ N → ∀ Z₀ : Config N, Z₀ ∈ goodInitial (N := N) ζ β → ∀ t ∈ Icc 0 T,
        |(General.likelihood (coreForce ζ (coreRadius β N)) f t Z₀ +
            γ * thb_B ζ (coreRadius β N) f t (particleFlow ζ β t Z₀)) -
          γ * thb_B ζ (coreRadius β N) f 0 Z₀| ≤
          |∫ u in (0:ℝ)..t, scoreSumS (thc_A γ f) f (coreForce ζ (coreRadius β N)) u
              (particleFlow ζ β u Z₀)| +
            ∫ u in (0:ℝ)..t, B₀ * (1 + thc_meanspeed (particleFlow ζ β u Z₀)) := by
  obtain ⟨B₀, hB₀, hR⟩ := thc_rate ζ hζ γ T pad C c hC0
  refine ⟨B₀, hB₀, fun β hβ f hf N hN Z₀ hZ t ht => ?_⟩
  have hN1 : 1 ≤ N := by omega
  exact thc_M_integrate hf hζ hN1 Z₀ hZ
    (fun s hs W => hR β hβ f hf N hN s hs W)
    (thc_cont hf hζ hN1 Z₀ hZ) ht

end ChaosF
