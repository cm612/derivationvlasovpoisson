module

public import VPFPChaos.Tracking.H2.Identity
public import VPFPChaos.Tracking.X2.X2SignedStopped
public import VPFPChaos.Infra.Dynkin.Surviving

/-!
# Plan for the closing of `trkH2All` (open, with `sorry`)

Step A: time-dependent surviving Dynkin inequality.
Step B: the stopped `n`-particle system for the H2 solution.
Step C: assembly of `trkH2All` from A and B (statement only).
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2.Close

open CoulombCutoff MeasureTheory Set Filter
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.X2
open VPFPChaos.Dynkin

open Classical in
/-- Step A. Signed surviving Dynkin inequality with a time-dependent test `Ψ` and a
bounded signed killing rate `c` (`A` its stopped integral). The frozen-part derivative
term is dropped, which is allowed because `Ψ ≥ 0`. -/
theorem trkH2c_dynkin_surv_time
    {U : Type*} [MeasurableSpace U] {k N : ℕ} {hk : k ≤ N} {σ : ℝ}
    {ν : Measure U} [IsProbabilityMeasure ν] {W : Measure C(ℝ≥0, Pos)}
    (hW : IsWienerMeasure W)
    {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M : ℝ}
    (hS : StoppedSys hk σ ν W ζ Z b C M) (hσ : 0 ≤ σ)
    {c : ℝ≥0 → Samp U N → ℝ} {Cc : ℝ}
    (hcm : Measurable fun q : ℝ≥0 × Samp U N => c q.1 q.2)
    (hcb : ∀ u p, |c u p| ≤ Cc)
    {A : ℝ≥0 → Samp U N → ℝ}
    (hAdef : ∀ p (t : ℝ≥0), A t p = ∫ u in (0 : ℝ)..(t : ℝ),
      if live (ζ p) u then c u.toNNReal p else 0)
    (hAad : ∀ t, Measurable[filt (U := U) (N := N) t] (A t))
    {Ψ Ψ' : ℝ≥0 → (Fin k → Phase) → ℝ} {t : ℝ≥0} {K L : ℝ}
    (hΨ0 : ∀ u z, u ≤ t → 0 ≤ Ψ u z)
    (hΨK : ∀ u, u ≤ t → IsC3b (Ψ u) K)
    (hΨL : ∀ u, u ≤ t → ∀ z, |Ψ' u z| ≤ L)
    (hΨ'c : ContinuousOn (fun p : ℝ≥0 × (Fin k → Phase) => Ψ' p.1 p.2) (Iic t ×ˢ univ))
    (hFTC : ∀ u v z, u ≤ v → v ≤ t →
      Ψ v z - Ψ u z = ∫ q in (u : ℝ)..(v : ℝ), Ψ' q.toNNReal z)
    {s r : ℝ≥0} (hsr : s ≤ r) (hrt : r ≤ t) :
    ∫ p : Samp U N, (if (r : ℝ≥0∞) < ζ p then Real.exp (-A r p) * Ψ r (Z r p) else 0) ∂(Pr ν W : Measure (Samp U N))
      ≤ ∫ p : Samp U N, (if (s : ℝ≥0∞) < ζ p then Real.exp (-A s p) * Ψ s (Z s p) else 0) ∂(Pr ν W : Measure (Samp U N))
        + ∫ p : Samp U N, (∫ q in (s : ℝ)..(r : ℝ), (if live (ζ p) q then
            Real.exp (-A q.toNNReal p) * (genK σ (Ψ q.toNNReal) (Z q.toNNReal p) (b q.toNNReal p)
              + Ψ' q.toNNReal (Z q.toNNReal p) - c q.toNNReal p * Ψ q.toNNReal (Z q.toNNReal p))
            else 0)) ∂(Pr ν W : Measure (Samp U N)) := by
  sorry

/-- Step B. For the H2 solution: a measurable canonical version `Zc` equal to `Z` a.e., and a
`StoppedSys` on `n` particles with stopping time `min(τ, T)`, whose indicator gives `χ_t`
for `t ∈ [0,T)`. The drift is `trkH2_forceN`, the velocity bound is `N` and the drift bound
is `N^8` before the stop. -/
theorem trkH2c_stopped_system
    (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T ν : ℝ) (E : ℝ → Pos → Pos) {n : ℕ}
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W)
    (Z : Config n × Noise n → ℝ → Config n)
    (hsol : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH2_IsSolN N ν T ω.1 ω.2 (Z ω)) :
    ∃ (Zc : Config n × Noise n → ℝ → Config n)
      (ζ : Samp (Config n) n → ℝ≥0∞) (Zs : ℝ≥0 → Samp (Config n) n → Fin n → Phase)
      (bs : ℝ≥0 → Samp (Config n) n → Fin n → Pos) (C M : ℝ),
      StoppedSys (le_refl n) ν (Measure.pi fun _ : Fin n => initialMeasure fIn) W ζ Zs bs C M ∧
      (∀ᵐ ω ∂(sampleLaw n fIn W), ∀ t ∈ Icc (0 : ℝ) T, Zc ω t = Z ω t) ∧
      (∀ᵐ ω ∂(sampleLaw n fIn W), ∀ t ∈ Ico (0 : ℝ) T,
        trkH2_chi φ m N b M0 T E (Zc ω) t = if (ENNReal.ofReal t) < ζ ω then 1 else 0) := by
  sorry

/-- Step C. Assembly: Step A with `ψ_n(q,z) = trkH2_weightedTest` (the `n`-particle weighted
test, whose time derivative and generator are given by `trkH2_weighted_genK_identity`), the
killing rate `c = trkH2_rate`, and Step B, gives the inequality of `trkH2All`. The absolute
source and the flux are obtained by the pointwise identity and `trkH2_weight_abs_le`. -/
theorem trkH2c_assembly : VPFPChaos.Tracking.Interface.trkH2All := by
  sorry

end VPFPChaos.Tracking.H2.Close
