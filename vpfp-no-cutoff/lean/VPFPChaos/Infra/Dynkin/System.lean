module

public import VPFPChaos.Infra.Dynkin.Space
public import VPFPChaos.Infra.Dynkin.Hitting

/-!
# Stopped systems, killing rates (definitions of D7)

Blueprint `harness/blueprint/DYNKIN.md`, section D7 (definitions). `live`, `stopT`,
`StoppedSys`, `KillRate`. The mesh and the Riemann lemma of D7 are in `Mesh.lean`.
-/

@[expose] public section

namespace VPFPChaos.Dynkin

open CoulombCutoff MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {U : Type*} [MeasurableSpace U] {N : ℕ}

/-- `u` (a real time) is strictly before the stopping time. -/
def live (ζ : ℝ≥0∞) (u : ℝ) : Prop := (u.toNNReal : ℝ≥0∞) < ζ

/-- Stopped time `t ∧ ζ`, as a non-negative real. -/
noncomputable def stopT (ζ : ℝ≥0∞) (t : ℝ≥0) : ℝ≥0 := (min (t : ℝ≥0∞) ζ).toNNReal

open Classical in
/-- A `k`-particle subsystem of an `N`-particle system, frozen at the stopping time `ζ`, with
drift `b` bounded by `C` and velocities bounded by `M` before `ζ`. The drift may depend on all
`N` particles (it is only required to be adapted). -/
structure StoppedSys {k N : ℕ} (hk : k ≤ N) (σ : ℝ) (ν : Measure U) (W : Measure C(ℝ≥0, Pos))
    (ζ : Samp U N → ℝ≥0∞) (Z : ℝ≥0 → Samp U N → Fin k → Phase)
    (b : ℝ≥0 → Samp U N → Fin k → Pos) (C M : ℝ) : Prop where
  C_nonneg : 0 ≤ C
  M_nonneg : 0 ≤ M
  stop : IsStopTime ζ
  adapted : ∀ t, Measurable[filt t] (Z t)
  cont : ∀ p, Continuous fun t => Z t p
  frozen : ∀ p (t : ℝ≥0), ζ p ≤ (t : ℝ≥0∞) → Z t p = Z (ζ p).toNNReal p
  b_meas : Measurable fun q : ℝ≥0 × Samp U N => b q.1 q.2
  b_adapted : ∀ t, Measurable[filt t] (b t)
  b_cont : ∀ p (s : ℝ≥0), (s : ℝ≥0∞) < ζ p → ContinuousAt (fun u => b u p) s
  b_bdd : ∀ p (s : ℝ≥0) i, (s : ℝ≥0∞) < ζ p → ‖b s p i‖ ≤ C
  v_bdd : ∀ p (s : ℝ≥0) i, (s : ℝ≥0∞) < ζ p → ‖(Z s p i).2‖ ≤ M
  position : ∀ᵐ p ∂(Pr ν W), ∀ (t : ℝ≥0) (i : Fin k), (Z t p i).1 = (Z 0 p i).1 +
    ∫ u in (0 : ℝ)..(t : ℝ), (if live (ζ p) u then (Z u.toNNReal p i).2 else 0)
  velocity : ∀ᵐ p ∂(Pr ν W), ∀ (t : ℝ≥0) (i : Fin k), (Z t p i).2 = (Z 0 p i).2 +
    (∫ u in (0 : ℝ)..(t : ℝ), (if live (ζ p) u then b u.toNNReal p i else 0)) +
    Real.sqrt (2 * σ) • (p.2 (Fin.castLE hk i) (stopT (ζ p) t) - p.2 (Fin.castLE hk i) 0)

open Classical in
/-- A killing rate `c ≥ 0` (bounded, progressively measurable) with its stopped integral `A`. -/
structure KillRate {N : ℕ} (ζ : Samp U N → ℝ≥0∞) (c : ℝ≥0 → Samp U N → ℝ) (Cc : ℝ)
    (A : ℝ≥0 → Samp U N → ℝ) : Prop where
  nonneg : ∀ u p, 0 ≤ c u p
  bdd : ∀ u p, c u p ≤ Cc
  meas : Measurable fun q : ℝ≥0 × Samp U N => c q.1 q.2
  A_def : ∀ p (t : ℝ≥0), A t p = ∫ u in (0 : ℝ)..(t : ℝ),
    (if live (ζ p) u then c u.toNNReal p else 0)
  A_adapted : ∀ t, Measurable[filt t] (A t)

end VPFPChaos.Dynkin
