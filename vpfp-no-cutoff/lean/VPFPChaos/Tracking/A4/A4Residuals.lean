module

public import VPFPChaos.Tracking.A4.A4Densities

/-!
# A4 support: the three isolated analytic inputs to `Interface.trkA4All`

The frozen interface `trkA4All` asks for the three `eq:back` estimates.  The first
branch `‖G‖ ≤ C h a⁻³`, the `g₁` estimate (conditional on the weighted spatial
density) and the time-interpolation step for `g₂` are proved in this directory.
The remaining analytic inputs are recorded here as exact propositions with the
same quantifier order as the frozen interface:

* `trkA4_WeightDensityLipschitz` (in `A4Densities.lean`): the S2 spatial density
  without the spatial `C¹` hypothesis;
* `trkA4_U2Branch`: the parabolic second branch
  `‖G‖ ≤ C a⁻² / √(ν (t-s))`;
* `trkA4_EnergyL2Input`: joint measurability in `s` and the weighted space-time
  `L²` energy bound `ν ∫₀ᵗ ∫ |G|² w ≤ C a⁻¹`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- Second branch of the `U` estimate in `eq:back`,
`‖G(s,z)‖ ≤ C a⁻² / √(ν (t-s))`, uniform in the field, noise law and flow. -/
def trkA4_U2Branch : Prop :=
  ∀ (T C₀ m κ : ℝ), 0 < T → 3 < m → 0 < κ →
  ∀ (φ : Pos → ℝ), trkA4_Mollifier φ →
  ∀ (lam : ℝ), 0 < lam → lam ≤ κ / 2 → lam ≤ 1 / 2 →
    ∃ C : ℝ, 0 < C ∧
      ∀ (ν : ℝ), 0 < ν → ν ≤ 1 →
      ∀ (E : ℝ → Pos → Pos),
        Measurable (fun p : ℝ × Pos => E p.1 p.2) →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀) →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖) →
      ∀ (W : Measure C(ℝ≥0, Pos)), IsWienerMeasure W →
      ∀ (N : ℕ), 2 ≤ N →
      ∀ (Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase),
        trkA4_Flow ν T E W Φ →
        ∀ (y : Pos) (k : Fin 3) (t : ℝ), 0 ≤ t → t ≤ T →
          ∀ s : ℝ, 0 ≤ s → s ≤ t → ∀ z : Phase,
            ‖trkA4_G φ (trkA4_a N) W Φ s t y k z‖ ≤
              C * (((trkA4_a N) ^ 2)⁻¹ / Real.sqrt (ν * (t - s)))

/-- Weighted space-time `L²` energy bound for `G` together with the measurability in
`s` of the weighted `L²` slice `M(s) = ∫ |G(s,z)|² w(z) dz`. -/
def trkA4_EnergyL2Input : Prop :=
  ∀ (T C₀ m κ : ℝ), 0 < T → 3 < m → 0 < κ →
  ∀ (φ : Pos → ℝ), trkA4_Mollifier φ →
  ∀ (lam : ℝ), 0 < lam → lam ≤ κ / 2 → lam ≤ 1 / 2 →
    ∃ C : ℝ, 0 < C ∧
      ∀ (ν : ℝ), 0 < ν → ν ≤ 1 →
      ∀ (E : ℝ → Pos → Pos),
        Measurable (fun p : ℝ × Pos => E p.1 p.2) →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀) →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖) →
      ∀ (W : Measure C(ℝ≥0, Pos)), IsWienerMeasure W →
      ∀ (N : ℕ), 2 ≤ N →
      ∀ (Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase),
        trkA4_Flow ν T E W Φ →
        ∀ (y : Pos) (k : Fin 3) (t : ℝ), 0 ≤ t → t ≤ T →
          AEMeasurable (fun s : ℝ =>
              ∫⁻ z : Phase,
                ENNReal.ofReal (trkA4_w m lam z) *
                  ENNReal.ofReal
                    (‖trkA4_G φ (trkA4_a N) W Φ s t y k z‖ ^ 2) ∂volume)
            (volume.restrict (Set.Ioc (0 : ℝ) t)) ∧
          ENNReal.ofReal ν * ∫⁻ s in Set.Ioc (0 : ℝ) t,
              (∫⁻ z : Phase,
                ENNReal.ofReal (trkA4_w m lam z) *
                  ENNReal.ofReal
                    (‖trkA4_G φ (trkA4_a N) W Φ s t y k z‖ ^ 2) ∂volume) ≤
            ENNReal.ofReal (C * (trkA4_a N)⁻¹)

/-- Bundle of the three remaining analytic inputs. -/
def trkA4_ResidualInputs : Prop :=
  trkA4_WeightDensityLipschitz ∧ trkA4_U2Branch ∧ trkA4_EnergyL2Input

end VPFPChaos.Tracking.A4
