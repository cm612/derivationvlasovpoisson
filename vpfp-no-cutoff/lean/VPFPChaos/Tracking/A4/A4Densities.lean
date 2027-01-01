module

public import VPFPChaos.Tracking.A4.SpatialDensity

/-!
# A4 support: weighted spatial density of the reference flow

`eq:back` uses that for fixed noise the spatial image at time `t` of
`(1 + |v|²) w`, with `w(z) = ⟨x⟩^{-m} e^{-λ|v|²}`, has a bounded density and
finite mass, uniformly in the noise path and `s ≤ t`.

The completed S2 density theorem requires the field to be `C¹` in space.  The frozen
`Interface.trkA4All` only assumes a jointly measurable, bounded, Lipschitz-in-`x`
field.  We record the exact density statement in both forms so that the regularity gap
is isolated: `trkA4_WeightDensityC1` is proved from `S2`, while
`trkA4_WeightDensityLipschitz` is the precise missing statement without `C¹`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.S2

/-- Weighted spatial density of the A4 flow under the frozen measurable, bounded,
Lipschitz-in-space field hypotheses (no spatial `C¹` assumption). -/
def trkA4_WeightDensityLipschitz : Prop :=
  ∀ (T C₀ m κ lam : ℝ), 0 < T → 3 < m → 0 < κ → 0 < lam →
    ∃ C : ℝ, 0 < C ∧
      ∀ (ν : ℝ), 0 < ν → ν ≤ 1 →
      ∀ (E : ℝ → Pos → Pos),
        Measurable (fun p : ℝ × Pos => E p.1 p.2) →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀) →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖) →
      ∀ (W : Measure C(ℝ≥0, Pos)), IsWienerMeasure W →
      ∀ (Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase),
        trkA4_Flow ν T E W Φ →
      ∀ (p : C(ℝ≥0, Pos)) (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ T →
        trkS2_densityMass
          (trkS2_spatialImage (trkA4_end Φ) p s t
            (fun z : Phase => (1 + ‖z.2‖ ^ 2) * trkA4_w m lam z)) C

/-- Weighted spatial density of the A4 flow with the additional spatial `C¹`
regularity hypothesis used by the completed S2 density theorem. -/
def trkA4_WeightDensityC1 : Prop :=
  ∀ (T C₀ m κ lam : ℝ), 0 < T → 3 < m → 0 < κ → 0 < lam →
    ∃ C : ℝ, 0 < C ∧
      ∀ (ν : ℝ), 0 < ν → ν ≤ 1 →
      ∀ (E : ℝ → Pos → Pos),
        Measurable (fun p : ℝ × Pos => E p.1 p.2) →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀) →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖) →
        (∀ t ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (fun x : Pos => E t x)) →
      ∀ (W : Measure C(ℝ≥0, Pos)), IsWienerMeasure W →
      ∀ (Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase),
        trkA4_Flow ν T E W Φ →
      ∀ (p : C(ℝ≥0, Pos)) (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ T →
        trkS2_densityMass
          (trkS2_spatialImage (trkA4_end Φ) p s t
            (fun z : Phase => (1 + ‖z.2‖ ^ 2) * trkA4_w m lam z)) C

/-- The `C¹` spatial density statement is a consequence of the completed S2
density theorem, with explicit constant `trkS2_weightDensityConst`. -/
theorem trkA4_WeightDensityC1_proved : trkA4_WeightDensityC1 := by
  intro T C₀ m κ lam hT hm hκ hlam
  refine ⟨trkS2_weightDensityConst T C₀ m lam, ?_, ?_⟩
  · unfold trkS2_weightDensityConst
    have hK : 0 ≤ 1 + 2 / lam := by
      have h2 : 0 < 2 / lam := by positivity
      linarith
    have hB : 0 ≤ (1 + 2 / lam) * Real.exp ((lam / 2) * (C₀ * T) ^ 2) *
        VPFPChaos.Tracking.X2.trkX2_velInt ((lam / 2) / 2) := by
      have hvel := VPFPChaos.Tracking.X2.trkX2_velInt_nonneg ((lam / 2) / 2)
      positivity
    have hM : 0 ≤ (1 + 2 / lam) * VPFPChaos.Tracking.X2.trkX2_posInt m *
        VPFPChaos.Tracking.X2.trkX2_velInt (lam / 2) := by
      have hp := VPFPChaos.Tracking.X2.trkX2_posInt_nonneg m
      have hv := VPFPChaos.Tracking.X2.trkX2_velInt_nonneg (lam / 2)
      positivity
    have hmax : 0 ≤ max ((1 + 2 / lam) * Real.exp ((lam / 2) * (C₀ * T) ^ 2) *
          VPFPChaos.Tracking.X2.trkX2_velInt ((lam / 2) / 2))
        ((1 + 2 / lam) * VPFPChaos.Tracking.X2.trkX2_posInt m *
          VPFPChaos.Tracking.X2.trkX2_velInt (lam / 2)) :=
      le_trans hB (le_max_left _ _)
    linarith
  intro ν hν hν1 E hE_meas hE_bdd hE_lip hE_cd W hW Φ hΦ p s t hs hst htT
  obtain ⟨ρ, hρm, hρb, hμ, hmass⟩ :=
    trkA4_weight_density hT hm hκ hlam hν.le hν1 hE_meas hE_bdd hE_lip hE_cd hΦ
      p hs hst htT
  exact ⟨⟨ρ, hρm, hρb, hμ⟩, hmass⟩

end VPFPChaos.Tracking.A4
