module

public import VPFPChaos.Tracking.A4.BackwardStability
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# A4 support: preimage volume bound for the fixed-noise flow

From the antilipschitz estimate `trkA4_end_antilipschitz` we obtain a uniform
preimage volume bound `volume (F⁻¹ S) ≤ Cv * volume S` for every measurable set `S`
and every continuous noise path, with `Cv` independent of the noise, time and set.
This replaces exact phase-volume preservation in the weighted spatial-density proof.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set Metric Filter Topology
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- Hausdorff measure on `Phase` is a scalar multiple of Lebesgue measure. -/
lemma trkA4_hausdorff_eq_smul_volume :
    ∃ κ : ℝ≥0∞, κ ≠ 0 ∧ κ ≠ ⊤ ∧
      ∀ A : Set Phase, μH[((Module.finrank ℝ Phase : ℕ) : ℝ)] A = κ * volume A := by
  have _hP : (volume : Measure Phase).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure Pos) (volume : Measure Pos)
  obtain ⟨k, hk0, hk⟩ : ∃ k : ℝ≥0, 0 < k ∧
      μH[((Module.finrank ℝ Phase : ℕ) : ℝ)] = k • (volume : Measure Phase) :=
    ⟨Measure.addHaarScalarFactor (μH[((Module.finrank ℝ Phase : ℕ) : ℝ)])
        (volume : Measure Phase),
      Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _,
      Measure.isAddLeftInvariant_eq_smul _ _⟩
  refine ⟨(k : ℝ≥0∞), ENNReal.coe_ne_zero.2 hk0.ne', ENNReal.coe_ne_top, fun A => ?_⟩
  rw [hk, smul_apply, ENNReal.smul_def, smul_eq_mul]

/-- Uniform preimage volume bound for the A4 endpoint map. -/
theorem trkA4_end_preimage_volume_le {T C₀ ν : ℝ} (hT : 0 ≤ T) (hν : 0 ≤ ν)
    {E : ℝ → Pos → Pos}
    (hE_meas : Measurable (fun p : ℝ × Pos => E p.1 p.2))
    (hE_bdd : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀)
    (hE_lip : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖)
    {W : Measure C(ℝ≥0, Pos)}
    {Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase}
    (hΦ : trkA4_Flow ν T E W Φ)
    (p : C(ℝ≥0, Pos)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    ∃ Cv : ℝ≥0∞, Cv ≠ ⊤ ∧ ∀ S : Set Phase, MeasurableSet S →
      volume ((trkA4_end Φ p s t) ⁻¹' S) ≤ Cv * volume S := by
  have hC₀ : 0 ≤ C₀ := (norm_nonneg (E 0 0)).trans (hE_bdd 0 ⟨le_rfl, hT⟩ 0)
  have hK_nn : 0 ≤ 2 * Real.exp ((1 + C₀) * T) :=
    mul_nonneg (by norm_num) (Real.exp_pos _).le
  let K : ℝ≥0 := Real.toNNReal (2 * Real.exp ((1 + C₀) * T))
  obtain ⟨κ, hκ0, hκtop, hκ⟩ := trkA4_hausdorff_eq_smul_volume
  have hd0 : (0 : ℝ) ≤ ((Module.finrank ℝ Phase : ℕ) : ℝ) := Nat.cast_nonneg _
  refine ⟨((K : ℝ≥0∞) ^ ((Module.finrank ℝ Phase : ℕ) : ℝ)), ?_, ?_⟩
  · exact ENNReal.rpow_ne_top_of_nonneg hd0 ENNReal.coe_ne_top
  intro S _hS
  have hAL := trkA4_end_antilipschitz hT hν hE_meas hE_bdd hE_lip hΦ p hs hst htT
  have hpre := hAL.hausdorffMeasure_preimage_le hd0 S
  rw [hκ, hκ] at hpre
  have h2 : volume ((trkA4_end Φ p s t) ⁻¹' S) * κ ≤
      (((K : ℝ≥0∞) ^ ((Module.finrank ℝ Phase : ℕ) : ℝ)) * volume S) * κ := by
    calc volume ((trkA4_end Φ p s t) ⁻¹' S) * κ
        = κ * volume ((trkA4_end Φ p s t) ⁻¹' S) := mul_comm _ _
      _ ≤ _ := hpre
      _ = _ := by ring
  exact (ENNReal.mul_le_mul_iff_left hκ0 hκtop).1 h2

end VPFPChaos.Tracking.A4
