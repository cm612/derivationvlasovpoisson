module

public import VPFPChaos.Tracking.A4.UniformG1
public import VPFPChaos.Tracking.A4.G2Time
public import VPFPChaos.Tracking.A4.A4DensityOfVolume
public import VPFPChaos.Tracking.A4.A4EnergyBridge

/-!
# A4 final assembly: `eq:back` from the isolated analytic inputs

This file combines the verified first branch `‖G‖ ≤ C h a⁻³` (`UniformBackward`),
the `g₁` estimate (`UniformG1`) and the `g₂` time-integration estimate (`G2Time`,
which uses only the weighted `L²` energy input, not the second `U` branch) into
the exact frozen `Interface.trkA4All`, assuming the three isolated inputs
`trkA4_ResidualInputs` (weighted spatial density without `C¹`, the second pointwise
branch `U ≲ a⁻²/√(ν h)`, and the weighted space-time `L²` energy bound with its
measurability in `s`).
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- A4 assembled from the three isolated residual inputs. -/
theorem trkA4_all_of_residuals (hRes : trkA4_ResidualInputs) : trkA4All := by
  obtain ⟨hDens, hU2, hEn⟩ := hRes
  intro T C₀ m κ hT hm hκ φ hφ lam hlam hlamκ hlam1
  obtain ⟨CU, hCU0, hU1⟩ := trkA4_G_norm_le_h_uniform hφ T C₀ hT.le
  obtain ⟨C2, hC2pos, hU2b⟩ := hU2 T C₀ m κ hT hm hκ φ hφ lam hlam hlamκ hlam1
  obtain ⟨Cg, hCgpos, hG1⟩ :=
    trkA4_g1_le_uniform hφ T C₀ m κ lam hT hm hκ hlam hDens
  obtain ⟨Cg2, hCg2pos, hG2⟩ :=
    trkA4_g2_integral_le_of_energy hEn T C₀ m κ hT hm hκ φ hφ lam hlam hlamκ hlam1
  let C4 : ℝ := max CU C2
  have hC4pos : 0 < C4 := lt_of_lt_of_le hC2pos (le_max_right _ _)
  have hCU_le : CU ≤ C4 := le_max_left _ _
  have hC2_le : C2 ≤ C4 := le_max_right _ _
  let C : ℝ := max Cg (max Cg2 C4)
  have hCpos : 0 < C := lt_of_lt_of_le hCgpos (le_max_left _ _)
  have hCg_le : Cg ≤ C := le_max_left _ _
  have hCg2_le : Cg2 ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC4_le : C4 ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨C, hCpos, ?_⟩
  intro ν hν hν1 E hE_meas hE_bdd hE_lip W hW N hN Φ hΦ y k t ht0 htT
  refine ⟨?_, ?_⟩
  · intro s hs0 hst
    have hh : 0 ≤ t - s := sub_nonneg.mpr hst
    have ha := trkA4_a_pos hN
    have hLpos : 0 < trkA4_L N := trkA4_L_pos N
    have ha3eq : (trkA4_a N) ^ (-(3 : ℝ)) = ((trkA4_a N) ^ 3)⁻¹ := by
      simpa using (Real.rpow_neg ha.le (3 : ℝ))
    -- pointwise field bound with the minimum of the two branches
    have hUmin : ∀ z : Phase,
        ‖trkA4_G φ (trkA4_a N) W Φ s t y k z‖ ≤
          C * min ((t - s) * ((trkA4_a N) ^ 3)⁻¹)
            (((trkA4_a N) ^ 2)⁻¹ / Real.sqrt (ν * (t - s))) := by
      intro z
      let A : ℝ := (t - s) * ((trkA4_a N) ^ 3)⁻¹
      let B : ℝ := ((trkA4_a N) ^ 2)⁻¹ / Real.sqrt (ν * (t - s))
      have hA_nn : 0 ≤ A := by
        dsimp [A]
        have h1 : 0 ≤ ((trkA4_a N) ^ 3)⁻¹ := by positivity
        positivity
      have hB_nn : 0 ≤ B := by
        dsimp [B]
        have h1 : 0 ≤ ((trkA4_a N) ^ 2)⁻¹ := by positivity
        have h2 : 0 ≤ Real.sqrt (ν * (t - s)) := Real.sqrt_nonneg _
        positivity
      have hUA : ‖trkA4_G φ (trkA4_a N) W Φ s t y k z‖ ≤ C4 * A := by
        have h := hU1 ν hν.le E hE_meas hE_bdd hE_lip W hW Φ hΦ s t hs0 hst htT
          y k (trkA4_a N) ha z
        have h' : C4 * A = C4 * ((t - s) * ((trkA4_a N) ^ 3)⁻¹) := rfl
        rw [h']
        calc ‖trkA4_G φ (trkA4_a N) W Φ s t y k z‖
            ≤ CU * (trkA4_a N) ^ (-(3 : ℝ)) * (t - s) := h
          _ = CU * A := by dsimp [A]; rw [ha3eq]; ring
          _ ≤ C4 * A := mul_le_mul_of_nonneg_right hCU_le hA_nn
      have hUB : ‖trkA4_G φ (trkA4_a N) W Φ s t y k z‖ ≤ C4 * B := by
        have h := hU2b ν hν hν1 E hE_meas hE_bdd hE_lip W hW N hN Φ hΦ y k t ht0 htT
          s hs0 hst z
        have h' : C4 * B = C4 * (((trkA4_a N) ^ 2)⁻¹ / Real.sqrt (ν * (t - s))) := rfl
        rw [h']
        calc ‖trkA4_G φ (trkA4_a N) W Φ s t y k z‖
            ≤ C2 * B := h
          _ ≤ C4 * B := mul_le_mul_of_nonneg_right hC2_le hB_nn
      have hmin4 : ‖trkA4_G φ (trkA4_a N) W Φ s t y k z‖ ≤ C4 * min A B := by
        rcases le_total A B with hAB | hBA
        · rw [min_eq_left hAB]
          exact hUA
        · rw [min_eq_right hBA]
          exact hUB
      have hmin_nn : 0 ≤ min A B := le_min hA_nn hB_nn
      calc ‖trkA4_G φ (trkA4_a N) W Φ s t y k z‖
          ≤ C4 * min A B := hmin4
        _ ≤ C * min A B := mul_le_mul_of_nonneg_right hC4_le hmin_nn
    refine ⟨hUmin, ?_⟩
    -- g1 estimate
    have hg1 := hG1 ν hν hν1 E hE_meas hE_bdd hE_lip W hW Φ hΦ s t hs0 hst htT
      y k N hN
    have hcoef_nn : 0 ≤ (t - s) * trkA4_L N := mul_nonneg hh hLpos.le
    have hle : Cg * ((t - s) * trkA4_L N) ≤ C * ((t - s) * trkA4_L N) :=
      mul_le_mul_of_nonneg_right hCg_le hcoef_nn
    exact hg1.trans (ENNReal.ofReal_le_ofReal hle)
  · -- g2 integral estimate
    have hg2 := hG2 ν hν hν1 E hE_meas hE_bdd hE_lip W hW N hN Φ hΦ y k t ht0 htT
    have hainv_nn : 0 ≤ (trkA4_a N)⁻¹ := inv_nonneg.mpr (trkA4_a_pos hN).le
    have hle : Cg2 * (trkA4_a N)⁻¹ ≤ C * (trkA4_a N)⁻¹ :=
      mul_le_mul_of_nonneg_right hCg2_le hainv_nn
    exact hg2.trans (ENNReal.ofReal_le_ofReal hle)

/-- The frozen interface theorem, conditional on the three residual inputs. -/
theorem trkA4_all_of_inputs
    (hDens : trkA4_WeightDensityLipschitz)
    (hU2 : trkA4_U2Branch)
    (hEn : trkA4_EnergyL2Input) : trkA4All :=
  trkA4_all_of_residuals ⟨hDens, hU2, hEn⟩


/-- A4 assembled from phase-volume preservation, the second `U` branch and the
weighted space-time `L²` energy input. -/
theorem trkA4_all_of_volume_inputs
    (hvol : trkA4_PhaseVolumePreserving)
    (hU2 : trkA4_U2Branch)
    (hEn : trkA4_EnergyL2Input) : trkA4All :=
  trkA4_all_of_inputs (trkA4_WeightDensityLipschitz_of_volume hvol) hU2 hEn


/-- A4 assembled from phase-volume preservation, the second `U` branch and the
TeX-shaped weighted energy input. -/
theorem trkA4_all_of_volume_tex_inputs
    (hvol : trkA4_PhaseVolumePreserving)
    (hU2 : trkA4_U2Branch)
    (hEn : trkA4_EnergyL2InputTeX) : trkA4All :=
  trkA4_all_of_volume_inputs hvol hU2 (trkA4_EnergyL2Input_of_tex hEn)

end VPFPChaos.Tracking.A4
