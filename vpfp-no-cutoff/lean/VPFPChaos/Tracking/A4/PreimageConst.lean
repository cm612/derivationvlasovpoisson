module

public import VPFPChaos.Tracking.A4.PreimageDensity

/-!
# A4 support: unconditional weighted spatial density from the preimage bound

This module proves the explicit uniform preimage-volume bound
`trkA4_end_preimage_volume_le_const` with constant `trkA4_preimageConst T C₀`
independent of `ν, E, W, Φ`, the noise path and the times, and applies the
Radon–Nikodym density theorem from `PreimageDensity.lean` to discharge
`trkA4_WeightDensityLipschitz` without any spatial `C¹` hypothesis.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.S2

/-! ## Explicit uniform preimage constant -/

/-- The explicit real constant dominating the preimage-volume bound of the A4 flow.
It depends only on `T` and `C₀` (the field bounds), not on `ν`, `E`, `W`, `Φ`, the
noise path or the times. -/
noncomputable def trkA4_preimageConst (T C₀ : ℝ) : ℝ :=
  (2 * Real.exp ((1 + C₀) * T)) ^ ((Module.finrank ℝ Phase : ℕ) : ℝ) + 1

/-- The explicit uniform preimage-volume bound
`volume (Φ⁻¹ S) ≤ trkA4_preimageConst T C₀ * volume S`, with the constant independent of
`ν`, `E`, `W`, `Φ`, the noise path and the times. -/
lemma trkA4_end_preimage_volume_le_const
    {T C₀ ν : ℝ} (hT : 0 ≤ T) (hν : 0 ≤ ν)
    {E : ℝ → Pos → Pos}
    (hE_meas : Measurable (fun p : ℝ × Pos => E p.1 p.2))
    (hE_bdd : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀)
    (hE_lip : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖)
    {W : Measure C(ℝ≥0, Pos)}
    {Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase}
    (hΦ : trkA4_Flow ν T E W Φ)
    (p : C(ℝ≥0, Pos)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    ∀ S : Set Phase, MeasurableSet S →
      volume ((trkA4_end Φ p s t) ⁻¹' S) ≤
        ENNReal.ofReal (trkA4_preimageConst T C₀) * volume S := by
  have hC₀ : 0 ≤ C₀ := (norm_nonneg (E 0 0)).trans (hE_bdd 0 ⟨le_rfl, hT⟩ 0)
  have hK_nn : 0 ≤ 2 * Real.exp ((1 + C₀) * T) :=
    mul_nonneg (by norm_num) (Real.exp_pos _).le
  let K : ℝ≥0 := Real.toNNReal (2 * Real.exp ((1 + C₀) * T))
  have hKcoe : (K : ℝ≥0∞) = ENNReal.ofReal (2 * Real.exp ((1 + C₀) * T)) := by
    rw [ENNReal.coe_nnreal_eq, Real.coe_toNNReal _ hK_nn]
  obtain ⟨κ, hκ0, hκtop, hκ⟩ := trkA4_hausdorff_eq_smul_volume
  have hd0 : (0 : ℝ) ≤ ((Module.finrank ℝ Phase : ℕ) : ℝ) := Nat.cast_nonneg _
  have hKpow : ((K : ℝ≥0∞) ^ ((Module.finrank ℝ Phase : ℕ) : ℝ)) =
      ENNReal.ofReal ((2 * Real.exp ((1 + C₀) * T)) ^
        ((Module.finrank ℝ Phase : ℕ) : ℝ)) := by
    rw [hKcoe, ENNReal.ofReal_rpow_of_nonneg hK_nn hd0]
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
  have hbound : volume ((trkA4_end Φ p s t) ⁻¹' S) ≤
      ((K : ℝ≥0∞) ^ ((Module.finrank ℝ Phase : ℕ) : ℝ)) * volume S :=
    (ENNReal.mul_le_mul_iff_left hκ0 hκtop).1 h2
  calc volume ((trkA4_end Φ p s t) ⁻¹' S)
      ≤ ((K : ℝ≥0∞) ^ ((Module.finrank ℝ Phase : ℕ) : ℝ)) * volume S := hbound
    _ = ENNReal.ofReal ((2 * Real.exp ((1 + C₀) * T)) ^
          ((Module.finrank ℝ Phase : ℕ) : ℝ)) * volume S := by rw [hKpow]
    _ ≤ ENNReal.ofReal (trkA4_preimageConst T C₀) * volume S := by
        gcongr
        dsimp [trkA4_preimageConst]
        linarith [Real.rpow_nonneg hK_nn ((Module.finrank ℝ Phase : ℕ) : ℝ)]

/-! ## The weighted spatial density without spatial `C¹` -/

/-- **The weighted spatial-density residual of A4 is proved.** For a jointly measurable,
bounded, Lipschitz-in-`x` field (no spatial `C¹` hypothesis), the weighted spatial image
of `(1+|v|²) w` under the fixed-noise flow has a bounded density and finite mass, with a
constant depending only on `T, C₀, m, κ, lam`, uniformly in `ν, E, W, Φ, p, s, t`. -/
theorem trkA4_WeightDensityLipschitz_of_preimage_proved : trkA4_WeightDensityLipschitz := by
  intro T C₀ m κ lam hT hm hκ hlam
  let Cv : ℝ := trkA4_preimageConst T C₀
  let Cbase : ℝ := trkS2_weightDensityConst T C₀ m lam
  let C : ℝ := Cv * Cbase
  have hCv_nn : 0 ≤ Cv := by
    dsimp [Cv, trkA4_preimageConst]
    have h1 : 0 ≤ (2 * Real.exp ((1 + C₀) * T)) ^
        ((Module.finrank ℝ Phase : ℕ) : ℝ) :=
      Real.rpow_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) _
    linarith
  have hCv1 : 1 ≤ Cv := by
    dsimp [Cv, trkA4_preimageConst]
    have h1 : 0 ≤ (2 * Real.exp ((1 + C₀) * T)) ^
        ((Module.finrank ℝ Phase : ℕ) : ℝ) :=
      Real.rpow_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) _
    linarith
  have hK : 0 ≤ 1 + 2 / lam := by
    have h2 : 0 < 2 / lam := by positivity
    linarith
  let M : ℝ := (1 + 2 / lam) * VPFPChaos.Tracking.X2.trkX2_posInt m *
    VPFPChaos.Tracking.X2.trkX2_velInt (lam / 2)
  have hM_nn : 0 ≤ M :=
    mul_nonneg (mul_nonneg hK (VPFPChaos.Tracking.X2.trkX2_posInt_nonneg m))
      (VPFPChaos.Tracking.X2.trkX2_velInt_nonneg _)
  let B : ℝ := (1 + 2 / lam) * Real.exp ((lam / 2) * (C₀ * T) ^ 2) *
    VPFPChaos.Tracking.X2.trkX2_velInt ((lam / 2) / 2)
  have hB_nn : 0 ≤ B :=
    mul_nonneg (mul_nonneg hK (Real.exp_pos _).le)
      (VPFPChaos.Tracking.X2.trkX2_velInt_nonneg _)
  have hCbase_nn : 0 ≤ Cbase := by
    unfold Cbase trkS2_weightDensityConst
    have hx : B ≤ max B M := le_max_left _ _
    linarith
  have hCB : B ≤ Cbase := by
    unfold Cbase trkS2_weightDensityConst
    linarith [le_max_left B M]
  have hCM : M ≤ Cbase := by
    unfold Cbase trkS2_weightDensityConst
    linarith [le_max_right B M]
  have hCbase_pos : 0 < Cbase := by
    unfold Cbase trkS2_weightDensityConst
    have hx : B ≤ max B M := le_max_left _ _
    linarith
  have hCpos : 0 < C := mul_pos (by linarith : 0 < Cv) hCbase_pos
  refine ⟨C, hCpos, ?_⟩
  intro ν hν hν1 E hE_meas hE_bdd hE_lip W hW Φ hΦ p s t hs hst htT
  have hC₀ : 0 ≤ C₀ := (norm_nonneg (E 0 0)).trans (hE_bdd 0 ⟨le_rfl, hT.le⟩ 0)
  have hD : 0 ≤ C₀ * T := mul_nonneg hC₀ hT.le
  have hEdata : trkS2_FieldData T C₀ E :=
    trkA4_fieldData hT.le hE_meas hE_bdd hE_lip
  have hΦS2 : trkS2FlowEq ν E T (trkA4_end Φ) := trkA4_flowToS2FlowEq hΦ
  have hbij : Function.Bijective (trkA4_end Φ p s t) :=
    trkS2_flowEq_bijective hEdata hν.le hT.le hΦS2 p hs hst htT
  have hΦcont : Continuous (trkA4_end Φ p s t) :=
    trkA4_end_continuous hT.le hν.le hE_meas hE_bdd hE_lip hΦ p hs hst htT
  have hpre : ∀ S : Set Phase, MeasurableSet S →
      volume ((trkA4_end Φ p s t) ⁻¹' S) ≤ ENNReal.ofReal Cv * volume S :=
    trkA4_end_preimage_volume_le_const hT.le hν.le hE_meas hE_bdd hE_lip hΦ p hs hst htT
  have hback : ∀ z : Phase,
      ‖z.2 - ((trkA4_end Φ p s t z).2 - trkS2_noise ν p s t)‖ ≤ C₀ * T := by
    intro z
    have h1 := trkA4_end_velocity_shift hC₀ hE_bdd hΦ p hs hst htT z
    have hts : t - s ≤ T := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hts hC₀)
  have hmpos : 0 < m := by linarith
  have hκ0 : 0 < lam / 2 := by positivity
  have hFm : Measurable (fun z : Phase =>
      (1 + ‖z.2‖ ^ 2) * trkA4_w m lam z) := by
    simpa [trkA4_w_eq_trkS2_weight] using trkS2_weighted_measurable m lam
  have hFnn : ∀ z : Phase, 0 ≤ (1 + ‖z.2‖ ^ 2) * trkA4_w m lam z := by
    intro z
    have hw : 0 ≤ trkA4_w m lam z := by
      rw [trkA4_w_eq_trkS2_weight]
      exact trkS2_weight_nonneg m lam z
    exact mul_nonneg (by positivity) hw
  have hFbound : ∀ z : Phase, (1 + ‖z.2‖ ^ 2) * trkA4_w m lam z ≤
      (1 + 2 / lam) * Real.exp (-(lam / 2) * ‖z.2‖ ^ 2) := by
    intro z
    simpa [trkA4_w_eq_trkS2_weight] using trkS2_weighted_le_exp hmpos hlam z
  have hmass : (∫⁻ z : Phase,
      ENNReal.ofReal ((1 + ‖z.2‖ ^ 2) * trkA4_w m lam z) ∂volume) ≤
      ENNReal.ofReal M := by
    simpa [trkA4_w_eq_trkS2_weight] using
      trkS2_weighted_lintegral_le m lam hm hlam
  have hres := trkA4_spatialImage_densityMass_of_preimage_bound
    (ν := ν) (D := C₀ * T) (K := 1 + 2 / lam) (κ0 := lam / 2)
    (M := M) (C := Cbase) (Cv := Cv)
    hΦcont hbij hpre hCv1 hback hFm hFnn hD hK hκ0 hFbound hmass hM_nn
    hCbase_nn (by simpa [B] using hCB) hCM
  simpa [C, Cv, Cbase] using hres

end VPFPChaos.Tracking.A4
