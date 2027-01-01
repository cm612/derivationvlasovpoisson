module

public import VPFPChaos.Tracking.A4.GradientIntegral
public import VPFPChaos.Tracking.A4.RadialDensity
public import VPFPChaos.Tracking.A4.SpatialDensity
public import VPFPChaos.Tracking.A4.UncurryMeasurable

/-!
# A4 support: the weighted `L¹` gradient estimate behind `g₁ ≲ h L`

Combining the sharp pointwise gradient bound `trkA4_G_norm_le_kernel_integral` with the
spatial density theorem `trkA4_weight_density` and the radial integral bound
`trkA4_lintegral_radial_neg_three_mul_le`, we prove

`∫⁻ z, |G(s,z)| w(z) dz ≤ C (t-s) log(e + a⁻¹)`

with `C` independent of `a`, under the exact S2 spatial `C¹` hypothesis on `E`.  Joint
measurability of the endpoint map in `(z,w)` (needed for the Fubini swap) is supplied
by `trkA4_aemeasurable_uncurry_of_continuous_of_aemeasurable` from `trkA4_Flow` and
`trkA4_end_continuous`.  This is the analytic core of the first `eq:back` conclusion
`g₁ ≲ h L`, since `log(e + a⁻¹) ≤ L` for `a = (L²/N)^{1/3}`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.S2

/-- Weighted `L¹` estimate for the velocity gradient of the backward function. -/
theorem trkA4_lintegral_G_mul_weight_le {φ : Pos → ℝ} (hφ : trkA4_Mollifier φ)
    {ν T C₀ m κ lam : ℝ} (hT : 0 < T) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hm : 3 < m) (hκ : 0 < κ) (hlam : 0 < lam)
    {E : ℝ → Pos → Pos}
    (hE_meas : Measurable (fun p : ℝ × Pos => E p.1 p.2))
    (hE_bdd : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀)
    (hE_lip : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖)
    (hE_cd : ∀ t ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (fun x : Pos => E t x))
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    {Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase}
    (hΦ : trkA4_Flow ν T E W Φ)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) (hpos : 0 < t - s)
    (y : Pos) (k : Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℝ), 0 < a →
      (∫⁻ z : Phase,
          ENNReal.ofReal (‖trkA4_G φ a W Φ s t y k z‖ * trkA4_w m lam z) ∂volume) ≤
        ENNReal.ofReal (C * (t - s) * Real.log (Real.exp 1 + a⁻¹)) := by
  classical
  have hTle : 0 ≤ T := hT.le
  have : IsProbabilityMeasure W := hW.isProbabilityMeasure
  obtain ⟨CG, hCG0, hG⟩ := trkA4_G_norm_le_kernel_integral hφ hTle hν0 hE_meas hE_bdd
    hE_lip hs hst htT hpos hW hΦ y k
  -- the explicit S2 weight-density constant
  let Cd : ℝ := trkS2_weightDensityConst T C₀ m lam
  have hCd : 0 ≤ Cd := by
    dsimp [Cd]
    unfold VPFPChaos.Tracking.S2.trkS2_weightDensityConst
    have hK : 0 ≤ 1 + 2 / lam := by
      have : 0 < 2 / lam := by positivity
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

  refine ⟨CG * ((4 * Real.pi + 1) * Cd), ?_, ?_⟩
  · exact mul_nonneg hCG0 (mul_nonneg (by positivity) hCd)
  intro a ha
  let L : ℝ := Real.log (Real.exp 1 + a⁻¹)
  have hL_nonneg : 0 ≤ L := by
    have hinv : 0 < a⁻¹ := inv_pos.mpr ha
    have harg : Real.exp 1 ≤ Real.exp 1 + a⁻¹ := by linarith
    have h1 : (1 : ℝ) ≤ L := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (Real.exp 1 + a⁻¹) :=
            Real.log_le_log (Real.exp_pos 1) harg
    linarith
  let val : Phase → C(ℝ≥0, Pos) → ℝ := fun z w =>
    (a + ‖y - (trkA4_end Φ w s t z).1‖) ^ (-(3 : ℝ))
  let Gw : Phase → ℝ := fun z => (1 + ‖z.2‖ ^ 2) * trkA4_w m lam z
  -- measurability of the weighted weight and joint measurability of the flow
  have hGw_meas_z : Measurable Gw := by
    have hw : Measurable (fun z : Phase => trkA4_w m lam z) := by
      simpa [trkA4_w_eq_trkS2_weight] using trkS2_weight_measurable m lam
    have h1 : Measurable (fun z : Phase => 1 + ‖z.2‖ ^ 2) := by fun_prop
    dsimp [Gw]
    exact h1.mul hw
  have hval_cont : Continuous (fun x : Pos => (a + ‖y - x‖) ^ (-(3 : ℝ))) := by
    have hnorm : Continuous (fun x : Pos => a + ‖y - x‖) :=
      continuous_const.add (continuous_norm.comp (continuous_const.sub continuous_id))
    exact hnorm.rpow_const (fun x => Or.inl (ne_of_gt (by
      have := norm_nonneg (y - x); linarith)))
  have hJointAE : AEMeasurable
      (Function.uncurry fun z : Phase => fun w : C(ℝ≥0, Pos) =>
        trkA4_end Φ w s t z) (volume.prod W) := by
    refine trkA4_aemeasurable_uncurry_of_continuous_of_aemeasurable
      (ν := (volume : Measure Phase)) (μ := W)
      (u := fun z w => trkA4_end Φ w s t z) ?_ ?_
    · intro w
      exact trkA4_end_continuous hTle hν0 hE_meas hE_bdd hE_lip hΦ w hs hst htT
    · intro z
      simpa [trkA4_end] using hΦ.aemeasurable s t hs hst htT z
  let Hmeas : Phase × Phase → ℝ≥0∞ := fun pz =>
    ENNReal.ofReal ((a + ‖y - pz.1.1‖) ^ (-(3 : ℝ))) * ENNReal.ofReal (Gw pz.2)
  have hHmeas : Measurable Hmeas := by
    have hcont1 : Continuous (fun pz : Phase × Phase => a + ‖y - pz.1.1‖) :=
      continuous_const.add (continuous_norm.comp
        (continuous_const.sub (continuous_fst.comp continuous_fst)))
    have h1 : Measurable (fun pz : Phase × Phase => (a + ‖y - pz.1.1‖) ^ (-(3 : ℝ))) :=
      (hcont1.rpow_const (fun pz => Or.inl (ne_of_gt (by
        have := norm_nonneg (y - pz.1.1); linarith)))).measurable
    have h2 : Measurable (fun pz : Phase × Phase => Gw pz.2) :=
      hGw_meas_z.comp measurable_snd
    exact (ENNReal.measurable_ofReal.comp h1).mul (ENNReal.measurable_ofReal.comp h2)
  have huncurry_ae : AEMeasurable
      (Function.uncurry (fun z w => ENNReal.ofReal (val z w) *
        ENNReal.ofReal (Gw z))) (volume.prod W) := by
    have hpull : AEMeasurable (fun q : Phase × C(ℝ≥0, Pos) =>
        ((Function.uncurry fun z : Phase => fun w : C(ℝ≥0, Pos) =>
          trkA4_end Φ w s t z) q, q.1)) (volume.prod W) :=
      hJointAE.prodMk measurable_fst.aemeasurable
    have hcomp := hHmeas.comp_aemeasurable hpull
    change AEMeasurable (fun q : Phase × C(ℝ≥0, Pos) =>
        ENNReal.ofReal (val q.1 q.2) * ENNReal.ofReal (Gw q.1)) (volume.prod W)
    simpa [Hmeas, val, Gw, Function.uncurry, Function.comp_def] using hcomp
  -- pointwise step against the averaged kernel and the weighted density
  have hstep1 : (∫⁻ z : Phase,
        ENNReal.ofReal (‖trkA4_G φ a W Φ s t y k z‖ * trkA4_w m lam z) ∂volume) ≤
      ENNReal.ofReal (CG * (t - s)) *
        (∫⁻ z : Phase,
          (∫⁻ w : C(ℝ≥0, Pos), ENNReal.ofReal (val z w) ∂W) *
            ENNReal.ofReal (Gw z) ∂volume) := by
    have hpt : ∀ z : Phase,
        ENNReal.ofReal (‖trkA4_G φ a W Φ s t y k z‖ * trkA4_w m lam z) ≤
          ENNReal.ofReal (CG * (t - s)) *
            ((∫⁻ w : C(ℝ≥0, Pos), ENNReal.ofReal (val z w) ∂W) *
              ENNReal.ofReal (Gw z)) := by
      intro z
      have hval_int : Integrable (val z) W :=
        trkA4_kernel_at_endpoint_integrable hW hΦ hs hst htT ha y z
      have hval_nn : ∀ w, 0 ≤ val z w := by
        intro w
        exact Real.rpow_nonneg
          (by linarith [norm_nonneg (y - (trkA4_end Φ w s t z).1)]) _
      have hI_v : ENNReal.ofReal (∫ w, val z w ∂W) =
          ∫⁻ w : C(ℝ≥0, Pos), ENNReal.ofReal (val z w) ∂W :=
        ofReal_integral_eq_lintegral_ofReal hval_int
          (Filter.Eventually.of_forall hval_nn)
      have hGz := hG a ha z
      have hw_nn : 0 ≤ trkA4_w m lam z := by
        simpa [trkA4_w_eq_trkS2_weight] using trkS2_weight_nonneg m lam z
      have hGw_nn : 0 ≤ Gw z := by
        have h1 : 0 ≤ 1 + ‖z.2‖ ^ 2 := by positivity
        exact mul_nonneg h1 hw_nn
      have hw_le : trkA4_w m lam z ≤ Gw z := by
        dsimp [Gw]
        have h1 : 1 ≤ 1 + ‖z.2‖ ^ 2 := by linarith [sq_nonneg ‖z.2‖]
        nlinarith [hw_nn, h1]
      have hcoef_nn : 0 ≤ CG * (t - s) := mul_nonneg hCG0 hpos.le
      have hprod : ‖trkA4_G φ a W Φ s t y k z‖ * trkA4_w m lam z ≤
          CG * (t - s) * (∫ w, val z w ∂W) * Gw z := by
        have h1 : ‖trkA4_G φ a W Φ s t y k z‖ * trkA4_w m lam z ≤
            (CG * (t - s) * ∫ w, val z w ∂W) * trkA4_w m lam z :=
          mul_le_mul_of_nonneg_right hGz hw_nn
        have h2 : CG * (t - s) * (∫ w, val z w ∂W) * trkA4_w m lam z ≤
            CG * (t - s) * (∫ w, val z w ∂W) * Gw z := by
          have hcoef2 : 0 ≤ CG * (t - s) * (∫ w, val z w ∂W) := by
            have hI_nn : 0 ≤ ∫ w, val z w ∂W :=
              integral_nonneg hval_nn
            positivity
          exact mul_le_mul_of_nonneg_left hw_le hcoef2
        exact h1.trans h2
      have hcoef_nn2 : 0 ≤ CG * (t - s) * (∫ w, val z w ∂W) := by
        have hI_nn : 0 ≤ ∫ w, val z w ∂W := integral_nonneg hval_nn
        positivity
      calc ENNReal.ofReal (‖trkA4_G φ a W Φ s t y k z‖ * trkA4_w m lam z)
          ≤ ENNReal.ofReal (CG * (t - s) * (∫ w, val z w ∂W) * Gw z) :=
            ENNReal.ofReal_le_ofReal hprod
        _ = ENNReal.ofReal (CG * (t - s)) *
              ENNReal.ofReal ((∫ w, val z w ∂W) * Gw z) := by
            rw [show CG * (t - s) * (∫ w, val z w ∂W) * Gw z =
                (CG * (t - s)) * ((∫ w, val z w ∂W) * Gw z) by ring]
            rw [ENNReal.ofReal_mul hcoef_nn]
        _ = ENNReal.ofReal (CG * (t - s)) *
              (ENNReal.ofReal (∫ w, val z w ∂W) * ENNReal.ofReal (Gw z)) := by
            rw [ENNReal.ofReal_mul (integral_nonneg hval_nn)]
        _ = ENNReal.ofReal (CG * (t - s)) *
              ((∫⁻ w : C(ℝ≥0, Pos), ENNReal.ofReal (val z w) ∂W) *
                ENNReal.ofReal (Gw z)) := by rw [hI_v]
    calc (∫⁻ z : Phase,
          ENNReal.ofReal (‖trkA4_G φ a W Φ s t y k z‖ * trkA4_w m lam z) ∂volume)
        ≤ ∫⁻ z : Phase, ENNReal.ofReal (CG * (t - s)) *
            ((∫⁻ w : C(ℝ≥0, Pos), ENNReal.ofReal (val z w) ∂W) *
              ENNReal.ofReal (Gw z)) ∂volume := lintegral_mono hpt
      _ = ENNReal.ofReal (CG * (t - s)) *
            (∫⁻ z : Phase,
              (∫⁻ w : C(ℝ≥0, Pos), ENNReal.ofReal (val z w) ∂W) *
                ENNReal.ofReal (Gw z) ∂volume) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  -- swap the two lintegrals and bound each noise slice by the radial density estimate
  let K0 : ℝ := (4 * Real.pi + 1) * Cd
  have hK0 : 0 ≤ K0 := mul_nonneg (by positivity) hCd
  have hslice : ∀ w : C(ℝ≥0, Pos),
      (∫⁻ z : Phase, ENNReal.ofReal (val z w) * ENNReal.ofReal (Gw z) ∂volume) ≤
        ENNReal.ofReal (K0 * L) := by
    intro w
    have hXmeas_w : Measurable (fun z : Phase => (trkA4_end Φ w s t z).1) := by
      have hcont := trkA4_end_continuous hTle hν0 hE_meas hE_bdd hE_lip hΦ w hs hst htT
      exact measurable_fst.comp hcont.measurable
    have hFmeas : Measurable (fun x : Pos =>
        ENNReal.ofReal ((a + ‖y - x‖) ^ (-(3 : ℝ)))) :=
      ENNReal.measurable_ofReal.comp hval_cont.measurable
    have hchange := trkA4_lintegral_spatialImage (Φ := Φ) (p := w) (s := s) (t := t)
      (m := m) (lam := lam) (hXmeas := hXmeas_w) (F := fun x : Pos =>
        ENNReal.ofReal ((a + ‖y - x‖) ^ (-(3 : ℝ)))) hFmeas
    have hleft_eq : (∫⁻ z : Phase,
          ENNReal.ofReal (val z w) * ENNReal.ofReal (Gw z) ∂volume) =
        ∫⁻ x : Pos, ENNReal.ofReal ((a + ‖y - x‖) ^ (-(3 : ℝ))) ∂
          (trkS2_spatialImage (trkA4_end Φ) w s t
            (fun z : Phase => (1 + ‖z.2‖ ^ 2) * trkA4_w m lam z)) := by
      rw [hchange]
    obtain ⟨ρ, hρm, hρb, hμeq, hmass⟩ :=
      trkA4_weight_density hT hm hκ hlam hν0 hν1 hE_meas hE_bdd hE_lip hE_cd hΦ
        w hs hst htT
    have hρ_nn : ∀ x, 0 ≤ ρ x := fun x => (hρb x).1
    have hρ_le : ∀ x, ρ x ≤ Cd := fun x => (hρb x).2
    have hρ_meas_e : Measurable (fun x : Pos => ENNReal.ofReal (ρ x)) :=
      ENNReal.measurable_ofReal.comp hρm
    have hto_density : (∫⁻ x : Pos,
          ENNReal.ofReal ((a + ‖y - x‖) ^ (-(3 : ℝ))) ∂
          (trkS2_spatialImage (trkA4_end Φ) w s t
            (fun z : Phase => (1 + ‖z.2‖ ^ 2) * trkA4_w m lam z))) =
        ∫⁻ x : Pos, ENNReal.ofReal (ρ x) *
          ENNReal.ofReal ((a + ‖y - x‖) ^ (-(3 : ℝ))) ∂volume := by
      rw [hμeq]
      rw [lintegral_withDensity_eq_lintegral_mul _ hρ_meas_e hFmeas]
      apply lintegral_congr
      intro x
      simp [Pi.mul_apply]
    have hmass' : (∫⁻ x : Pos, ENNReal.ofReal (ρ x) ∂volume) ≤ ENNReal.ofReal Cd := by
      have h := hmass
      rw [hμeq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
      simpa [Cd] using h
    have hrad := trkA4_lintegral_radial_neg_three_mul_le a ha y ρ hρm hρ_nn
      Cd Cd hCd hCd hρ_le hmass'
    have hrewrite : (∫⁻ x : Pos, ENNReal.ofReal (ρ x) *
          ENNReal.ofReal ((a + ‖y - x‖) ^ (-(3 : ℝ))) ∂volume) =
        ∫⁻ x : Pos,
          ENNReal.ofReal ((a + ‖y - x‖) ^ (-(3 : ℝ)) * ρ x) ∂volume := by
      apply lintegral_congr
      intro x
      have hpow : 0 ≤ (a + ‖y - x‖) ^ (-(3 : ℝ)) :=
        Real.rpow_nonneg (by linarith [norm_nonneg (y - x)]) _
      rw [mul_comm]
      exact (ENNReal.ofReal_mul hpow).symm
    have hKr : (4 * Real.pi * Cd + Cd) * L = K0 * L := by
      dsimp [K0]; ring
    rw [hleft_eq, hto_density, hrewrite]
    have hrad' : (∫⁻ x : Pos,
        ENNReal.ofReal ((a + ‖y - x‖) ^ (-(3 : ℝ)) * ρ x) ∂volume) ≤
        ENNReal.ofReal ((4 * Real.pi * Cd + Cd) * L) := by
      simpa [L] using hrad
    simpa [hKr] using hrad'
  -- Tonelli and the constant bound on the noise integral
  have hswap : (∫⁻ z : Phase,
        (∫⁻ w : C(ℝ≥0, Pos), ENNReal.ofReal (val z w) ∂W) *
          ENNReal.ofReal (Gw z) ∂volume) =
      ∫⁻ w : C(ℝ≥0, Pos),
        ∫⁻ z : Phase, ENNReal.ofReal (val z w) * ENNReal.ofReal (Gw z) ∂volume ∂W := by
    have h1 : (∫⁻ z : Phase,
          (∫⁻ w : C(ℝ≥0, Pos), ENNReal.ofReal (val z w) ∂W) *
            ENNReal.ofReal (Gw z) ∂volume) =
        ∫⁻ z : Phase, ∫⁻ w : C(ℝ≥0, Pos),
          ENNReal.ofReal (val z w) * ENNReal.ofReal (Gw z) ∂W ∂volume := by
      apply lintegral_congr
      intro z
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    rw [h1]
    exact lintegral_lintegral_swap huncurry_ae
  have hnoise_bound : (∫⁻ w : C(ℝ≥0, Pos),
        ∫⁻ z : Phase, ENNReal.ofReal (val z w) * ENNReal.ofReal (Gw z) ∂volume ∂W) ≤
      ENNReal.ofReal (K0 * L) := by
    calc (∫⁻ w : C(ℝ≥0, Pos),
          ∫⁻ z : Phase, ENNReal.ofReal (val z w) * ENNReal.ofReal (Gw z) ∂volume ∂W)
        ≤ ∫⁻ w : C(ℝ≥0, Pos), ENNReal.ofReal (K0 * L) ∂W :=
          lintegral_mono hslice
      _ = ENNReal.ofReal (K0 * L) := by
          rw [lintegral_const]
          simp [measure_univ]
  have hfinal := hstep1.trans (by
    have := mul_le_mul_of_nonneg_left hnoise_bound
      (by positivity : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (CG * (t - s)))
    simpa [hswap] using this)
  have hcoef : CG * (t - s) * (K0 * L) =
      (CG * ((4 * Real.pi + 1) * Cd)) * (t - s) * L := by
    dsimp [K0]; ring
  have hcoef_nn : 0 ≤ CG * (t - s) * (K0 * L) := by
    have h1 : 0 ≤ CG * (t - s) := mul_nonneg hCG0 hpos.le
    exact mul_nonneg h1 (mul_nonneg hK0 hL_nonneg)
  calc (∫⁻ z : Phase,
        ENNReal.ofReal (‖trkA4_G φ a W Φ s t y k z‖ * trkA4_w m lam z) ∂volume)
      ≤ ENNReal.ofReal (CG * (t - s)) * ENNReal.ofReal (K0 * L) := hfinal
    _ = ENNReal.ofReal (CG * (t - s) * (K0 * L)) := by
        rw [ENNReal.ofReal_mul (mul_nonneg hCG0 hpos.le)]
    _ = ENNReal.ofReal ((CG * ((4 * Real.pi + 1) * Cd)) * (t - s) * L) := by
        rw [hcoef]

end VPFPChaos.Tracking.A4
