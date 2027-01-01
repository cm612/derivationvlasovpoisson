module

public import VPFPChaos.Tracking.R1.Density
public import VPFPChaos.Tracking.R1.PN
public import VPFPChaos.Tracking.Interface.A3
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Block R1: averaging fields against the adapted mollifiers

This file proves the abstract mapping lemma which converts an `L^p` bound on a
vector field `F` into a normalized `ℓ^p` bound on the sequence of averaged
integrals `∫ η_i • F`, using the uniform density bound of `trkR1_eta`.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.R1

open CoulombCutoff MeasureTheory Set Classical
open scoped NNReal ENNReal

open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.A1

/-- Each single adapted mollifier `η_i` is a probability density. -/
lemma trkR1_termMeasure_isProbability {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ)
    {M : ℝ} {N : ℕ} (hN : 1 ≤ N) (X : Fin N → Pos) (i : Fin N) :
    IsProbabilityMeasure ((volume : Measure Pos).withDensity fun x =>
      ENNReal.ofReal (trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i))) := by
  rw [isProbabilityMeasure_iff]
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint := trkR1_eta_term_integrable hφ hN M X i
  have hnonneg : 0 ≤ᵐ[volume] fun x : Pos =>
      trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i) := by
    refine Filter.Eventually.of_forall fun x => ?_
    have ha : 0 < trkR1Radius M (trkR1Ell N) N X i / 4 := by
      linarith [trkR1_radius_pos (M := M) hN X i]
    unfold trkR1Mollify
    exact mul_nonneg (by positivity) (hφ.2.1 _)
  have hlin := ofReal_integral_eq_lintegral_ofReal hint hnonneg
  rw [trkR1_eta_term_integral hφ hN M X i] at hlin
  simpa using hlin.symm

/-- Measurability of a single adapted mollifier term. -/
lemma trkR1_term_measurable {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ)
    {M : ℝ} {N : ℕ} (hN : 1 ≤ N) (X : Fin N → Pos) (i : Fin N) :
    Measurable fun x : Pos =>
      trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i) := by
  have hA1 : trkA1_Mollifier φ := trkR1_to_A1_mollifier hφ
  have ha : 0 < trkR1Radius M (trkR1Ell N) N X i / 4 := by
    linarith [trkR1_radius_pos (M := M) hN X i]
  have hcont : Continuous fun x : Pos =>
      trkA1_phiA φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i) :=
    (trkA1_phiA_continuous hA1 _).comp (continuous_id.sub continuous_const)
  simpa [trkR1_mollify_eq_phiA] using hcont.measurable

/-- Pointwise relation between the sum of the component densities and `trkR1_eta`. -/
lemma trkR1_sum_terms_eq_mul_eta {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ)
    {M : ℝ} {N : ℕ} (hN : 1 ≤ N) (X : Fin N → Pos) (x : Pos) :
    (∑ i : Fin N, ENNReal.ofReal
      (trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i))) =
      ENNReal.ofReal (trkR1_eta φ M X x) * (N : ℝ≥0∞) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin N)), 0 ≤
      trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i) := by
    intro i _
    have ha : 0 < trkR1Radius M (trkR1Ell N) N X i / 4 := by
      linarith [trkR1_radius_pos (M := M) hN X i]
    unfold trkR1Mollify
    exact mul_nonneg (by positivity) (hφ.2.1 _)
  calc (∑ i : Fin N, ENNReal.ofReal
        (trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i)))
      = ENNReal.ofReal (∑ i : Fin N,
          trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i)) :=
        (ENNReal.ofReal_sum_of_nonneg hnonneg).symm
    _ = ENNReal.ofReal ((N : ℝ) * trkR1_eta φ M X x) := by
        congr 1
        unfold trkR1_eta
        field_simp [hNne]
    _ = ENNReal.ofReal (trkR1_eta φ M X x) * (N : ℝ≥0∞) := by
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (N : ℝ))]
        have hcast : (N : ℝ≥0∞) = ENNReal.ofReal (N : ℝ) := by norm_num
        rw [hcast, mul_comm]

/-- Mapping an `L^p` field bound to a normalized `ℓ^p` bound on its averages against the
adapted mollifiers. -/
lemma trkR1_avgNorm_integrals_le_lp {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ)
    {M : ℝ} {N : ℕ} (hN : 1 ≤ N) (X : Fin N → Pos)
    {p : ℝ} (hp1 : 1 ≤ p) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ x : Pos, trkR1_eta φ M X x ≤ D)
    {F : Pos → Pos} (hF : AEStronglyMeasurable F (volume : Measure Pos)) :
    avgNorm p (fun i : Fin N => ENNReal.ofReal
      ‖∫ x : Pos, trkR1Mollify φ
          (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i) • F x‖) ≤
      ENNReal.ofReal (D ^ (1 / p)) * trkA3_lp p F := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  let g : Fin N → Pos → ℝ := fun i x =>
    trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i)
  have hg_nonneg : ∀ i x, 0 ≤ g i x := by
    intro i x
    have ha : 0 < trkR1Radius M (trkR1Ell N) N X i / 4 := by
      linarith [trkR1_radius_pos (M := M) hN X i]
    dsimp [g]
    unfold trkR1Mollify
    exact mul_nonneg (by positivity) (hφ.2.1 _)
  let G : Pos → ℝ≥0∞ := fun x => ENNReal.ofReal (‖F x‖ ^ p)
  have hG_aemeas : AEMeasurable G (volume : Measure Pos) := by
    have hnorm : AEMeasurable (fun x : Pos => ‖F x‖) (volume : Measure Pos) :=
      hF.aemeasurable.norm
    have hpow : AEMeasurable (fun x : Pos => ‖F x‖ ^ p) (volume : Measure Pos) :=
      hnorm.pow_const p
    exact hpow.ennreal_ofReal
  have hG_eq : ∀ x : Pos, ‖F x‖ₑ ^ p = G x := by
    intro x
    dsimp [G]
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (F x)) hp0.le]
    rw [← ofReal_norm]
  have hcomp_p : ∀ i : Fin N,
      (ENNReal.ofReal ‖∫ x : Pos, g i x • F x‖) ^ p ≤
        ∫⁻ x : Pos, ENNReal.ofReal (g i x) * G x := by
    intro i
    let μi : Measure Pos := (volume : Measure Pos).withDensity fun x =>
      ENNReal.ofReal (g i x)
    haveI : IsProbabilityMeasure μi := by
      simpa [μi, g] using trkR1_termMeasure_isProbability (M := M) hφ hN X i
    have hμ_ac : μi ≪ (volume : Measure Pos) :=
      withDensity_absolutelyContinuous (volume : Measure Pos) _
    have hFμ : AEStronglyMeasurable F μi := hF.mono_ac hμ_ac
    have hIntEq : (∫ x : Pos, F x ∂μi) = ∫ x : Pos, g i x • F x := by
      have hg_meas : Measurable (fun x : Pos => ENNReal.ofReal (g i x)) :=
        (trkR1_term_measurable hφ hN X i).ennreal_ofReal
      have hfin : ∀ᵐ x ∂(volume : Measure Pos),
          ENNReal.ofReal (g i x) < ⊤ :=
        Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top
      have h := integral_withDensity_eq_integral_toReal_smul
        (μ := (volume : Measure Pos)) (f := fun x => ENNReal.ofReal (g i x))
        (g := F) hg_meas hfin
      dsimp [μi]
      rw [h]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      change (ENNReal.ofReal (g i x)).toReal • F x = g i x • F x
      rw [ENNReal.toReal_ofReal (hg_nonneg i x)]
    have hlin : (∫⁻ x : Pos, ‖F x‖ₑ ^ p ∂μi) =
        ∫⁻ x : Pos, ENNReal.ofReal (g i x) * G x := by
      have hg_meas : Measurable (fun x : Pos => ENNReal.ofReal (g i x)) :=
        (trkR1_term_measurable hφ hN X i).ennreal_ofReal
      have hμ_eq : (∫⁻ x : Pos, G x ∂μi) =
          ∫⁻ x : Pos, ENNReal.ofReal (g i x) * G x := by
        dsimp [μi]
        exact lintegral_withDensity_eq_lintegral_mul₀ (μ := (volume : Measure Pos))
          hg_meas.aemeasurable hG_aemeas
      calc (∫⁻ x : Pos, ‖F x‖ₑ ^ p ∂μi)
          = ∫⁻ x : Pos, G x ∂μi := lintegral_congr fun x => hG_eq x
        _ = ∫⁻ x : Pos, ENNReal.ofReal (g i x) * G x := hμ_eq
    have hnorm_one : ENNReal.ofReal ‖∫ x : Pos, g i x • F x‖ ≤
        eLpNorm F (ENNReal.ofReal p) μi := by
      calc ENNReal.ofReal ‖∫ x : Pos, g i x • F x‖
          = ENNReal.ofReal ‖∫ x : Pos, F x ∂μi‖ := by rw [hIntEq]
        _ = ‖∫ x : Pos, F x ∂μi‖ₑ := ofReal_norm _
        _ ≤ ∫⁻ x : Pos, ‖F x‖ₑ ∂μi := eNorm_integral_le_lintegral_eNorm (μ := μi) F
        _ = eLpNorm F 1 μi := (eLpNorm_one_eq_lintegral_eNorm (μ := μi) hFμ).symm
        _ ≤ eLpNorm F (ENNReal.ofReal p) μi :=
            eLpNorm_le_eLpNorm_of_exponent_le (μ := μi)
              (ENNReal.one_le_ofReal.mpr hp1)
    have h_eLp : eLpNorm F (ENNReal.ofReal p) μi =
        (∫⁻ x : Pos, ENNReal.ofReal (g i x) * G x) ^ (1 / p) := by
      calc eLpNorm F (ENNReal.ofReal p) μi
          = (∫⁻ x : Pos, ‖F x‖ₑ ^ (ENNReal.ofReal p).toReal ∂μi) ^
              (1 / (ENNReal.ofReal p).toReal) :=
            eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := μi) (p := ENNReal.ofReal p)
              (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top hFμ
        _ = (∫⁻ x : Pos, ‖F x‖ₑ ^ p ∂μi) ^ (1 / p) := by
            rw [ENNReal.toReal_ofReal hp0.le]
        _ = (∫⁻ x : Pos, ENNReal.ofReal (g i x) * G x) ^ (1 / p) := by rw [hlin]
    have hup : ENNReal.ofReal ‖∫ x : Pos, g i x • F x‖ ≤
        (∫⁻ x : Pos, ENNReal.ofReal (g i x) * G x) ^ (1 / p) :=
      le_trans hnorm_one (le_of_eq h_eLp)
    have hpow := ENNReal.rpow_le_rpow hup hp0.le
    have hcancel : ((∫⁻ x : Pos, ENNReal.ofReal (g i x) * G x) ^ (1 / p)) ^ p =
        ∫⁻ x : Pos, ENNReal.ofReal (g i x) * G x := by
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    calc (ENNReal.ofReal ‖∫ x : Pos, g i x • F x‖) ^ p
        ≤ ((∫⁻ x : Pos, ENNReal.ofReal (g i x) * G x) ^ (1 / p)) ^ p := hpow
      _ = ∫⁻ x : Pos, ENNReal.ofReal (g i x) * G x := hcancel
  have hsum_le : (∑ i : Fin N,
        (ENNReal.ofReal ‖∫ x : Pos, g i x • F x‖) ^ p) ≤
      ∫⁻ x : Pos, (∑ i : Fin N, ENNReal.ofReal (g i x)) * G x := by
    calc (∑ i : Fin N, (ENNReal.ofReal ‖∫ x : Pos, g i x • F x‖) ^ p)
        ≤ ∑ i : Fin N, ∫⁻ x : Pos, ENNReal.ofReal (g i x) * G x :=
          Finset.sum_le_sum fun i _ => hcomp_p i
      _ = ∫⁻ x : Pos, ∑ i : Fin N, ENNReal.ofReal (g i x) * G x := by
          symm
          refine lintegral_finsetSum' Finset.univ ?_
          intro i _
          exact ((trkR1_term_measurable hφ hN X i).ennreal_ofReal.aemeasurable).mul hG_aemeas
      _ = ∫⁻ x : Pos, (∑ i : Fin N, ENNReal.ofReal (g i x)) * G x := by
          congr 1
          funext x
          rw [Finset.sum_mul]
  have havg_le : (N : ℝ≥0∞)⁻¹ * (∑ i : Fin N,
        (ENNReal.ofReal ‖∫ x : Pos, g i x • F x‖) ^ p) ≤
      ENNReal.ofReal D * (trkA3_lp p F) ^ p := by
    have hstep1 := mul_le_mul' (le_refl (N : ℝ≥0∞)⁻¹) hsum_le
    have hstep2 : (N : ℝ≥0∞)⁻¹ *
        ∫⁻ x : Pos, (∑ i : Fin N, ENNReal.ofReal (g i x)) * G x =
        ∫⁻ x : Pos, ENNReal.ofReal (trkR1_eta φ M X x) * G x := by
      calc (N : ℝ≥0∞)⁻¹ *
            ∫⁻ x : Pos, (∑ i : Fin N, ENNReal.ofReal (g i x)) * G x
          = ∫⁻ x : Pos, (N : ℝ≥0∞)⁻¹ *
              ((∑ i : Fin N, ENNReal.ofReal (g i x)) * G x) := by
            rw [lintegral_const_mul']
            exact ENNReal.inv_ne_top.mpr (by exact_mod_cast (by omega : N ≠ 0))
        _ = ∫⁻ x : Pos, ENNReal.ofReal (trkR1_eta φ M X x) * G x := by
            congr 1
            funext x
            rw [trkR1_sum_terms_eq_mul_eta hφ hN X x]
            have hNtc : ((N : ℝ≥0∞)) ≠ 0 := by
              exact_mod_cast (by omega : N ≠ 0)
            have hNtt : ((N : ℝ≥0∞)) ≠ ⊤ := ENNReal.natCast_ne_top N
            calc (N : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (trkR1_eta φ M X x) *
                  (N : ℝ≥0∞) * G x)
                = (N : ℝ≥0∞)⁻¹ * ((N : ℝ≥0∞) *
                    (ENNReal.ofReal (trkR1_eta φ M X x) * G x)) := by
                  rw [mul_comm (ENNReal.ofReal (trkR1_eta φ M X x)) (N : ℝ≥0∞),
                    mul_assoc]
              _ = ((N : ℝ≥0∞)⁻¹ * (N : ℝ≥0∞)) *
                    (ENNReal.ofReal (trkR1_eta φ M X x) * G x) := by
                  rw [mul_assoc]
              _ = ENNReal.ofReal (trkR1_eta φ M X x) * G x := by
                  rw [ENNReal.inv_mul_cancel hNtc hNtt, one_mul]
    have hstep3 : (∫⁻ x : Pos, ENNReal.ofReal (trkR1_eta φ M X x) * G x) ≤
        ∫⁻ x : Pos, ENNReal.ofReal D * G x := by
      refine lintegral_mono fun x => ?_
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hD x)) le_rfl
    have hstep4 : (∫⁻ x : Pos, ENNReal.ofReal D * G x) =
        ENNReal.ofReal D * (trkA3_lp p F) ^ p := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      unfold trkA3_lp
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    calc (N : ℝ≥0∞)⁻¹ * (∑ i : Fin N,
          (ENNReal.ofReal ‖∫ x : Pos, g i x • F x‖) ^ p)
        ≤ (N : ℝ≥0∞)⁻¹ *
            ∫⁻ x : Pos, (∑ i : Fin N, ENNReal.ofReal (g i x)) * G x := hstep1
      _ = ∫⁻ x : Pos, ENNReal.ofReal (trkR1_eta φ M X x) * G x := hstep2
      _ ≤ ∫⁻ x : Pos, ENNReal.ofReal D * G x := hstep3
      _ = ENNReal.ofReal D * (trkA3_lp p F) ^ p := hstep4
  have hroot := ENNReal.rpow_le_rpow havg_le (by positivity : 0 ≤ 1 / p)
  calc avgNorm p (fun i : Fin N => ENNReal.ofReal
        ‖∫ x : Pos, g i x • F x‖)
      = ((N : ℝ≥0∞)⁻¹ * ∑ i : Fin N,
          (ENNReal.ofReal ‖∫ x : Pos, g i x • F x‖) ^ p) ^ (1 / p) := rfl
    _ ≤ (ENNReal.ofReal D * (trkA3_lp p F) ^ p) ^ (1 / p) := hroot
    _ = (ENNReal.ofReal D) ^ (1 / p) * ((trkA3_lp p F) ^ p) ^ (1 / p) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = ENNReal.ofReal (D ^ (1 / p)) * trkA3_lp p F := by
        rw [ENNReal.ofReal_rpow_of_nonneg hD0 (by positivity)]
        congr 1
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

end VPFPChaos.Tracking.R1

end
