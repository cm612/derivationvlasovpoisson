module

public import VPFPChaos.Tracking.R1.Density
public import VPFPChaos.Tracking.R1.PN
public import VPFPChaos.Tracking.Interface.A3
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import VPFPChaos.Tracking.R1.FieldMapBase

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

/-- Mapping an `L^2` field bound to a normalized `ℓ^p` bound on its averages, for `1 ≤ p ≤ 2`. -/
lemma trkR1_avgNorm_integrals_le_l2 {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ)
    {M : ℝ} {N : ℕ} (hN : 1 ≤ N) (X : Fin N → Pos)
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ x : Pos, trkR1_eta φ M X x ≤ D)
    {F : Pos → Pos} (hF : AEStronglyMeasurable F (volume : Measure Pos)) :
    avgNorm p (fun i : Fin N => ENNReal.ofReal
      ‖∫ x : Pos, trkR1Mollify φ
          (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i) • F x‖) ≤
      ENNReal.ofReal (D ^ (1 / 2 : ℝ)) *
        (∫⁻ x : Pos, ENNReal.ofReal (‖F x‖ ^ 2)) ^ (1 / 2 : ℝ) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  let q : ℝ := p / 2
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hq1 : q ≤ 1 := by dsimp [q]; linarith
  have hpq : 2 * q = p := by dsimp [q]; ring
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNtc : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hNtt : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
  let g : Fin N → Pos → ℝ := fun i x =>
    trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i)
  have hg_nonneg : ∀ i x, 0 ≤ g i x := by
    intro i x
    have ha : 0 < trkR1Radius M (trkR1Ell N) N X i / 4 := by
      linarith [trkR1_radius_pos (M := M) hN X i]
    dsimp [g]
    unfold trkR1Mollify
    exact mul_nonneg (by positivity) (hφ.2.1 _)
  let A : Pos → ℝ≥0∞ := fun x => ENNReal.ofReal (‖F x‖ ^ 2)
  have hA_aemeas : AEMeasurable A (volume : Measure Pos) := by
    have hnorm : AEMeasurable (fun x : Pos => ‖F x‖) (volume : Measure Pos) :=
      hF.aemeasurable.norm
    have hpow : AEMeasurable (fun x : Pos => ‖F x‖ ^ (2 : ℕ)) (volume : Measure Pos) := by
      simpa using hnorm.pow_const (2 : ℕ)
    exact hpow.ennreal_ofReal
  have hcomp2 : ∀ i : Fin N,
      (ENNReal.ofReal ‖∫ x : Pos, g i x • F x‖) ^ (2 : ℝ) ≤
        ∫⁻ x : Pos, ENNReal.ofReal (g i x) * A x := by
    intro i
    let μi : Measure Pos := (volume : Measure Pos).withDensity fun x =>
      ENNReal.ofReal (g i x)
    haveI : IsProbabilityMeasure μi := by
      simpa [μi, g] using trkR1_termMeasure_isProbability (M := M) hφ hN X i
    have hμ_ac : μi ≪ (volume : Measure Pos) :=
      withDensity_absolutelyContinuous (volume : Measure Pos) _
    have hFμ : AEStronglyMeasurable F μi := hF.mono_ac hμ_ac
    let G2 : Pos → ENNReal := fun x => ENNReal.ofReal (‖F x‖ ^ 2)
    have hG2_aemeas : AEMeasurable G2 (volume : Measure Pos) := hA_aemeas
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
    have hlin : (∫⁻ x : Pos, ‖F x‖ₑ ^ (2 : ℝ) ∂μi) =
        ∫⁻ x : Pos, ENNReal.ofReal (g i x) * G2 x := by
      have hg_meas : Measurable (fun x : Pos => ENNReal.ofReal (g i x)) :=
        (trkR1_term_measurable hφ hN X i).ennreal_ofReal
      have hμ_eq : (∫⁻ x : Pos, G2 x ∂μi) =
          ∫⁻ x : Pos, ENNReal.ofReal (g i x) * G2 x := by
        dsimp [μi]
        exact lintegral_withDensity_eq_lintegral_mul₀ (μ := (volume : Measure Pos))
          hg_meas.aemeasurable hG2_aemeas
      have hEq : ∀ x : Pos, ‖F x‖ₑ ^ (2 : ℝ) = G2 x := by
        intro x
        dsimp [G2]
        rw [← ofReal_norm]
        rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (F x)) (by norm_num : (0 : ℝ) ≤ 2)]
        rw [Real.rpow_two]
      calc (∫⁻ x : Pos, ‖F x‖ₑ ^ (2 : ℝ) ∂μi)
          = ∫⁻ x : Pos, G2 x ∂μi := lintegral_congr fun x => hEq x
        _ = ∫⁻ x : Pos, ENNReal.ofReal (g i x) * G2 x := hμ_eq
    have hnorm_two : ENNReal.ofReal ‖∫ x : Pos, g i x • F x‖ ≤
        eLpNorm F 2 μi := by
      have hmono : eLpNorm F 1 μi ≤ eLpNorm F 2 μi :=
        eLpNorm_le_eLpNorm_of_exponent_le (μ := μi) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      calc ENNReal.ofReal ‖∫ x : Pos, g i x • F x‖
          = ENNReal.ofReal ‖∫ x : Pos, F x ∂μi‖ := by rw [hIntEq]
        _ = ‖∫ x : Pos, F x ∂μi‖ₑ := ofReal_norm _
        _ ≤ ∫⁻ x : Pos, ‖F x‖ₑ ∂μi := eNorm_integral_le_lintegral_eNorm (μ := μi) F
        _ = eLpNorm F 1 μi := (eLpNorm_one_eq_lintegral_eNorm (μ := μi) hFμ).symm
        _ ≤ eLpNorm F 2 μi := hmono
    have h_eLp2 : eLpNorm F 2 μi =
        (∫⁻ x : Pos, ENNReal.ofReal (g i x) * G2 x) ^ (1 / 2 : ℝ) := by
      have h := eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := μi) (p := (2 : ℝ≥0∞))
        (by norm_num) (by norm_num) hFμ
      have h2 : ((2 : ℝ≥0∞)).toReal = (2 : ℝ) := by norm_num
      rw [h2] at h
      have hthree : (1 / (2 : ℝ)) = (1 / 2 : ℝ) := rfl
      rw [h, hlin]
    have hle_root : ENNReal.ofReal ‖∫ x : Pos, g i x • F x‖ ≤
        (∫⁻ x : Pos, ENNReal.ofReal (g i x) * G2 x) ^ (1 / 2 : ℝ) :=
      le_trans hnorm_two (le_of_eq h_eLp2)
    have hsq := ENNReal.rpow_le_rpow hle_root (by norm_num : (0 : ℝ) ≤ 2)
    have hcancel : ((∫⁻ x : Pos, ENNReal.ofReal (g i x) * G2 x) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) =
        ∫⁻ x : Pos, ENNReal.ofReal (g i x) * G2 x := by
      rw [← ENNReal.rpow_mul]
      norm_num
    have hsq' : (ENNReal.ofReal ‖∫ x : Pos, g i x • F x‖) ^ (2 : ℝ) ≤
        ∫⁻ x : Pos, ENNReal.ofReal (g i x) * G2 x := by
      calc (ENNReal.ofReal ‖∫ x : Pos, g i x • F x‖) ^ (2 : ℝ)
          ≤ ((∫⁻ x : Pos, ENNReal.ofReal (g i x) * G2 x) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := hsq
        _ = ∫⁻ x : Pos, ENNReal.ofReal (g i x) * G2 x := hcancel
    simpa [G2, A] using hsq'
  have hsum_p : (∑ i : Fin N,
        (ENNReal.ofReal ‖∫ x : Pos, g i x • F x‖) ^ p) ≤
      (∑ i : Fin N, (∫⁻ x : Pos, ENNReal.ofReal (g i x) * A x) ^ q) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h2q : (ENNReal.ofReal ‖∫ x : Pos, g i x • F x‖) ^ p =
        ((ENNReal.ofReal ‖∫ x : Pos, g i x • F x‖) ^ (2 : ℝ)) ^ q := by
      rw [← ENNReal.rpow_mul]
      congr 1
      dsimp [q]
      ring
    rw [h2q]
    exact ENNReal.rpow_le_rpow (hcomp2 i) hq0.le
  have hsum_concave : (N : ℝ≥0∞)⁻¹ *
      (∑ i : Fin N, (∫⁻ x : Pos, ENNReal.ofReal (g i x) * A x) ^ q) ≤
      ((N : ℝ≥0∞)⁻¹ * ∑ i : Fin N,
        (∫⁻ x : Pos, ENNReal.ofReal (g i x) * A x)) ^ q := by
    have hw_sum : (∑ _i : Fin N, (N : ℝ≥0∞)⁻¹) = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, mul_comm]
      exact ENNReal.inv_mul_cancel hNtc hNtt
    let z : Fin N → ℝ≥0∞ := fun i => (∫⁻ x : Pos, ENNReal.ofReal (g i x) * A x) ^ q
    have hr1 : (1 : ℝ) ≤ 1 / q := by
      rw [le_div_iff₀ hq0]
      linarith
    have hmean := ENNReal.rpow_arith_mean_le_arith_mean_rpow
      (s := Finset.univ) (w := fun _ : Fin N => (N : ℝ≥0∞)⁻¹) (z := z)
      hw_sum hr1
    have hleft : (∑ i : Fin N, (N : ℝ≥0∞)⁻¹ * z i) =
        (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, z i := by
      rw [Finset.mul_sum]
    have hzpow : ∀ i : Fin N, (z i) ^ (1 / q) =
        ∫⁻ x : Pos, ENNReal.ofReal (g i x) * A x := by
      intro i
      dsimp [z]
      rw [← ENNReal.rpow_mul]
      have hmul : q * (1 / q) = 1 := mul_one_div_cancel hq0.ne'
      rw [hmul, ENNReal.rpow_one]
    have hright : (∑ i : Fin N, (N : ℝ≥0∞)⁻¹ * (z i) ^ (1 / q)) =
        (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N,
          ∫⁻ x : Pos, ENNReal.ofReal (g i x) * A x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hzpow i]
    have hmean' : ((N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, z i) ^ (1 / q) ≤
        (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N,
          ∫⁻ x : Pos, ENNReal.ofReal (g i x) * A x := by
      rw [← hleft, ← hright]
      exact hmean
    have hraise := ENNReal.rpow_le_rpow hmean' hq0.le
    have hcancelL : (((N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, z i) ^ (1 / q)) ^ q =
        (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, z i := by
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
    rw [hcancelL] at hraise
    simpa [z] using hraise
  have hsum_A : (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N,
        (∫⁻ x : Pos, ENNReal.ofReal (g i x) * A x) =
      ∫⁻ x : Pos, ENNReal.ofReal (trkR1_eta φ M X x) * A x := by
    have hsum_int : (∑ i : Fin N, ∫⁻ x : Pos, ENNReal.ofReal (g i x) * A x) =
        ∫⁻ x : Pos, (∑ i : Fin N, ENNReal.ofReal (g i x)) * A x := by
      rw [← lintegral_finsetSum' Finset.univ]
      · congr 1
        funext x
        rw [Finset.sum_mul]
      · intro i _
        exact ((trkR1_term_measurable hφ hN X i).ennreal_ofReal.aemeasurable).mul hA_aemeas
    calc (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N,
          (∫⁻ x : Pos, ENNReal.ofReal (g i x) * A x)
        = (N : ℝ≥0∞)⁻¹ *
            ∫⁻ x : Pos, (∑ i : Fin N, ENNReal.ofReal (g i x)) * A x := by rw [hsum_int]
      _ = ∫⁻ x : Pos, ENNReal.ofReal (trkR1_eta φ M X x) * A x := by
          rw [← lintegral_const_mul' _ _ (by exact ENNReal.inv_ne_top.mpr hNtc)]
          congr 1
          funext x
          rw [trkR1_sum_terms_eq_mul_eta hφ hN X x]
          calc (N : ℝ≥0∞)⁻¹ *
                (ENNReal.ofReal (trkR1_eta φ M X x) * (N : ℝ≥0∞) * A x)
              = (N : ℝ≥0∞)⁻¹ * ((N : ℝ≥0∞) *
                  (ENNReal.ofReal (trkR1_eta φ M X x) * A x)) := by
                  rw [mul_comm (ENNReal.ofReal (trkR1_eta φ M X x)) (N : ℝ≥0∞),
                    mul_assoc]
            _ = ((N : ℝ≥0∞)⁻¹ * (N : ℝ≥0∞)) *
                  (ENNReal.ofReal (trkR1_eta φ M X x) * A x) := by rw [mul_assoc]
            _ = ENNReal.ofReal (trkR1_eta φ M X x) * A x := by
                  rw [ENNReal.inv_mul_cancel hNtc hNtt, one_mul]
  have hbound_A : (∫⁻ x : Pos, ENNReal.ofReal (trkR1_eta φ M X x) * A x) ≤
      ENNReal.ofReal D * ∫⁻ x : Pos, A x := by
    calc (∫⁻ x : Pos, ENNReal.ofReal (trkR1_eta φ M X x) * A x)
        ≤ ∫⁻ x : Pos, ENNReal.ofReal D * A x := by
          refine lintegral_mono fun x => ?_
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hD x)) le_rfl
      _ = ENNReal.ofReal D * ∫⁻ x : Pos, A x := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hbase : (N : ℝ≥0∞)⁻¹ * (∑ i : Fin N,
        (ENNReal.ofReal ‖∫ x : Pos, g i x • F x‖) ^ p) ≤
      (ENNReal.ofReal D * ∫⁻ x : Pos, A x) ^ q := by
    have hstep1 : (N : ℝ≥0∞)⁻¹ * (∑ i : Fin N,
          (ENNReal.ofReal ‖∫ x : Pos, g i x • F x‖) ^ p) ≤
        (N : ℝ≥0∞)⁻¹ * (∑ i : Fin N,
          (∫⁻ x : Pos, ENNReal.ofReal (g i x) * A x) ^ q) :=
      mul_le_mul' le_rfl hsum_p
    have hstep2 := le_trans hstep1 hsum_concave
    have hstep3 : ((N : ℝ≥0∞)⁻¹ * ∑ i : Fin N,
          (∫⁻ x : Pos, ENNReal.ofReal (g i x) * A x)) ^ q ≤
        (ENNReal.ofReal D * ∫⁻ x : Pos, A x) ^ q := by
      rw [hsum_A]
      exact ENNReal.rpow_le_rpow hbound_A hq0.le
    exact le_trans hstep2 hstep3
  have hroot := ENNReal.rpow_le_rpow hbase (by positivity : 0 ≤ 1 / p)
  calc avgNorm p (fun i : Fin N => ENNReal.ofReal
        ‖∫ x : Pos, g i x • F x‖)
      = ((N : ℝ≥0∞)⁻¹ * ∑ i : Fin N,
          (ENNReal.ofReal ‖∫ x : Pos, g i x • F x‖) ^ p) ^ (1 / p) := rfl
    _ ≤ ((ENNReal.ofReal D * ∫⁻ x : Pos, A x) ^ q) ^ (1 / p) := hroot
    _ = (ENNReal.ofReal D * ∫⁻ x : Pos, A x) ^ (1 / 2 : ℝ) := by
        rw [← ENNReal.rpow_mul]
        congr 1
        dsimp [q]
        field_simp [hp0.ne']
    _ = (ENNReal.ofReal D) ^ (1 / 2 : ℝ) *
          (∫⁻ x : Pos, A x) ^ (1 / 2 : ℝ) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = ENNReal.ofReal (D ^ (1 / 2 : ℝ)) *
          (∫⁻ x : Pos, ENNReal.ofReal (‖F x‖ ^ 2)) ^ (1 / 2 : ℝ) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hD0 (by positivity : 0 ≤ (1 / 2 : ℝ))]

end VPFPChaos.Tracking.R1

end
