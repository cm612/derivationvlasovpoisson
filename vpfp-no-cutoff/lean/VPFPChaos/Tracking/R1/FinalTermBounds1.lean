module

public import VPFPChaos.Tracking.R1.FinalPointwise
public import VPFPChaos.Tracking.R1.FinalConsts

/-!
# Block R1: bounds for the coupling, smoothing and fluctuation terms

This file supplies the averaged `ℓ^p` bounds for the first four terms in the
pointwise decomposition: the Coulomb coupling difference (via A3 and the
coupling estimate), the smoothing defect (via the `L^2` bound of `trkR1_H`),
the empirical fluctuation `trkR1I`, and the uniform mollification defect.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.R1

open CoulombCutoff MeasureTheory Set Classical
open scoped NNReal ENNReal

open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.A3

/-- Measurability of the adapted mollified field `trkR1_etaField`. -/
lemma trkR1_etaField_aestronglyMeasurable {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ)
    {M : ℝ} (hM : 0 < M) {N : ℕ} (hN : 1 ≤ N) (X : Fin N → Pos) :
    AEStronglyMeasurable (trkR1_etaField φ M X) (volume : Measure Pos) := by
  obtain ⟨Ce, hCepos, hCe⟩ := trkR1_exists_etaMeasure_density hφ
  have hfield : trkR1_etaField φ M X =
      fun x => trkA3_field (trkR1_etaMeasure φ M X) x := by
    funext x
    exact (trkR1_field_etaMeasure hφ hN X x).symm
  rw [hfield]
  have hMpos : 0 < Ce * M := mul_pos hCepos hM
  haveI : IsProbabilityMeasure (trkR1_etaMeasure φ M X) :=
    trkR1_etaMeasure_isProbability hφ hN M X
  exact trkA3_field_aestronglyMeasurable (trkR1_to_A2_mollifier hφ) hMpos
    (hCe (M := M) (N := N) hM hN X)

/-- Measurability of the convolution of the uniform mollified kernel with a
measure. -/
lemma trkR1_convMeasure_aestronglyMeasurable {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ)
    {N : ℕ} (hN : 1 ≤ N) (ρ : Measure Pos) (hρ : IsProbabilityMeasure ρ) :
    AEStronglyMeasurable
      (trkR1ConvMeasure (trkR1ConvK φ (trkR1Ell N)) ρ) (volume : Measure Pos) := by
  haveI : IsProbabilityMeasure ρ := hρ
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hellpos : 0 < trkR1Ell N := by
    unfold trkR1Ell
    exact Real.rpow_pos_of_pos hNpos _
  have hconv : Measurable (trkR1ConvK φ (trkR1Ell N)) :=
    trkR1_convK_measurable hφ hellpos
  have hjoint : StronglyMeasurable
      (Function.uncurry fun x y : Pos => trkR1ConvK φ (trkR1Ell N) (x - y)) := by
    have hcontSub : Continuous fun p : Pos × Pos => p.1 - p.2 :=
      continuous_fst.sub continuous_snd
    exact (hconv.comp hcontSub.measurable).stronglyMeasurable
  exact (hjoint.integral_prod_right (ν := ρ)).aestronglyMeasurable

/-- Nonnegativity of `trkR1U`. -/
lemma trkR1_U_nonneg {M : ℝ} (hM : 0 < M) {N : ℕ} (hN : 1 ≤ N)
    (X : Fin N → Pos) : 0 ≤ trkR1U M (trkR1Ell N) N X := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hellpos : 0 < trkR1Ell N := by
    unfold trkR1Ell
    exact Real.rpow_pos_of_pos hNpos _
  unfold trkR1U
  refine mul_nonneg (by positivity) ?_
  refine Finset.sum_nonneg fun i _ => ?_
  exact pow_nonneg (div_nonneg (le_of_lt (trkR1_radius_pos (M := M) hN X i)) hellpos.le) 6

/-- The positive power `(1 + U(X) + U(Y))^{1/p}` dominates `1`. -/
lemma trkR1_one_le_scaledU {M : ℝ} (hM : 0 < M) {N : ℕ} (hN : 1 ≤ N)
    (X Y : Fin N → Pos) {p : ℝ} (hp : 0 < p) :
    1 ≤ (1 + trkR1U M (trkR1Ell N) N X +
      trkR1U M (trkR1Ell N) N Y) ^ (1 / p : ℝ) := by
  have hUx := trkR1_U_nonneg hM hN X
  have hUy := trkR1_U_nonneg hM hN Y
  exact Real.one_le_rpow (by linarith) (by positivity)

/-- The coupling estimate in `eq:sample`, bounded by the target quantities. -/
lemma trkR1_avgNorm_diff_term_le {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ)
    {M : ℝ} (hM : 0 < M) {p : ℝ} (hp1 : 1 < p) (hp2 : p < 3 / 2) {N : ℕ} (hN : 1 ≤ N)
    (X Y : Fin N → Pos) (ρ : Measure Pos)
    (hρ : IsProbabilityMeasure ρ) :
    avgNorm p (fun i : Fin N => ENNReal.ofReal ‖∫ x : Pos,
        trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i) •
          (trkR1_etaField φ M X x - trkR1_etaField φ M Y x)‖) ≤
        ENNReal.ofReal
          ((trkR1_pointC hφ * M) ^ (1 / p) *
            (trkR1_A3C p hp1 hp2 *
              (trkR1_measureC hφ * M) ^ (1 - 1 / p)) * 3) *
          (avgNorm p (fun i : Fin N => ENNReal.ofReal ‖X i - Y i‖) +
            ENNReal.ofReal (trkR1Ell N *
              (1 + trkR1U M (trkR1Ell N) N X +
                trkR1U M (trkR1Ell N) N Y) ^ (1 / p : ℝ))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hellpos : 0 < trkR1Ell N := by
    unfold trkR1Ell
    exact Real.rpow_pos_of_pos hNpos _
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  have hp_le2 : p ≤ 2 := by linarith
  let Ceta : ℝ := trkR1_measureC hφ
  have hCeta_pos : 0 < Ceta := trkR1_measureC_pos hφ
  have hCeta : ∀ {M : ℝ}, 0 < M → ∀ {N : ℕ}, 1 ≤ N → ∀ (X : Fin N → Pos),
      trkR1_etaMeasure φ M X ≤
        ENNReal.ofReal (Ceta * M) • (volume : Measure Pos) :=
    trkR1_measureC_spec hφ
  let Cpt : ℝ := trkR1_pointC hφ
  have hCpt_pos : 0 < Cpt := trkR1_pointC_pos hφ
  have hCpt : ∀ {M : ℝ}, 0 < M → ∀ {N : ℕ}, 1 ≤ N →
      ∀ (X : Fin N → Pos) (x : Pos), trkR1_eta φ M X x ≤ Cpt * M :=
    trkR1_pointC_spec hφ
  let CA3 : ℝ := trkR1_A3C p hp1 hp2
  have hCA3_pos : 0 < CA3 := trkR1_A3C_pos p hp1 hp2
  have hCA3 := trkR1_A3C_spec p hp1 hp2
  let Dp : ℝ := Cpt * M
  have hDp0 : 0 ≤ Dp := (mul_pos hCpt_pos hM).le
  have hD : ∀ x : Pos, trkR1_eta φ M X x ≤ Dp :=
    fun x => hCpt hM hN X x
  let Dm : ℝ := Ceta * M
  have hDmpos : 0 < Dm := mul_pos hCeta_pos hM
  have hFmeas : AEStronglyMeasurable
      (fun x : Pos => trkR1_etaField φ M X x - trkR1_etaField φ M Y x)
      (volume : Measure Pos) :=
    (trkR1_etaField_aestronglyMeasurable hφ hM hN X).sub
      (trkR1_etaField_aestronglyMeasurable hφ hM hN Y)
  have hmap := trkR1_avgNorm_integrals_le_lp (M := M) hφ hN X hp1.le (D := Dp) hDp0 hD hFmeas
  haveI : IsProbabilityMeasure (trkR1_etaMeasure φ M X) :=
    trkR1_etaMeasure_isProbability hφ hN M X
  haveI : IsProbabilityMeasure (trkR1_etaMeasure φ M Y) :=
    trkR1_etaMeasure_isProbability hφ hN M Y
  have hA3 := hCA3 Dm hDmpos (trkR1_etaMeasure φ M X) (trkR1_etaMeasure φ M Y)
    inferInstance inferInstance (hCeta (M := M) (N := N) hM hN X)
    (hCeta (M := M) (N := N) hM hN Y)
  have hfield_eq :
      (fun x : Pos => trkA3_field (trkR1_etaMeasure φ M X) x -
        trkA3_field (trkR1_etaMeasure φ M Y) x) =
      fun x : Pos => trkR1_etaField φ M X x - trkR1_etaField φ M Y x := by
    funext x
    rw [trkR1_field_etaMeasure hφ hN X x, trkR1_field_etaMeasure hφ hN Y x]
  rw [hfield_eq] at hA3
  have hcoup := trkR1_couplingCost_rpow_le (M := M) hφ hM hN X Y hp1.le hp_le2
  have hchain : avgNorm p (fun i : Fin N => ENNReal.ofReal ‖∫ x : Pos,
        trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i) •
          (trkR1_etaField φ M X x - trkR1_etaField φ M Y x)‖) ≤
      ENNReal.ofReal (Dp ^ (1 / p)) *
        (ENNReal.ofReal (CA3 * Dm ^ (1 - 1 / p)) *
          ((3 : ℝ≥0∞) *
            (avgNorm p (fun i : Fin N => ENNReal.ofReal ‖X i - Y i‖) +
              ENNReal.ofReal (trkR1Ell N *
                (1 + trkR1U M (trkR1Ell N) N X +
                  trkR1U M (trkR1Ell N) N Y) ^ (1 / p : ℝ))))) := by
    calc avgNorm p (fun i : Fin N => ENNReal.ofReal ‖∫ x : Pos,
          trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i) •
            (trkR1_etaField φ M X x - trkR1_etaField φ M Y x)‖)
        ≤ ENNReal.ofReal (Dp ^ (1 / p)) *
            trkA3_lp p (fun x : Pos => trkR1_etaField φ M X x - trkR1_etaField φ M Y x) :=
          hmap
      _ ≤ ENNReal.ofReal (Dp ^ (1 / p)) *
            (ENNReal.ofReal (CA3 * Dm ^ (1 - 1 / p)) *
              (couplingCost (fun x y : Pos => ENNReal.ofReal (‖x - y‖ ^ p))
                (trkR1_etaMeasure φ M X) (trkR1_etaMeasure φ M Y)) ^ (1 / p)) :=
          mul_le_mul' le_rfl hA3
      _ ≤ ENNReal.ofReal (Dp ^ (1 / p)) *
            (ENNReal.ofReal (CA3 * Dm ^ (1 - 1 / p)) *
              ((3 : ℝ≥0∞) *
                (avgNorm p (fun i : Fin N => ENNReal.ofReal ‖X i - Y i‖) +
                  ENNReal.ofReal (trkR1Ell N *
                    (1 + trkR1U M (trkR1Ell N) N X +
                      trkR1U M (trkR1Ell N) N Y) ^ (1 / p : ℝ))))) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl hcoup)
  let S : ℝ≥0∞ := avgNorm p (fun i : Fin N => ENNReal.ofReal ‖X i - Y i‖) +
    ENNReal.ofReal (trkR1Ell N *
      (1 + trkR1U M (trkR1Ell N) N X +
        trkR1U M (trkR1Ell N) N Y) ^ (1 / p : ℝ))
  let K : ℝ := Dp ^ (1 / p) * (CA3 * Dm ^ (1 - 1 / p)) * 3
  have hKD_nonneg : 0 ≤ Dp ^ (1 / p) := Real.rpow_nonneg hDp0 _
  have hK1_nonneg : 0 ≤ CA3 * Dm ^ (1 - 1 / p) :=
    mul_nonneg hCA3_pos.le (Real.rpow_nonneg hDmpos.le _)
  have hK_nonneg : 0 ≤ K := by dsimp [K]; positivity
  have hconst : ENNReal.ofReal (Dp ^ (1 / p)) *
      (ENNReal.ofReal (CA3 * Dm ^ (1 - 1 / p)) *
        ((3 : ℝ≥0∞) * S)) =
      ENNReal.ofReal K * S := by
    have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
    rw [h3]
    have hb : ENNReal.ofReal (CA3 * Dm ^ (1 - 1 / p)) * ENNReal.ofReal 3 =
        ENNReal.ofReal (CA3 * Dm ^ (1 - 1 / p) * 3) :=
      (ENNReal.ofReal_mul hK1_nonneg).symm
    have ha : ENNReal.ofReal (Dp ^ (1 / p)) *
        ENNReal.ofReal (CA3 * Dm ^ (1 - 1 / p) * 3) = ENNReal.ofReal K := by
      rw [← ENNReal.ofReal_mul hKD_nonneg]
      dsimp [K]
      ring
    calc ENNReal.ofReal (Dp ^ (1 / p)) *
          (ENNReal.ofReal (CA3 * Dm ^ (1 - 1 / p)) * (ENNReal.ofReal 3 * S))
        = ENNReal.ofReal (Dp ^ (1 / p)) *
            ((ENNReal.ofReal (CA3 * Dm ^ (1 - 1 / p)) * ENNReal.ofReal 3) * S) := by
            rw [← mul_assoc (ENNReal.ofReal (CA3 * Dm ^ (1 - 1 / p)))
              (ENNReal.ofReal 3) S]
      _ = ENNReal.ofReal (Dp ^ (1 / p)) *
            (ENNReal.ofReal (CA3 * Dm ^ (1 - 1 / p) * 3) * S) := by rw [hb]
      _ = (ENNReal.ofReal (Dp ^ (1 / p)) *
            ENNReal.ofReal (CA3 * Dm ^ (1 - 1 / p) * 3)) * S := by
            rw [← mul_assoc (ENNReal.ofReal (Dp ^ (1 / p)))
              (ENNReal.ofReal (CA3 * Dm ^ (1 - 1 / p) * 3)) S]
      _ = ENNReal.ofReal K * S := by rw [ha]
  exact le_trans hchain (le_of_eq hconst)

/-- Normalized `ℓ^p` bound for the smoothing defect term. -/
lemma trkR1_avgNorm_H_term_le {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ)
    {M : ℝ} (hM : 0 < M) {p : ℝ} (hp1 : 1 < p) (hp2 : p < 3 / 2) {N : ℕ} (hN : 1 ≤ N)
    (X Y : Fin N → Pos) :
    avgNorm p (fun i : Fin N => ENNReal.ofReal ‖∫ x : Pos,
        trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i) •
          trkR1_H φ M Y x‖) ≤
        ENNReal.ofReal
          ((trkR1_pointC hφ * M) ^ (1 / 2 : ℝ) *
            (trkR1_HC hφ * M) ^ (1 / 2 : ℝ)) *
          ENNReal.ofReal (trkR1Ell N *
            (1 + trkR1U M (trkR1Ell N) N X +
              trkR1U M (trkR1Ell N) N Y) ^ (1 / p : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hellpos : 0 < trkR1Ell N := by
    unfold trkR1Ell
    exact Real.rpow_pos_of_pos hNpos _
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  have hp_le2 : p ≤ 2 := by linarith
  let Cpt : ℝ := trkR1_pointC hφ
  have hCpt_pos : 0 < Cpt := trkR1_pointC_pos hφ
  have hCpt : ∀ {M : ℝ}, 0 < M → ∀ {N : ℕ}, 1 ≤ N →
      ∀ (X : Fin N → Pos) (x : Pos), trkR1_eta φ M X x ≤ Cpt * M :=
    trkR1_pointC_spec hφ
  let CH : ℝ := trkR1_HC hφ
  have hCH_pos : 0 < CH := trkR1_HC_pos hφ
  have hCH : ∀ {M : ℝ}, 0 < M → ∀ {N : ℕ}, 1 ≤ N → ∀ (X : Fin N → Pos),
      (∫⁻ x : Pos, ENNReal.ofReal (‖trkR1_H φ M X x‖ ^ 2)) ≤
        ENNReal.ofReal (CH * M * (trkR1Ell N) ^ 2 *
          trkR1U M (trkR1Ell N) N X) :=
    trkR1_HC_spec hφ
  let D : ℝ := Cpt * M
  have hDpos : 0 < D := mul_pos hCpt_pos hM
  have hD0 : 0 ≤ D := hDpos.le
  have hD : ∀ x : Pos, trkR1_eta φ M X x ≤ D :=
    fun x => hCpt hM hN X x
  have hHmeas : AEStronglyMeasurable (trkR1_H φ M Y) (volume : Measure Pos) :=
    (trkR1_H_measurable hφ hN Y).aestronglyMeasurable
  have hmap := trkR1_avgNorm_integrals_le_l2 (M := M) hφ hN X hp1.le hp_le2
    (D := D) hD0 hD hHmeas
  have hL2 := hCH hM hN Y
  have hbase_nonneg : 0 ≤ CH * M * (trkR1Ell N) ^ 2 *
      trkR1U M (trkR1Ell N) N Y := by
    have hUy := trkR1_U_nonneg hM hN Y
    positivity
  have hroot : (∫⁻ x : Pos, ENNReal.ofReal (‖trkR1_H φ M Y x‖ ^ 2)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal ((CH * M * (trkR1Ell N) ^ 2 *
        trkR1U M (trkR1Ell N) N Y) ^ (1 / 2 : ℝ)) := by
    have hof : ENNReal.ofReal ((CH * M * (trkR1Ell N) ^ 2 *
        trkR1U M (trkR1Ell N) N Y) ^ (1 / 2 : ℝ)) =
        (ENNReal.ofReal (CH * M * (trkR1Ell N) ^ 2 *
          trkR1U M (trkR1Ell N) N Y)) ^ (1 / 2 : ℝ) :=
      (ENNReal.ofReal_rpow_of_nonneg hbase_nonneg (by norm_num)).symm
    rw [hof]
    exact ENNReal.rpow_le_rpow hL2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hUx := trkR1_U_nonneg hM hN X
  have hUy := trkR1_U_nonneg hM hN Y
  have hsum_ge_one : 1 ≤ 1 + trkR1U M (trkR1Ell N) N X +
      trkR1U M (trkR1Ell N) N Y := by linarith
  have hsum_nonneg : 0 ≤ 1 + trkR1U M (trkR1Ell N) N X +
      trkR1U M (trkR1Ell N) N Y := by linarith
  have hhalf_le : (1 / 2 : ℝ) ≤ 1 / p := by
    have hp_pos : 0 < p := hp0
    rw [div_le_div_iff₀ (by norm_num) hp_pos]
    linarith
  have hUy_le_sum : trkR1U M (trkR1Ell N) N Y ≤
      1 + trkR1U M (trkR1Ell N) N X + trkR1U M (trkR1Ell N) N Y := by linarith
  have hUy_root_le : (trkR1U M (trkR1Ell N) N Y) ^ (1 / 2 : ℝ) ≤
      (1 + trkR1U M (trkR1Ell N) N X +
        trkR1U M (trkR1Ell N) N Y) ^ (1 / p : ℝ) := by
    calc (trkR1U M (trkR1Ell N) N Y) ^ (1 / 2 : ℝ)
        ≤ (1 + trkR1U M (trkR1Ell N) N X +
            trkR1U M (trkR1Ell N) N Y) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow hUy hUy_le_sum (by norm_num)
      _ ≤ (1 + trkR1U M (trkR1Ell N) N X +
            trkR1U M (trkR1Ell N) N Y) ^ (1 / p : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hsum_ge_one hhalf_le
  have hCHM_nonneg : 0 ≤ CH * M := mul_nonneg hCH_pos.le hM.le
  have hell_sq_root : ((trkR1Ell N) ^ 2 : ℝ) ^ (1 / 2 : ℝ) = trkR1Ell N := by
    have hbase : ((trkR1Ell N) ^ 2 : ℝ) = (trkR1Ell N) ^ (2 : ℝ) :=
      (Real.rpow_natCast (trkR1Ell N) 2).symm
    rw [hbase]
    calc ((trkR1Ell N) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
        = (trkR1Ell N) ^ ((2 : ℝ) * (1 / 2 : ℝ)) :=
          (Real.rpow_mul hellpos.le 2 (1 / 2 : ℝ)).symm
      _ = trkR1Ell N := by norm_num
  have hreal : (CH * M * (trkR1Ell N) ^ 2 *
      trkR1U M (trkR1Ell N) N Y) ^ (1 / 2 : ℝ) ≤
      (CH * M) ^ (1 / 2 : ℝ) * (trkR1Ell N *
        (1 + trkR1U M (trkR1Ell N) N X +
          trkR1U M (trkR1Ell N) N Y) ^ (1 / p : ℝ)) := by
    have hprod : CH * M * (trkR1Ell N) ^ 2 * trkR1U M (trkR1Ell N) N Y =
        (CH * M) * ((trkR1Ell N) ^ 2) * trkR1U M (trkR1Ell N) N Y := by ring
    rw [hprod]
    rw [Real.mul_rpow (mul_nonneg hCHM_nonneg (sq_nonneg _)) hUy]
    rw [Real.mul_rpow hCHM_nonneg (sq_nonneg _)]
    rw [hell_sq_root]
    calc (CH * M) ^ (1 / 2 : ℝ) * trkR1Ell N *
          (trkR1U M (trkR1Ell N) N Y) ^ (1 / 2 : ℝ)
        = (CH * M) ^ (1 / 2 : ℝ) *
            (trkR1Ell N * (trkR1U M (trkR1Ell N) N Y) ^ (1 / 2 : ℝ)) := by ring
      _ ≤ (CH * M) ^ (1 / 2 : ℝ) *
            (trkR1Ell N *
              (1 + trkR1U M (trkR1Ell N) N X +
                trkR1U M (trkR1Ell N) N Y) ^ (1 / p : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hCHM_nonneg _)
          exact mul_le_mul_of_nonneg_left hUy_root_le hellpos.le
  let K : ℝ := D ^ (1 / 2 : ℝ) * (CH * M) ^ (1 / 2 : ℝ)
  have hK_nonneg : 0 ≤ K := by
    dsimp [K]
    exact mul_nonneg (Real.rpow_nonneg hD0 _) (Real.rpow_nonneg hCHM_nonneg _)
  have hroot2 : ENNReal.ofReal
      ((CH * M * (trkR1Ell N) ^ 2 * trkR1U M (trkR1Ell N) N Y) ^ (1 / 2 : ℝ)) ≤
      ENNReal.ofReal ((CH * M) ^ (1 / 2 : ℝ)) *
        ENNReal.ofReal (trkR1Ell N *
          (1 + trkR1U M (trkR1Ell N) N X +
            trkR1U M (trkR1Ell N) N Y) ^ (1 / p : ℝ)) := by
    calc ENNReal.ofReal
          ((CH * M * (trkR1Ell N) ^ 2 * trkR1U M (trkR1Ell N) N Y) ^ (1 / 2 : ℝ))
        ≤ ENNReal.ofReal ((CH * M) ^ (1 / 2 : ℝ) *
            (trkR1Ell N * (1 + trkR1U M (trkR1Ell N) N X +
              trkR1U M (trkR1Ell N) N Y) ^ (1 / p : ℝ))) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal ((CH * M) ^ (1 / 2 : ℝ)) *
            ENNReal.ofReal (trkR1Ell N *
              (1 + trkR1U M (trkR1Ell N) N X +
                trkR1U M (trkR1Ell N) N Y) ^ (1 / p : ℝ)) :=
          ENNReal.ofReal_mul (Real.rpow_nonneg hCHM_nonneg _)
  calc avgNorm p (fun i : Fin N => ENNReal.ofReal ‖∫ x : Pos,
        trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i) •
          trkR1_H φ M Y x‖)
      ≤ ENNReal.ofReal (D ^ (1 / 2 : ℝ)) *
          (∫⁻ x : Pos, ENNReal.ofReal (‖trkR1_H φ M Y x‖ ^ 2)) ^ (1 / 2 : ℝ) := hmap
    _ ≤ ENNReal.ofReal (D ^ (1 / 2 : ℝ)) *
          ENNReal.ofReal ((CH * M * (trkR1Ell N) ^ 2 *
            trkR1U M (trkR1Ell N) N Y) ^ (1 / 2 : ℝ)) :=
        mul_le_mul' le_rfl hroot
    _ ≤ ENNReal.ofReal (D ^ (1 / 2 : ℝ)) *
          (ENNReal.ofReal ((CH * M) ^ (1 / 2 : ℝ)) *
            ENNReal.ofReal (trkR1Ell N *
              (1 + trkR1U M (trkR1Ell N) N X +
                trkR1U M (trkR1Ell N) N Y) ^ (1 / p : ℝ))) :=
        mul_le_mul' le_rfl hroot2
    _ = ENNReal.ofReal K *
          ENNReal.ofReal (trkR1Ell N *
            (1 + trkR1U M (trkR1Ell N) N X +
              trkR1U M (trkR1Ell N) N Y) ^ (1 / p : ℝ)) := by
        rw [← mul_assoc]
        congr 1
        dsimp [K]
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg hD0 _)]

/-- Normalized `ℓ^p` bound for the empirical fluctuation term. -/
lemma trkR1_avgNorm_I_term_le {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ)
    {M : ℝ} (hM : 0 < M) {p : ℝ} (hp1 : 1 < p) (hp2 : p < 3 / 2) {N : ℕ} (hN : 1 ≤ N)
    (X Y : Fin N → Pos) (ρ : Measure Pos) (hρ : IsProbabilityMeasure ρ) :
    avgNorm p (fun i : Fin N => ENNReal.ofReal ‖∫ x : Pos,
        trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i) •
          trkR1I φ N Y ρ x‖) ≤
        ENNReal.ofReal ((trkR1_pointC hφ * M) ^ (1 / 2 : ℝ)) *
          trkR1L2Norm (trkR1I φ N Y ρ) := by
  have hp_le2 : p ≤ 2 := by linarith
  let Cpt : ℝ := trkR1_pointC hφ
  have hCpt_pos : 0 < Cpt := trkR1_pointC_pos hφ
  have hCpt : ∀ {M : ℝ}, 0 < M → ∀ {N : ℕ}, 1 ≤ N →
      ∀ (X : Fin N → Pos) (x : Pos), trkR1_eta φ M X x ≤ Cpt * M :=
    trkR1_pointC_spec hφ
  let D : ℝ := Cpt * M
  have hDpos : 0 < D := mul_pos hCpt_pos hM
  have hD0 : 0 ≤ D := hDpos.le
  have hD : ∀ x : Pos, trkR1_eta φ M X x ≤ D :=
    fun x => hCpt hM hN X x
  have hImeas : AEStronglyMeasurable (trkR1I φ N Y ρ) (volume : Measure Pos) :=
    trkR1_I_aestronglyMeasurable hφ hN Y ρ hρ
  have hmap := trkR1_avgNorm_integrals_le_l2 (M := M) hφ hN X hp1.le hp_le2
    (D := D) hD0 hD hImeas
  simpa [trkR1L2Norm, D, Cpt] using hmap
end VPFPChaos.Tracking.R1

end
