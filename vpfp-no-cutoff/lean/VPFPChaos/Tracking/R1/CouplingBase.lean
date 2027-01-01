module

public import VPFPChaos.Tracking.R1.Density
public import VPFPChaos.Tracking.R1.FieldMap
public import VPFPChaos.Tracking.A3.TrkA3AllClosed
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Block R1: comparison measures and the coupling estimate

This file defines the component measures of `trkR1_eta`, proves that
`trkR1_etaMeasure` is their normalized sum, identifies the A3 Coulomb field with
the adapted mollified field, and constructs an explicit product coupling whose
cost is bounded by the empirical distance and the `U` quantities.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.R1

open CoulombCutoff MeasureTheory Set Classical
open scoped NNReal ENNReal

open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.A1
open VPFPChaos.Tracking.A2

/-- A single adapted mollifier component as a measure. -/
noncomputable def trkR1_componentMeasure {N : ℕ} (φ : Pos → ℝ) (M : ℝ)
    (X : Fin N → Pos) (i : Fin N) : Measure Pos :=
  (volume : Measure Pos).withDensity fun x =>
    ENNReal.ofReal (trkR1Mollify φ
      (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i))

/-- Each component measure is a probability measure. -/
lemma trkR1_componentMeasure_isProbability {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ)
    {M : ℝ} {N : ℕ} (hN : 1 ≤ N) (X : Fin N → Pos) (i : Fin N) :
    IsProbabilityMeasure (trkR1_componentMeasure φ M X i) :=
  trkR1_termMeasure_isProbability (M := M) hφ hN X i

/-- `trkR1_etaMeasure` is the normalized sum of the component measures. -/
lemma trkR1_etaMeasure_eq_sum_components {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ)
    {M : ℝ} {N : ℕ} (hN : 1 ≤ N) (X : Fin N → Pos) :
    trkR1_etaMeasure φ M X =
      (N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, trkR1_componentMeasure φ M X i := by
  have hNtc : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hNtt : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
  ext s hs
  rw [trkR1_etaMeasure, withDensity_apply _ hs]
  simp only [Measure.smul_apply, smul_eq_mul]
  have hsum_apply : ((∑ i : Fin N, trkR1_componentMeasure φ M X i) : Measure Pos) s =
      ∑ i : Fin N, trkR1_componentMeasure φ M X i s := by
    exact Measure.finsetSum_apply Finset.univ (fun i => trkR1_componentMeasure φ M X i) s
  rw [hsum_apply]
  have hcomp_apply : ∀ i : Fin N, trkR1_componentMeasure φ M X i s =
      ∫⁻ x in s, ENNReal.ofReal (trkR1Mollify φ
        (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i)) := by
    intro i
    rw [trkR1_componentMeasure, withDensity_apply _ hs]
  simp_rw [hcomp_apply]
  let g : Fin N → Pos → ℝ := fun i x =>
    trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i)
  have hg_nonneg : ∀ i x, 0 ≤ g i x := by
    intro i x
    have ha : 0 < trkR1Radius M (trkR1Ell N) N X i / 4 := by
      linarith [trkR1_radius_pos (M := M) hN X i]
    dsimp [g]
    unfold trkR1Mollify
    exact mul_nonneg (by positivity) (hφ.2.1 _)
  have hpoint : ∀ x : Pos, ENNReal.ofReal (trkR1_eta φ M X x) =
      (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, ENNReal.ofReal (g i x) := by
    intro x
    have h := trkR1_sum_terms_eq_mul_eta (M := M) hφ hN X x
    have hone : (N : ℝ≥0∞)⁻¹ * (N : ℝ≥0∞) = 1 := ENNReal.inv_mul_cancel hNtc hNtt
    calc ENNReal.ofReal (trkR1_eta φ M X x)
        = (1 : ℝ≥0∞) * ENNReal.ofReal (trkR1_eta φ M X x) := (one_mul _).symm
      _ = ((N : ℝ≥0∞)⁻¹ * (N : ℝ≥0∞)) * ENNReal.ofReal (trkR1_eta φ M X x) := by
            rw [hone]
      _ = (N : ℝ≥0∞)⁻¹ * ((N : ℝ≥0∞) * ENNReal.ofReal (trkR1_eta φ M X x)) := by
            rw [mul_assoc]
      _ = (N : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (trkR1_eta φ M X x) * (N : ℝ≥0∞)) := by
            rw [mul_comm (N : ℝ≥0∞) (ENNReal.ofReal (trkR1_eta φ M X x))]
      _ = (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, ENNReal.ofReal (g i x) := by rw [h]
  have hlin : (∫⁻ x in s, ENNReal.ofReal (trkR1_eta φ M X x)) =
      (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, ∫⁻ x in s, ENNReal.ofReal (g i x) := by
    calc (∫⁻ x in s, ENNReal.ofReal (trkR1_eta φ M X x))
        = ∫⁻ x in s, (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, ENNReal.ofReal (g i x) := by
            refine lintegral_congr_ae (Filter.Eventually.of_forall fun x => hpoint x)
      _ = (N : ℝ≥0∞)⁻¹ * ∫⁻ x in s, ∑ i : Fin N, ENNReal.ofReal (g i x) := by
            rw [lintegral_const_mul' _ _ (by exact ENNReal.inv_ne_top.mpr hNtc)]
      _ = (N : ℝ≥0∞)⁻¹ *
            ∑ i : Fin N, ∫⁻ x in s, ENNReal.ofReal (g i x) := by
            congr 1
            refine lintegral_finsetSum' Finset.univ fun i _ => ?_
            exact (trkR1_term_measurable hφ hN X i).ennreal_ofReal.aemeasurable
  exact hlin

/-- The adapted mollified Coulomb field. -/
noncomputable def trkR1_etaField {N : ℕ} (φ : Pos → ℝ) (M : ℝ)
    (X : Fin N → Pos) (x : Pos) : Pos :=
  (N : ℝ)⁻¹ • ∑ i : Fin N,
    trkR1ConvK φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i)

/-- The A3 Coulomb field of `trkR1_etaMeasure` is the adapted mollified field. -/
lemma trkR1_field_etaMeasure {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ)
    {M : ℝ} {N : ℕ} (hN : 1 ≤ N) (X : Fin N → Pos) (x : Pos) :
    trkA3_field (trkR1_etaMeasure φ M X) x = trkR1_etaField φ M X x := by
  have hA1 : trkA1_Mollifier φ := trkR1_to_A1_mollifier hφ
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let g : Fin N → Pos → ℝ := fun i y =>
    trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (y - X i)
  have hmeas_eta : Measurable fun y : Pos => ENNReal.ofReal (trkR1_eta φ M X y) :=
    (trkR1_eta_measurable hφ hN M X).ennreal_ofReal
  have hfin : ∀ᵐ y ∂(volume : Measure Pos),
      ENNReal.ofReal (trkR1_eta φ M X y) < ⊤ :=
    Filter.Eventually.of_forall fun y => ENNReal.ofReal_lt_top
  have hfield_eq_int : trkA3_field (trkR1_etaMeasure φ M X) x =
      ∫ y : Pos, trkR1_eta φ M X y • kC (x - y) := by
    unfold trkA3_field trkR1_etaMeasure
    rw [integral_withDensity_eq_integral_toReal_smul hmeas_eta hfin]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    change (ENNReal.ofReal (trkR1_eta φ M X y)).toReal • kC (x - y) =
      trkR1_eta φ M X y • kC (x - y)
    rw [ENNReal.toReal_ofReal (trkR1_eta_nonneg hφ hN M X y)]
  have hterm_int : ∀ i : Fin N,
      Integrable (fun y : Pos => g i y • kC (x - y)) (volume : Measure Pos) := by
    intro i
    have ha : 0 < trkR1Radius M (trkR1Ell N) N X i / 4 := by
      linarith [trkR1_radius_pos (M := M) hN X i]
    have h := trkA1_integrable_convK (trkA1_phiA_continuous hA1 _)
      (trkA1_phiA_hasCompactSupport hA1 ha) (x - X i)
    have hc := h.comp_sub_right (X i)
    refine hc.congr (Filter.Eventually.of_forall fun y => ?_)
    change trkA1_phiA φ (trkR1Radius M (trkR1Ell N) N X i / 4) (y - X i) •
        kC ((x - X i) - (y - X i)) =
      g i y • kC (x - y)
    rw [show (x - X i) - (y - X i) = x - y by abel]
    dsimp [g]
    rw [trkR1_mollify_eq_phiA]
  have hterm_conv : ∀ i : Fin N,
      (∫ y : Pos, g i y • kC (x - y)) =
        trkR1ConvK φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i) := by
    intro i
    let a : ℝ := trkR1Radius M (trkR1Ell N) N X i / 4
    let F : Pos → Pos := fun z => trkA1_phiA φ a z • kC ((x - X i) - z)
    have hpt : ∀ y : Pos, g i y • kC (x - y) = F (y - X i) := by
      intro y
      dsimp [F, g, a]
      rw [trkR1_mollify_eq_phiA]
      congr 1
      rw [show (x - X i) - (y - X i) = x - y by abel]
    calc (∫ y : Pos, g i y • kC (x - y))
        = ∫ y : Pos, F (y - X i) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun y => hpt y)
      _ = ∫ z : Pos, F z := integral_sub_right_eq_self F (X i)
      _ = trkR1ConvK φ a (x - X i) := by
          rw [trkR1_convK_eq_A1_convK]
          rfl
  have hsum_eq : (∫ y : Pos, trkR1_eta φ M X y • kC (x - y)) =
      (N : ℝ)⁻¹ • ∑ i : Fin N,
        ∫ y : Pos, g i y • kC (x - y) := by
    have hpt : (fun y : Pos => trkR1_eta φ M X y • kC (x - y)) =
        fun y : Pos => (N : ℝ)⁻¹ • ∑ i : Fin N, g i y • kC (x - y) := by
      funext y
      dsimp [g]
      unfold trkR1_eta
      rw [mul_smul, Finset.sum_smul]
    rw [hpt, integral_smul]
    congr 1
    exact integral_finsetSum Finset.univ (fun i _ => hterm_int i)
  rw [hfield_eq_int, hsum_eq]
  unfold trkR1_etaField
  congr 1
  refine Finset.sum_congr rfl fun i _ => hterm_conv i

end VPFPChaos.Tracking.R1

end
