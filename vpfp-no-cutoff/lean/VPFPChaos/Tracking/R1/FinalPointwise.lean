module

public import VPFPChaos.Tracking.R1.FinalAux
public import VPFPChaos.Tracking.R1.FinalBounds

/-!
# Block R1: pointwise decomposition of the averaged force

This file bounds the difference between the averaged force `trkR1_G` and the
reference field `E` at one particle by the five natural contributions: the
Coulomb coupling difference, the smoothing defect, the empirical fluctuation,
the uniform mollification defect, and the Lipschitz averaging error.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.R1

open CoulombCutoff MeasureTheory Set Classical
open scoped NNReal ENNReal

open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.A1
open VPFPChaos.Tracking.A2
open VPFPChaos.Tracking.A3

/-- A nonvanishing adapted mollifier term is supported in the ball of radius
`a / 2` around its centre. -/
lemma trkR1_mollify_support_half {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ)
    {a : ℝ} (ha : 0 < a) {x c : Pos}
    (hne : trkR1Mollify φ a (x - c) ≠ 0) : ‖x - c‖ ≤ a / 2 := by
  rw [trkR1_mollify_eq_phiA] at hne
  exact trkA1_phiA_support (trkR1_to_A1_mollifier hφ) ha hne

/-- Uniform pointwise bound for the adapted mollified field
`trkR1_etaField`. -/
lemma trkR1_etaField_norm_bound {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : ℝ}, 0 < M → ∀ {N : ℕ}, 1 ≤ N →
      ∀ (X : Fin N → Pos) (x : Pos),
        ‖trkR1_etaField φ M X x‖ ≤ C * (1 + M) := by
  obtain ⟨Ceta, hCetapos, hCeta⟩ := trkR1_exists_etaMeasure_density hφ
  obtain ⟨Cf, hCfpos, hCf⟩ := trkA3_field_bounded
  refine ⟨Cf * (1 + Ceta), by positivity, ?_⟩
  intro M hM N hN X x
  have hMpos : 0 < Ceta * M := mul_pos hCetapos hM
  have hdens : trkR1_etaMeasure φ M X ≤
      ENNReal.ofReal (Ceta * M) • (volume : Measure Pos) := hCeta hM hN X
  haveI : IsProbabilityMeasure (trkR1_etaMeasure φ M X) :=
    trkR1_etaMeasure_isProbability hφ hN M X
  have hb := hCf (Ceta * M) hMpos (trkR1_etaMeasure φ M X) inferInstance hdens x
  have hfield : trkR1_etaField φ M X x = trkA3_field (trkR1_etaMeasure φ M X) x :=
    (trkR1_field_etaMeasure hφ hN X x).symm
  rw [hfield]
  refine le_trans hb ?_
  have h1 : 0 ≤ Cf := hCfpos.le
  have h2 : 1 + Ceta * M ≤ (1 + Ceta) * (1 + M) := by
    nlinarith [hCetapos, hM]
  have := mul_le_mul_of_nonneg_left h2 h1
  calc Cf * (1 + Ceta * M) ≤ Cf * ((1 + Ceta) * (1 + M)) := this
    _ = Cf * (1 + Ceta) * (1 + M) := by ring

/-- Continuity of a field satisfying a Lipschitz bound with a nonnegative
constant. -/
lemma trkR1_continuous_of_lipschitz {D : ℝ} (hD0 : 0 ≤ D) {E : Pos → Pos}
    (hElip : ∀ x y : Pos, ‖E x - E y‖ ≤ D * ‖x - y‖) : Continuous E := by
  rw [Metric.continuous_iff]
  intro x ε hε
  have hden : 0 < D + 1 := by linarith
  refine ⟨ε / (D + 1), by positivity, fun y hy => ?_⟩
  rw [dist_eq_norm]
  have hy' : ‖y - x‖ < ε / (D + 1) := by simpa [dist_eq_norm] using hy
  calc ‖E y - E x‖ ≤ D * ‖y - x‖ := hElip y x
    _ ≤ (D + 1) * ‖y - x‖ := by nlinarith [norm_nonneg (y - x)]
    _ < (D + 1) * (ε / (D + 1)) := by
        exact mul_lt_mul_of_pos_left hy' hden
    _ = ε := by field_simp [hden.ne']

/-- Pointwise decomposition of the averaged force error into the five
contributions used in `eq:sample`. -/
lemma trkR1_G_sub_E_norm_le_sum {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ)
    {M : ℝ} (hM : 0 < M) {D : ℝ} (hD0 : 0 ≤ D) {N : ℕ} (hN : 1 ≤ N)
    (X Y : Fin N → Pos) (E : Pos → Pos) (ρ : Measure Pos)
    (hρ : IsProbabilityMeasure ρ)
    (hElip : ∀ x y : Pos, ‖E x - E y‖ ≤ D * ‖x - y‖)
    (hEdef : ∀ x : Pos,
      ‖trkR1ConvMeasure (trkR1ConvK φ (trkR1Ell N)) ρ x - E x‖ ≤ D * trkR1Ell N)
    (i : Fin N) :
    ENNReal.ofReal ‖trkR1_G φ M X i - E (Y i)‖ ≤
      ENNReal.ofReal ‖∫ x : Pos,
        trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i) •
          (trkR1_etaField φ M X x - trkR1_etaField φ M Y x)‖
      + ENNReal.ofReal ‖∫ x : Pos,
        trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i) •
          trkR1_H φ M Y x‖
      + ENNReal.ofReal ‖∫ x : Pos,
        trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i) •
          trkR1I φ N Y ρ x‖
      + ENNReal.ofReal ‖∫ x : Pos,
        trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i) •
          (trkR1ConvMeasure (trkR1ConvK φ (trkR1Ell N)) ρ x - E x)‖
      + ENNReal.ofReal ‖∫ x : Pos,
        trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i) •
          (E x - E (Y i))‖ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hellpos : 0 < trkR1Ell N := by
    unfold trkR1Ell
    exact Real.rpow_pos_of_pos hNpos _
  have hri_pos : 0 < trkR1Radius M (trkR1Ell N) N X i :=
    trkR1_radius_pos (M := M) hN X i
  have hai_pos : 0 < trkR1Radius M (trkR1Ell N) N X i / 4 := by linarith
  obtain ⟨CFX, hCFXpos, hCFX⟩ := trkR1_etaField_norm_bound hφ
  obtain ⟨CH, hCHpos, hCH⟩ := trkR1_H_norm_bound hφ
  obtain ⟨CI, hCIpos, hCI⟩ := trkR1_I_norm_bound hφ
  obtain ⟨Ce, hCepos, hCe⟩ := trkR1_exists_etaMeasure_density hφ
  let η : Pos → ℝ := fun x =>
    trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i)
  let FX : Pos → Pos := trkR1_etaField φ M X
  let FY : Pos → Pos := trkR1_etaField φ M Y
  let HY : Pos → Pos := trkR1_H φ M Y
  let IF : Pos → Pos := trkR1I φ N Y ρ
  let KF : Pos → Pos := trkR1ConvMeasure (trkR1ConvK φ (trkR1Ell N)) ρ
  let EF : Pos → Pos := fun x => E x - E (Y i)
  have hFX_meas : AEStronglyMeasurable FX (volume : Measure Pos) := by
    have hfield : FX = fun x => trkA3_field (trkR1_etaMeasure φ M X) x := by
      funext x
      exact (trkR1_field_etaMeasure hφ hN X x).symm
    rw [hfield]
    have hMpos : 0 < Ce * M := mul_pos hCepos hM
    haveI : IsProbabilityMeasure (trkR1_etaMeasure φ M X) :=
      trkR1_etaMeasure_isProbability hφ hN M X
    exact trkA3_field_aestronglyMeasurable (trkR1_to_A2_mollifier hφ) hMpos
      (hCe (M := M) (N := N) hM hN X)
  have hFY_meas : AEStronglyMeasurable FY (volume : Measure Pos) := by
    have hfield : FY = fun x => trkA3_field (trkR1_etaMeasure φ M Y) x := by
      funext x
      exact (trkR1_field_etaMeasure hφ hN Y x).symm
    rw [hfield]
    have hMpos : 0 < Ce * M := mul_pos hCepos hM
    haveI : IsProbabilityMeasure (trkR1_etaMeasure φ M Y) :=
      trkR1_etaMeasure_isProbability hφ hN M Y
    exact trkA3_field_aestronglyMeasurable (trkR1_to_A2_mollifier hφ) hMpos
      (hCe (M := M) (N := N) hM hN Y)
  have hH_meas : AEStronglyMeasurable HY (volume : Measure Pos) :=
    (trkR1_H_measurable hφ hN Y).aestronglyMeasurable
  have hI_meas : AEStronglyMeasurable IF (volume : Measure Pos) :=
    trkR1_I_aestronglyMeasurable hφ hN Y ρ hρ
  have hK_meas : AEStronglyMeasurable KF (volume : Measure Pos) := by
    have hconv : Measurable (trkR1ConvK φ (trkR1Ell N)) :=
      trkR1_convK_measurable hφ hellpos
    have hjoint : StronglyMeasurable
        (Function.uncurry fun x y : Pos => trkR1ConvK φ (trkR1Ell N) (x - y)) := by
      have hcontSub : Continuous fun p : Pos × Pos => p.1 - p.2 :=
        continuous_fst.sub continuous_snd
      exact (hconv.comp hcontSub.measurable).stronglyMeasurable
    exact (hjoint.integral_prod_right (ν := ρ)).aestronglyMeasurable
  have hE_meas : AEStronglyMeasurable EF (volume : Measure Pos) := by
    have hEcont : Continuous E := trkR1_continuous_of_lipschitz hD0 hElip
    exact (hEcont.sub continuous_const).aestronglyMeasurable
  have hFX_bound : ∀ x : Pos, ‖FX x‖ ≤ CFX * (1 + M) := fun x => hCFX hM hN X x
  have hFY_bound : ∀ x : Pos, ‖FY x‖ ≤ CFX * (1 + M) := fun x => hCFX hM hN Y x
  have hH_bound : ∀ x : Pos, ‖HY x‖ ≤ CH * ((trkR1Ell N) ^ 2)⁻¹ := fun x => hCH hM hN Y x
  have hI_bound : ∀ x : Pos, ‖IF x‖ ≤ CI * ((trkR1Ell N) ^ 2)⁻¹ :=
    fun x => (hCI hN Y ρ hρ x).1
  have hK_bound : ∀ x : Pos, ‖KF x‖ ≤ CI * ((trkR1Ell N) ^ 2)⁻¹ :=
    fun x => (hCI hN Y ρ hρ x).2
  have hE_bound : ∀ x : Pos, η x ≠ 0 →
      ‖EF x‖ ≤ D * (trkR1Radius M (trkR1Ell N) N X i / 8 + ‖X i - Y i‖) := by
    intro x hx
    have hsupp : ‖x - X i‖ ≤ trkR1Radius M (trkR1Ell N) N X i / 8 := by
      have h := trkR1_mollify_support_half hφ hai_pos hx
      linarith
    have htri : ‖E x - E (Y i)‖ ≤ ‖E x - E (X i)‖ + ‖E (X i) - E (Y i)‖ := by
      simpa [dist_eq_norm] using dist_triangle (E x) (E (X i)) (E (Y i))
    calc ‖E x - E (Y i)‖ ≤ ‖E x - E (X i)‖ + ‖E (X i) - E (Y i)‖ := htri
      _ ≤ D * ‖x - X i‖ + D * ‖X i - Y i‖ := add_le_add (hElip _ _) (hElip _ _)
      _ ≤ D * (trkR1Radius M (trkR1Ell N) N X i / 8) + D * ‖X i - Y i‖ := by
          refine add_le_add ?_ le_rfl
          exact mul_le_mul_of_nonneg_left hsupp hD0
      _ = D * (trkR1Radius M (trkR1Ell N) N X i / 8 + ‖X i - Y i‖) := by ring
  have h0_int : Integrable (fun x : Pos => η x • (FX x - FY x)) (volume : Measure Pos) := by
    refine trkR1_mollify_integrable_smul hφ hN X i (hFX_meas.sub hFY_meas)
      (C := 2 * (CFX * (1 + M))) ?_
    intro x _
    calc ‖FX x - FY x‖ ≤ ‖FX x‖ + ‖FY x‖ := norm_sub_le _ _
      _ ≤ CFX * (1 + M) + CFX * (1 + M) := add_le_add (hFX_bound x) (hFY_bound x)
      _ = 2 * (CFX * (1 + M)) := by ring
  have h1_int : Integrable (fun x : Pos => η x • HY x) (volume : Measure Pos) :=
    trkR1_mollify_integrable_smul hφ hN X i hH_meas (C := CH * ((trkR1Ell N) ^ 2)⁻¹)
      (fun x _ => hH_bound x)
  have h2_int : Integrable (fun x : Pos => η x • IF x) (volume : Measure Pos) :=
    trkR1_mollify_integrable_smul hφ hN X i hI_meas (C := CI * ((trkR1Ell N) ^ 2)⁻¹)
      (fun x _ => hI_bound x)
  have hEm : AEStronglyMeasurable E (volume : Measure Pos) :=
    (trkR1_continuous_of_lipschitz hD0 hElip).aestronglyMeasurable
  have h3_int : Integrable (fun x : Pos => η x • (KF x - E x)) (volume : Measure Pos) :=
    trkR1_mollify_integrable_smul hφ hN X i (hK_meas.sub hEm) (C := D * trkR1Ell N)
      (fun x _ => hEdef x)
  have h4_int : Integrable (fun x : Pos => η x • EF x) (volume : Measure Pos) :=
    trkR1_mollify_integrable_smul hφ hN X i hE_meas
      (C := D * (trkR1Radius M (trkR1Ell N) N X i / 8 + ‖X i - Y i‖))
      (fun x hx => hE_bound x hx)
  have hFX_int : Integrable (fun x : Pos => η x • FX x) (volume : Measure Pos) :=
    trkR1_mollify_integrable_smul hφ hN X i hFX_meas (C := CFX * (1 + M))
      (fun x _ => hFX_bound x)
  have hpt_sum : ∀ x : Pos, FX x - E (Y i) =
      ((FX x - FY x) + HY x + IF x + (KF x - E x)) + EF x := by
    intro x
    have hFY : FY x = HY x + IF x + KF x :=
      trkR1_etaField_eq_H_add_I_add_convMeasure hφ Y ρ x
    rw [hFY]
    dsimp [EF]
    abel
  have hInt01 : Integrable (fun x : Pos =>
      η x • (FX x - FY x) + η x • HY x) (volume : Measure Pos) :=
    h0_int.add h1_int
  have hInt012 : Integrable (fun x : Pos =>
      (η x • (FX x - FY x) + η x • HY x) + η x • IF x) (volume : Measure Pos) :=
    hInt01.add h2_int
  have hInt0123 : Integrable (fun x : Pos =>
      ((η x • (FX x - FY x) + η x • HY x) + η x • IF x) +
        η x • (KF x - E x)) (volume : Measure Pos) :=
    hInt012.add h3_int
  have hηsum : ∀ x : Pos, η x • (FX x - E (Y i)) =
      ((((η x • (FX x - FY x) + η x • HY x) + η x • IF x) +
        η x • (KF x - E x)) + η x • EF x) := by
    intro x
    rw [hpt_sum x]
    simp only [smul_add, smul_sub]
  let A1 : Pos := ∫ x : Pos, η x • (FX x - FY x)
  let B1 : Pos := ∫ x : Pos, η x • HY x
  let C1 : Pos := ∫ x : Pos, η x • IF x
  let D1 : Pos := ∫ x : Pos, η x • (KF x - E x)
  let E1 : Pos := ∫ x : Pos, η x • EF x
  have hEqInt : (∫ x : Pos, η x • (FX x - E (Y i))) =
      (((A1 + B1) + C1) + D1) + E1 := by
    rw [show (fun x : Pos => η x • (FX x - E (Y i))) =
        fun x : Pos => ((((η x • (FX x - FY x) + η x • HY x) + η x • IF x) +
          η x • (KF x - E x)) + η x • EF x) from funext hηsum]
    rw [integral_add hInt0123 h4_int, integral_add hInt012 h3_int,
      integral_add hInt01 h2_int, integral_add h0_int h1_int]
  have hmain_eq : trkR1_G φ M X i - E (Y i) =
      ∫ x : Pos, η x • (FX x - E (Y i)) := by
    rw [trkR1_mollify_integral_sub_const hφ hN X i hFX_int (E (Y i)),
      trkR1_G_eq_integral_etaField hφ hM hN X i]
  have htri : ‖∫ x : Pos, η x • (FX x - E (Y i))‖ ≤
      ‖A1‖ + ‖B1‖ + ‖C1‖ + ‖D1‖ + ‖E1‖ := by
    rw [hEqInt]
    calc ‖((((A1 + B1) + C1) + D1) + E1)‖
        ≤ ‖(((A1 + B1) + C1) + D1)‖ + ‖E1‖ := norm_add_le _ _
      _ ≤ ‖((A1 + B1) + C1)‖ + ‖D1‖ + ‖E1‖ := by
          gcongr
          exact norm_add_le _ _
      _ ≤ ‖(A1 + B1)‖ + ‖C1‖ + ‖D1‖ + ‖E1‖ := by
          gcongr
          exact norm_add_le _ _
      _ ≤ ‖A1‖ + ‖B1‖ + ‖C1‖ + ‖D1‖ + ‖E1‖ := by
          gcongr
          exact norm_add_le _ _
  have hA0 : 0 ≤ ‖A1‖ := norm_nonneg _
  have hB0 : 0 ≤ ‖B1‖ := norm_nonneg _
  have hC0 : 0 ≤ ‖C1‖ := norm_nonneg _
  have hD0' : 0 ≤ ‖D1‖ := norm_nonneg _
  have hE0 : 0 ≤ ‖E1‖ := norm_nonneg _
  have hEnn : ENNReal.ofReal ‖trkR1_G φ M X i - E (Y i)‖ ≤
      ENNReal.ofReal ‖A1‖ + ENNReal.ofReal ‖B1‖ + ENNReal.ofReal ‖C1‖ +
        ENNReal.ofReal ‖D1‖ + ENNReal.ofReal ‖E1‖ := by
    calc ENNReal.ofReal ‖trkR1_G φ M X i - E (Y i)‖
        = ENNReal.ofReal ‖∫ x : Pos, η x • (FX x - E (Y i))‖ := by rw [hmain_eq]
      _ ≤ ENNReal.ofReal (‖A1‖ + ‖B1‖ + ‖C1‖ + ‖D1‖ + ‖E1‖) :=
          ENNReal.ofReal_le_ofReal htri
      _ = ENNReal.ofReal ‖A1‖ + ENNReal.ofReal ‖B1‖ + ENNReal.ofReal ‖C1‖ +
            ENNReal.ofReal ‖D1‖ + ENNReal.ofReal ‖E1‖ := by
          rw [ENNReal.ofReal_add (by positivity : 0 ≤ ‖A1‖ + ‖B1‖ + ‖C1‖ + ‖D1‖) hE0,
            ENNReal.ofReal_add (by positivity : 0 ≤ ‖A1‖ + ‖B1‖ + ‖C1‖) hD0',
            ENNReal.ofReal_add (by positivity : 0 ≤ ‖A1‖ + ‖B1‖) hC0,
            ENNReal.ofReal_add hA0 hB0]
  simpa only [η, FX, FY, HY, IF, KF, EF, A1, B1, C1, D1, E1] using hEnn

end VPFPChaos.Tracking.R1

end
