module

public import VPFPChaos.Tracking.R1.Basic
public import VPFPChaos.Tracking.R1.Density
public import VPFPChaos.Tracking.R1.PN
public import VPFPChaos.Tracking.R1.SmoothY
public import VPFPChaos.Tracking.R1.FieldMap
public import VPFPChaos.Tracking.R1.Coupling
public import VPFPChaos.Tracking.R1.Force
public import VPFPChaos.Tracking.A3.TrkA3AllClosed
public import VPFPChaos.Tracking.A3.FieldMeasurable
public import VPFPChaos.Tracking.A3.KernelBasic
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Block R1: final auxiliary identities

This file collects the elementary identities and integrability facts needed to
assemble the frozen interface `trkR1Sample`: conversion of the R1 mollifier to
the A2 mollifier, the bounded-density measure inequality, the decomposition of
the adapted mollified field into the smoothing defect, the deterministic
empirical fluctuation and the uniform mollification, linearity of the integral
against one adapted mollifier, and pointwise bounds for the auxiliary fields.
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

/-- The R1 mollifier predicate implies the A2 mollifier predicate. -/
lemma trkR1_to_A2_mollifier {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ) :
    trkA2_Mollifier φ := by
  refine ⟨hφ.1.of_le le_top, hφ.2.1, hφ.2.2.2.2, ?_, hφ.2.2.1⟩
  intro x hx
  by_contra hle
  exact hx (hφ.2.2.2.1 x (lt_of_not_ge hle))

/-- The adapted empirical measure is dominated by a multiple of Lebesgue measure,
uniformly in the configuration. -/
lemma trkR1_exists_etaMeasure_density {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : ℝ}, 0 < M → ∀ {N : ℕ}, 1 ≤ N →
      ∀ (X : Fin N → Pos),
        trkR1_etaMeasure φ M X ≤ ENNReal.ofReal (C * M) • (volume : Measure Pos) := by
  obtain ⟨C, hCpos, hC⟩ := trkR1_eta_density_bound hφ
  refine ⟨C, hCpos, ?_⟩
  intro M hM N hN X
  have hle : (fun x : Pos => ENNReal.ofReal (trkR1_eta φ M X x)) ≤ᵐ[volume]
      fun _ => ENNReal.ofReal (C * M) :=
    Filter.Eventually.of_forall fun x => ENNReal.ofReal_le_ofReal (hC hM hN X x)
  calc trkR1_etaMeasure φ M X
      = (volume : Measure Pos).withDensity
          (fun x : Pos => ENNReal.ofReal (trkR1_eta φ M X x)) := rfl
    _ ≤ (volume : Measure Pos).withDensity (fun _ => ENNReal.ofReal (C * M)) :=
        withDensity_mono hle
    _ = ENNReal.ofReal (C * M) • (volume : Measure Pos) := withDensity_const _

/-- The uniform part `K * (φ_ℓ * μ_Y)` of the adapted field, written as a finite sum. -/
noncomputable def trkR1_fineField (φ : Pos → ℝ) (N : ℕ) (Y : Fin N → Pos) (x : Pos) : Pos :=
  (N : ℝ)⁻¹ • ∑ j : Fin N, trkR1ConvK φ (trkR1Ell N) (x - Y j)

/-- The adapted mollified field of `Y` splits into the smoothing defect `trkR1_H`,
the deterministic fluctuation `trkR1I`, and the uniform mollified field. -/
lemma trkR1_etaField_eq_H_add_I_add_convMeasure {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ)
    {M : ℝ} {N : ℕ} (Y : Fin N → Pos) (ρ : Measure Pos) (x : Pos) :
    trkR1_etaField φ M Y x =
      trkR1_H φ M Y x + trkR1I φ N Y ρ x +
        trkR1ConvMeasure (trkR1ConvK φ (trkR1Ell N)) ρ x := by
  have hsplit : trkR1_etaField φ M Y x =
      trkR1_H φ M Y x + trkR1_fineField φ N Y x := by
    unfold trkR1_etaField trkR1_H trkR1_fineField
    rw [Finset.sum_sub_distrib, smul_sub]
    abel
  have hfine : trkR1_fineField φ N Y x =
      trkR1I φ N Y ρ x +
        trkR1ConvMeasure (trkR1ConvK φ (trkR1Ell N)) ρ x := by
    unfold trkR1_fineField trkR1I trkR1EmpAvg
    rw [sub_add_cancel]
  rw [hsplit, hfine]
  abel

/-- Measurability of the empirical fluctuation field `trkR1I`. -/
lemma trkR1_I_aestronglyMeasurable {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ)
    {N : ℕ} (hN : 1 ≤ N) (Y : Fin N → Pos) (ρ : Measure Pos)
    (hρ : IsProbabilityMeasure ρ) :
    AEStronglyMeasurable (trkR1I φ N Y ρ) (volume : Measure Pos) := by
  haveI : IsProbabilityMeasure ρ := hρ
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hellpos : 0 < trkR1Ell N := by
    unfold trkR1Ell
    exact Real.rpow_pos_of_pos hNpos _
  have hconv : Measurable (trkR1ConvK φ (trkR1Ell N)) :=
    trkR1_convK_measurable hφ hellpos
  have hemp : Measurable (trkR1EmpAvg (trkR1ConvK φ (trkR1Ell N)) N Y) := by
    unfold trkR1EmpAvg
    refine (measurable_const : Measurable fun _ : Pos => (N : ℝ)⁻¹).smul ?_
    exact Finset.measurable_sum Finset.univ fun j _ =>
      hconv.comp (measurable_id.sub measurable_const)
  have hjoint : StronglyMeasurable
      (Function.uncurry fun x y : Pos => trkR1ConvK φ (trkR1Ell N) (x - y)) := by
    have hcontSub : Continuous fun p : Pos × Pos => p.1 - p.2 := continuous_fst.sub continuous_snd
    exact (hconv.comp hcontSub.measurable).stronglyMeasurable
  have hmem : AEStronglyMeasurable
      (fun x : Pos => trkR1ConvMeasure (trkR1ConvK φ (trkR1Ell N)) ρ x)
      (volume : Measure Pos) := by
    have hs : StronglyMeasurable
        (fun x : Pos => ∫ y : Pos, trkR1ConvK φ (trkR1Ell N) (x - y) ∂ρ) :=
      hjoint.integral_prod_right
    exact hs.aestronglyMeasurable
  exact hemp.aestronglyMeasurable.sub hmem

/-- Integrability of a bounded (on the support) field times one adapted mollifier. -/
lemma trkR1_mollify_integrable_smul {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ)
    {M : ℝ} {N : ℕ} (hN : 1 ≤ N) (X : Fin N → Pos) (i : Fin N)
    {F : Pos → Pos} (hF : AEStronglyMeasurable F (volume : Measure Pos))
    {C : ℝ} (hC : ∀ x : Pos,
      trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i) ≠ 0 →
        ‖F x‖ ≤ C) :
    Integrable (fun x : Pos =>
      trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i) • F x)
      (volume : Measure Pos) := by
  let η : Pos → ℝ := fun x =>
    trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i)
  have hηint : Integrable η (volume : Measure Pos) :=
    trkR1_eta_term_integrable hφ hN M X i
  have hdom : Integrable (fun x : Pos => max C 0 * ‖η x‖) (volume : Measure Pos) :=
    hηint.norm.const_mul (max C 0)
  have hmeas : AEStronglyMeasurable (fun x : Pos => η x • F x) (volume : Measure Pos) :=
    (trkR1_term_measurable hφ hN X i).aestronglyMeasurable.smul hF
  refine Integrable.mono' hdom hmeas (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  change |η x| * ‖F x‖ ≤ max C 0 * |η x|
  by_cases hx : η x = 0
  · rw [hx, abs_zero, mul_zero, zero_mul]
  · have hb : ‖F x‖ ≤ C := hC x hx
    have hb' : ‖F x‖ ≤ max C 0 := le_trans hb (le_max_left C 0)
    calc |η x| * ‖F x‖ ≤ |η x| * max C 0 :=
          mul_le_mul_of_nonneg_left hb' (abs_nonneg _)
      _ = max C 0 * |η x| := mul_comm _ _

/-- The integral of a constant vector against one adapted mollifier. -/
lemma trkR1_mollify_integral_const {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ)
    {M : ℝ} {N : ℕ} (hN : 1 ≤ N) (X : Fin N → Pos) (i : Fin N) (v : Pos) :
    (∫ x : Pos,
      trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i) • v) = v := by
  rw [integral_smul_const, trkR1_eta_term_integral hφ hN M X i, one_smul]

/-- Subtraction of the constant `v` inside the integral against one adapted mollifier. -/
lemma trkR1_mollify_integral_sub_const {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ)
    {M : ℝ} {N : ℕ} (hN : 1 ≤ N) (X : Fin N → Pos) (i : Fin N)
    {F : Pos → Pos}
    (hF : Integrable (fun x : Pos =>
      trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i) • F x)
      (volume : Measure Pos))
    (v : Pos) :
    (∫ x : Pos, trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i)
        • (F x - v)) =
      (∫ x : Pos, trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i)
        • F x) - v := by
  let η : Pos → ℝ := fun x =>
    trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i)
  have hintv : Integrable (fun x : Pos => η x • v) (volume : Measure Pos) :=
    (trkR1_eta_term_integrable hφ hN M X i).smul_const v
  have hsub : (fun x : Pos => η x • (F x - v)) =
      fun x : Pos => η x • F x - η x • v := by
    funext x
    rw [smul_sub]
  rw [hsub, integral_sub hF hintv, integral_smul_const,
    trkR1_eta_term_integral hφ hN M X i, one_smul]

/-- Linearity of the integral against one adapted mollifier over a finite sum. -/
lemma trkR1_mollify_integral_sum {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ)
    {M : ℝ} {N : ℕ} (hN : 1 ≤ N) (X : Fin N → Pos) (i : Fin N)
    {ι : Type*} (s : Finset ι) {G : ι → Pos → Pos}
    (hG : ∀ k ∈ s, Integrable (fun x : Pos =>
      trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i) • G k x)
      (volume : Measure Pos)) :
    (∫ x : Pos, trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i)
        • ∑ k ∈ s, G k x) =
      ∑ k ∈ s, ∫ x : Pos,
        trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i) • G k x := by
  have hpt : (fun x : Pos =>
      trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i) •
        ∑ k ∈ s, G k x) =
      fun x : Pos => ∑ k ∈ s,
        trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i) • G k x := by
    funext x
    rw [Finset.smul_sum]
  rw [hpt]
  exact integral_finsetSum s (fun k hk => hG k hk)

/-- Norm bound for the integral of a field against one adapted mollifier, using a
pointwise bound on the support of the mollifier. -/
lemma trkR1_mollify_norm_integral_le {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ)
    {M : ℝ} {N : ℕ} (hN : 1 ≤ N) (X : Fin N → Pos) (i : Fin N)
    {F : Pos → Pos} (hF : AEStronglyMeasurable F (volume : Measure Pos))
    {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ x : Pos,
      trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i) ≠ 0 →
        ‖F x‖ ≤ B) :
    ENNReal.ofReal (‖∫ x : Pos,
      trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i) • F x‖) ≤
      ENNReal.ofReal B := by
  let η : Pos → ℝ := fun x =>
    trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i)
  have hint : Integrable (fun x : Pos => η x • F x) (volume : Measure Pos) :=
    trkR1_mollify_integrable_smul hφ hN X i hF hbound
  have hηint : Integrable η (volume : Measure Pos) :=
    trkR1_eta_term_integrable hφ hN M X i
  have hnormint : Integrable (fun x : Pos => ‖η x • F x‖) (volume : Measure Pos) :=
    hint.norm
  have hηbound : Integrable (fun x : Pos => η x * B) (volume : Measure Pos) :=
    hηint.mul_const B
  have hmono : (∫ x : Pos, ‖η x • F x‖) ≤ ∫ x : Pos, η x * B := by
    refine integral_mono hnormint hηbound fun x => ?_
    rw [norm_smul, Real.norm_eq_abs]
    have hη_nonneg : 0 ≤ η x := by
      dsimp [η]
      have ha : 0 < trkR1Radius M (trkR1Ell N) N X i / 4 := by
        linarith [trkR1_radius_pos (M := M) hN X i]
      unfold trkR1Mollify
      exact mul_nonneg (by positivity) (hφ.2.1 _)
    have hηabs : |η x| = η x := abs_of_nonneg hη_nonneg
    rw [hηabs]
    by_cases hx : η x = 0
    · rw [hx, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (hbound x hx) hη_nonneg
  have hint_le : (∫ x : Pos, η x * B) = B := by
    rw [integral_mul_const, trkR1_eta_term_integral hφ hN M X i, one_mul]
  have hreal : ‖∫ x : Pos, η x • F x‖ ≤ B := by
    calc ‖∫ x : Pos, η x • F x‖
        ≤ ∫ x : Pos, ‖η x • F x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x : Pos, η x * B := hmono
      _ = B := hint_le
  exact ENNReal.ofReal_le_ofReal hreal

/-- The adapted averaged force `trkR1_G` is the integral of the adapted mollified
field against the `i`-th adapted mollifier. -/
lemma trkR1_G_eq_integral_etaField {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ)
    {M : ℝ} (hM : 0 < M) {N : ℕ} (hN : 1 ≤ N) (X : Fin N → Pos) (i : Fin N) :
    trkR1_G φ M X i =
      ∫ x : Pos,
        trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i) •
          trkR1_etaField φ M X x := by
  let η : Pos → ℝ := fun x =>
    trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i)
  obtain ⟨Ck, hCkpos, hCk⟩ := trkR1_convK_norm_bound hφ
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hellpos : 0 < trkR1Ell N := by
    unfold trkR1Ell
    exact Real.rpow_pos_of_pos hNpos _
  have hterm : ∀ j : Fin N, Integrable (fun x : Pos =>
      η x • trkR1ConvK φ (trkR1Radius M (trkR1Ell N) N X j / 4) (x - X j))
      (volume : Measure Pos) := by
    intro j
    have haj : 0 < trkR1Radius M (trkR1Ell N) N X j / 4 := by
      linarith [trkR1_radius_pos (M := M) hN X j]
    have hmeas : AEStronglyMeasurable
        (fun x : Pos => trkR1ConvK φ (trkR1Radius M (trkR1Ell N) N X j / 4) (x - X j))
        (volume : Measure Pos) :=
      ((trkR1_convK_measurable hφ haj).comp
        (measurable_id.sub measurable_const)).aestronglyMeasurable
    refine trkR1_mollify_integrable_smul hφ hN X i hmeas (C := Ck * (trkR1Radius M (trkR1Ell N) N X j / 4)⁻¹ ^ 2) ?_
    intro x _
    simpa [mul_comm] using hCk haj (x - X j)
  have hsum_int : Integrable (fun x : Pos =>
      η x • ∑ j : Fin N, trkR1ConvK φ (trkR1Radius M (trkR1Ell N) N X j / 4) (x - X j))
      (volume : Measure Pos) := by
    have hEq : (fun x : Pos =>
        η x • ∑ j : Fin N, trkR1ConvK φ (trkR1Radius M (trkR1Ell N) N X j / 4) (x - X j)) =
        fun x : Pos => ∑ j : Fin N,
          η x • trkR1ConvK φ (trkR1Radius M (trkR1Ell N) N X j / 4) (x - X j) := by
      funext x
      rw [Finset.smul_sum]
    rw [hEq]
    exact integrable_finsetSum Finset.univ (fun j _ => hterm j)
  have hpt : ∀ x : Pos, η x • trkR1_etaField φ M X x =
      (N : ℝ)⁻¹ • ∑ j : Fin N,
        η x • trkR1ConvK φ (trkR1Radius M (trkR1Ell N) N X j / 4) (x - X j) := by
    intro x
    unfold trkR1_etaField
    rw [smul_comm (η x) (N : ℝ)⁻¹, Finset.smul_sum, Finset.smul_sum]
  symm
  calc (∫ x : Pos, η x • trkR1_etaField φ M X x)
      = ∫ x : Pos, (N : ℝ)⁻¹ • ∑ j : Fin N,
          η x • trkR1ConvK φ (trkR1Radius M (trkR1Ell N) N X j / 4) (x - X j) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => hpt x)
    _ = (N : ℝ)⁻¹ • ∫ x : Pos, ∑ j : Fin N,
          η x • trkR1ConvK φ (trkR1Radius M (trkR1Ell N) N X j / 4) (x - X j) :=
        integral_smul _ _
    _ = (N : ℝ)⁻¹ • ∑ j : Fin N, ∫ x : Pos,
          η x • trkR1ConvK φ (trkR1Radius M (trkR1Ell N) N X j / 4) (x - X j) := by
        rw [integral_finsetSum _ (fun j _ => hterm j)]
    _ = trkR1_G φ M X i := rfl

/-- Uniform pointwise bound for the smoothing defect field. -/
lemma trkR1_H_norm_bound {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : ℝ}, 0 < M → ∀ {N : ℕ}, 1 ≤ N →
      ∀ (X : Fin N → Pos) (x : Pos),
        ‖trkR1_H φ M X x‖ ≤ C * ((trkR1Ell N) ^ 2)⁻¹ := by
  obtain ⟨D, hDpos, hD⟩ := trkR1_H_term_norm_bound hφ
  refine ⟨D, hDpos, ?_⟩
  intro M hM N hN X x
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold trkR1_H
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNpos)]
  calc (N : ℝ)⁻¹ * ‖∑ j : Fin N,
        (trkR1ConvK φ (trkR1Radius M (trkR1Ell N) N X j / 4) (x - X j) -
          trkR1ConvK φ (trkR1Ell N) (x - X j))‖
      ≤ (N : ℝ)⁻¹ * ∑ j : Fin N,
          ‖trkR1ConvK φ (trkR1Radius M (trkR1Ell N) N X j / 4) (x - X j) -
            trkR1ConvK φ (trkR1Ell N) (x - X j)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hNpos.le)
    _ ≤ (N : ℝ)⁻¹ * ∑ _j : Fin N, D * ((trkR1Ell N) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ => hD hM hN X j x) (inv_nonneg.mpr hNpos.le)
    _ = D * ((trkR1Ell N) ^ 2)⁻¹ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hNpos.ne']

/-- Uniform pointwise bound for the empirical fluctuation and the uniform mollified field. -/
lemma trkR1_I_norm_bound {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 1 ≤ N → ∀ (Y : Fin N → Pos) (ρ : Measure Pos),
      IsProbabilityMeasure ρ → ∀ x : Pos,
        ‖trkR1I φ N Y ρ x‖ ≤ C * ((trkR1Ell N) ^ 2)⁻¹ ∧
        ‖trkR1ConvMeasure (trkR1ConvK φ (trkR1Ell N)) ρ x‖ ≤
          C * ((trkR1Ell N) ^ 2)⁻¹ := by
  obtain ⟨Ck, hCkpos, hCk⟩ := trkR1_convK_norm_bound hφ
  refine ⟨2 * Ck, by positivity, ?_⟩
  intro N hN Y ρ hρ x
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hellpos : 0 < trkR1Ell N := by
    unfold trkR1Ell
    exact Real.rpow_pos_of_pos hNpos _
  have hbound : ∀ y : Pos,
      ‖trkR1ConvK φ (trkR1Ell N) (x - y)‖ ≤ Ck * ((trkR1Ell N) ^ 2)⁻¹ := by
    intro y
    simpa [inv_pow, mul_comm] using hCk hellpos (x - y)
  haveI : IsProbabilityMeasure ρ := hρ
  have hfine : ‖trkR1_fineField φ N Y x‖ ≤ Ck * ((trkR1Ell N) ^ 2)⁻¹ := by
    unfold trkR1_fineField
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNpos)]
    calc (N : ℝ)⁻¹ * ‖∑ j : Fin N, trkR1ConvK φ (trkR1Ell N) (x - Y j)‖
        ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, ‖trkR1ConvK φ (trkR1Ell N) (x - Y j)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hNpos.le)
      _ ≤ (N : ℝ)⁻¹ * ∑ _j : Fin N, Ck * ((trkR1Ell N) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ => hbound (Y j)) (inv_nonneg.mpr hNpos.le)
      _ = Ck * ((trkR1Ell N) ^ 2)⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hNpos.ne']
  have hconv : ‖trkR1ConvMeasure (trkR1ConvK φ (trkR1Ell N)) ρ x‖ ≤
      Ck * ((trkR1Ell N) ^ 2)⁻¹ := by
    unfold trkR1ConvMeasure
    calc ‖∫ y : Pos, trkR1ConvK φ (trkR1Ell N) (x - y) ∂ρ‖
        ≤ ∫ y : Pos, ‖trkR1ConvK φ (trkR1Ell N) (x - y)‖ ∂ρ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _y : Pos, Ck * ((trkR1Ell N) ^ 2)⁻¹ ∂ρ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall fun y => hbound y)
      _ = Ck * ((trkR1Ell N) ^ 2)⁻¹ := by
          rw [integral_const, probReal_univ, one_smul]
  have hemp_bound : ‖trkR1EmpAvg (trkR1ConvK φ (trkR1Ell N)) N Y x‖ ≤
      Ck * ((trkR1Ell N) ^ 2)⁻¹ := by
    simpa [trkR1EmpAvg, trkR1_fineField] using hfine
  have hconv_le : ‖trkR1ConvMeasure (trkR1ConvK φ (trkR1Ell N)) ρ x‖ ≤
      2 * Ck * ((trkR1Ell N) ^ 2)⁻¹ := by
    refine le_trans hconv ?_
    have hc : 0 ≤ Ck * ((trkR1Ell N) ^ 2)⁻¹ := by positivity
    nlinarith
  have hI : ‖trkR1I φ N Y ρ x‖ ≤ 2 * Ck * ((trkR1Ell N) ^ 2)⁻¹ := by
    unfold trkR1I
    calc ‖trkR1EmpAvg (trkR1ConvK φ (trkR1Ell N)) N Y x -
          trkR1ConvMeasure (trkR1ConvK φ (trkR1Ell N)) ρ x‖
        ≤ ‖trkR1EmpAvg (trkR1ConvK φ (trkR1Ell N)) N Y x‖ +
            ‖trkR1ConvMeasure (trkR1ConvK φ (trkR1Ell N)) ρ x‖ := norm_sub_le _ _
      _ ≤ Ck * ((trkR1Ell N) ^ 2)⁻¹ + Ck * ((trkR1Ell N) ^ 2)⁻¹ :=
          add_le_add hemp_bound hconv
      _ = 2 * Ck * ((trkR1Ell N) ^ 2)⁻¹ := by ring
  exact ⟨hI, hconv_le⟩

end VPFPChaos.Tracking.R1

end
