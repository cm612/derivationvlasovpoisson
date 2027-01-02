module

public import VPFPChaos.Tracking.RefFlowMeas
public import VPFPChaos.Tracking.Interface.A4
public import VPFPChaos.Tracking.A4.KernelBounds
public import VPFPChaos.Tracking.A4.UniformBackward

/-!
# P3 support: the boundedness half of the repaired `Backward` predicate for `RefData`

For a `RefData` datum, the canonical S2 reference flow gives an A4 flow, and the backward
test `u(s,z) = ∫ J_a(y, (Φ w s t z)_t) dW` with `G = ∇_v u` has `u` and `G` uniformly
bounded on `[0,t] × Phase` (the first branch of `eq:back`, `‖G‖ ≤ C a⁻³ (t-s)`).
Consequently the repaired `Backward` predicate reduces to the joint `C²` regularity and
the backward Kolmogorov equation, which are recorded as `trkP3_BackwardCore`.

Main declarations: `trkP3_flowA4_isFlow`, `trkP3_u_bounded`, `trkP3_grad_bounded`,
`trkP3_BackwardCore`, `trkP3_backward_of_core`, `trkP3_backward_of_RefData_core`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.P3

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.S3
open VPFPChaos.Tracking.S2
open VPFPChaos.Tracking.A4

/-- A P3 mollifier is an A4 mollifier. -/
lemma trkP3_mollifier_toA4 {φ : Pos → ℝ} (h : trkP3_Mollifier φ) : trkA4_Mollifier φ :=
  ⟨h.contDiff, h.nonneg, h.radial, h.support, h.integral⟩

/-- The components `J_a` of P3 and A4 agree. -/
lemma trkP3_Ja_eq_A4 (φ : Pos → ℝ) (a : ℝ) (y x : Pos) (jc : Fin 3) :
    trkP3_Ja φ a y x jc = trkA4_Ja φ a y x jc := by
  simp only [trkP3_Ja, trkA4_Ja, trkP3_kernelConv, trkA4_convK, trkP3_phiA, trkA4_phiA]

/-- `a = (L²/N)^{1/3}` is positive for `N ≥ 2`. -/
lemma trkP3_a_pos {N : ℕ} (hN : 2 ≤ N) : 0 < trkP3_a N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hN)
  have hL : 0 < trkP3_L N := by
    unfold trkP3_L
    apply Real.log_pos
    have hexp : (1 : ℝ) < Real.exp 1 := by
      have h := Real.exp_lt_exp.mpr (show (0 : ℝ) < 1 by norm_num)
      simpa using h
    linarith
  exact Real.rpow_pos_of_pos (div_pos (sq_pos_of_pos hL) hNpos) _

/-- The A4-style path of the canonical S2 reference flow started at time `s`. -/
@[irreducible] noncomputable def trkP3_flowA4 {T C₀ ν : ℝ} {E : ℝ → Pos → Pos}
    (hField : trkS2_FieldData T C₀ E) (hT : 0 ≤ T) (hν0 : 0 ≤ ν) :
    ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase :=
  fun s t z w r =>
    let y := trkS2_refFlow hField hT hν0 w s z
    ((y r).1, (y r).2 + trkS2_noise ν w s r)

lemma trkP3_flowA4_apply {T C₀ ν : ℝ} {E : ℝ → Pos → Pos}
    (hField : trkS2_FieldData T C₀ E) (hT : 0 ≤ T) (hν0 : 0 ≤ ν)
    (s t : ℝ) (z : Phase) (w : C(ℝ≥0, Pos)) (r : ℝ) :
    trkP3_flowA4 hField hT hν0 s t z w r =
      ((trkS2_refFlow hField hT hν0 w s z r).1,
       (trkS2_refFlow hField hT hν0 w s z r).2 + trkS2_noise ν w s r) := by
  simp only [trkP3_flowA4]

/-- The endpoint of the A4-style path is the S2 flow map. -/
lemma trkP3_flowMap_eq_refFlow {T C₀ ν : ℝ} {E : ℝ → Pos → Pos}
    (hField : trkS2_FieldData T C₀ E) (hT : 0 ≤ T) (hν0 : 0 ≤ ν)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc s T)
    (z : Phase) (w : C(ℝ≥0, Pos)) :
    trkS2_flowMap hField hT hν0 w s t z =
      ((trkS2_refFlow hField hT hν0 w s z t).1,
       (trkS2_refFlow hField hT hν0 w s z t).2 + trkS2_noise ν w s t) := by
  unfold trkS2_flowMap
  rw [dif_pos ⟨hs, ht⟩]

/-- The A4-style path solves the reference equation on `[s,t]`. -/
lemma trkP3_flowA4_isRefFrom {T C₀ ν : ℝ} {E : ℝ → Pos → Pos}
    (hField : trkS2_FieldData T C₀ E) (hT : 0 ≤ T) (hν0 : 0 ≤ ν)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (z : Phase) (w : C(ℝ≥0, Pos)) :
    trkA4_IsRefFrom ν E s t z w (trkP3_flowA4 hField hT hν0 s t z w) := by
  have hs_mem : s ∈ Icc (0 : ℝ) T := ⟨hs, hst.trans htT⟩
  have ht_mem : t ∈ Icc s T := ⟨hst, htT⟩
  have hspec := trkS2_refFlow_spec hField hT hν0 w hs_mem z
  have hRF := trkS2_isRefFrom_of_fieldSol (T := T) (ν := ν) (s := s) (t := t)
    (E := E) (p := w) (y := trkS2_refFlow hField hT hν0 w s z) hspec.1 hs ht_mem
  simp only [hspec.2.1] at hRF
  have hfun : trkP3_flowA4 hField hT hν0 s t z w =
      fun u => ((trkS2_refFlow hField hT hν0 w s z u).1,
                (trkS2_refFlow hField hT hν0 w s z u).2 + trkS2_noise ν w s u) := by
    funext u
    exact trkP3_flowA4_apply hField hT hν0 s t z w u
  rw [hfun]
  exact ⟨hRF.1, hRF.2.1, hRF.2.2.1, hRF.2.2.2.1, hRF.2.2.2.2⟩

/-- Measurability of the terminal position of the A4-style path in the noise. -/
lemma trkP3_flowA4_aemeasurable {T C₀ ν : ℝ} {E : ℝ → Pos → Pos}
    (hField : trkS2_FieldData T C₀ E) (hT : 0 < T) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (W : Measure C(ℝ≥0, Pos)) :
    ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ∀ z : Phase,
      AEMeasurable (fun w : C(ℝ≥0, Pos) => (trkP3_flowA4 hField hT.le hν0 s t z w) t) W := by
  intro s t hs hst htT z
  have hs_mem : s ∈ Icc (0 : ℝ) T := ⟨hs, hst.trans htT⟩
  have ht_mem : t ∈ Icc s T := ⟨hst, htT⟩
  have hcont := trkP3_rf_continuous_eval_s hField hT.le hν0 hν1 hs_mem ht_mem
  have hmeasEnd : Measurable (fun w : C(ℝ≥0, Pos) =>
      trkP3_rf hField hT.le hν0 w s z t) :=
    hcont.measurable.comp (measurable_id.prodMk measurable_const)
  have hnoise_meas : Measurable (fun w : C(ℝ≥0, Pos) => trkS2_noise ν w s t) := by
    unfold trkS2_noise noiseAt
    have h1 : Measurable (fun w : C(ℝ≥0, Pos) => w t.toNNReal) :=
      (continuous_eval_const t.toNNReal).measurable
    have h2 : Measurable (fun w : C(ℝ≥0, Pos) => w s.toNNReal) :=
      (continuous_eval_const s.toNNReal).measurable
    exact (measurable_const : Measurable fun _ : C(ℝ≥0, Pos) => Real.sqrt (2 * ν)).smul
      (h1.sub h2)
  have hpair : Measurable (fun w : C(ℝ≥0, Pos) =>
      ((trkP3_rf hField hT.le hν0 w s z t).1,
       (trkP3_rf hField hT.le hν0 w s z t).2 + trkS2_noise ν w s t)) :=
    ((continuous_fst.measurable.comp hmeasEnd)).prodMk
      ((continuous_snd.measurable.comp hmeasEnd).add hnoise_meas)
  have hEq : (fun w : C(ℝ≥0, Pos) => (trkP3_flowA4 hField hT.le hν0 s t z w) t) =
      fun w : C(ℝ≥0, Pos) =>
        ((trkP3_rf hField hT.le hν0 w s z t).1,
         (trkP3_rf hField hT.le hν0 w s z t).2 + trkS2_noise ν w s t) := by
    funext w
    rw [trkP3_flowA4_apply]
    simp only [trkP3_rf_eq]
  rw [hEq]
  exact hpair.aemeasurable

/-- The canonical S2 flow of a `RefData` field, in the A4 flow format. -/
lemma trkP3_flowA4_isFlow {T C₀ ν : ℝ} {E : ℝ → Pos → Pos}
    (hField : trkS2_FieldData T C₀ E) (hT : 0 < T) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (W : Measure C(ℝ≥0, Pos)) :
    trkA4_Flow ν T E W (trkP3_flowA4 hField hT.le hν0) :=
  { isRefFrom := fun s t hs hst htT z w =>
      trkP3_flowA4_isRefFrom hField hT.le hν0 hs hst htT z w
    aemeasurable := trkP3_flowA4_aemeasurable hField hT hν0 hν1 W }

/-- Continuity of `x ↦ J_a(y, x, jc)`. -/
lemma trkP3_Ja_continuous {φ : Pos → ℝ} (hφ : trkP3_Mollifier φ) {a : ℝ} (ha : 0 < a) (y : Pos) (jc : Fin 3) :
    Continuous (fun x : Pos => trkP3_Ja φ a y x jc) := by
  obtain ⟨CJ, hCJ0, hCJ⟩ := trkA4_Ja_lipschitz (trkP3_mollifier_toA4 hφ)
  have hcnn : 0 ≤ CJ * a ^ (-(3 : ℝ)) := mul_nonneg hCJ0 (Real.rpow_nonneg ha.le _)
  let L : ℝ≥0 := ⟨CJ * a ^ (-(3 : ℝ)), hcnn⟩
  have hLip : LipschitzWith L (fun x : Pos => trkP3_Ja φ a y x jc) := by
    refine LipschitzWith.of_dist_le_mul (fun x x' => ?_)
    rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs]
    have h1 : |trkP3_Ja φ a y x jc - trkP3_Ja φ a y x' jc| =
        |trkA4_Ja φ a y x jc - trkA4_Ja φ a y x' jc| := by
      rw [trkP3_Ja_eq_A4, trkP3_Ja_eq_A4]
    rw [h1]
    exact hCJ a ha y x x' jc
  exact hLip.continuous

set_option maxHeartbeats 800000 in
/-- Uniform bound of the backward test `u` on `[0,t] × Phase`. -/
lemma trkP3_u_bounded {T C₀ m κ ν C₀' : ℝ} {N : ℕ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hD : trkP3_RefData T C₀ m κ ν C₀' N fIn W E γ)
    (hField : trkS2_FieldData T C₀ E)
    (hT : 0 < T) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hN : 2 ≤ N)
    {φ : Pos → ℝ} (hφ : trkP3_Mollifier φ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (y : Pos) (jc : Fin 3) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc (0 : ℝ) t, ∀ z : Phase,
      |∫ w : C(ℝ≥0, Pos), trkP3_Ja φ (trkP3_a N) y
          (trkS2_flowMap hField hT.le hν0 w s t z).1 jc ∂W| ≤ M := by
  have hWprob : IsProbabilityMeasure W := hD.wiener.isProbabilityMeasure
  have ha : 0 < trkP3_a N := trkP3_a_pos hN
  obtain ⟨CJ, hCJ0, hJ⟩ := trkA4_Ja_bound (trkP3_mollifier_toA4 hφ)
  let M : ℝ := CJ * (trkP3_a N) ^ (-(2 : ℝ))
  have hMnn : 0 ≤ M := mul_nonneg hCJ0 (Real.rpow_nonneg ha.le _)
  refine ⟨M, hMnn, fun s hs z => ?_⟩
  have hFlow := trkP3_flowA4_isFlow hField hT hν0 hν1 W
  let Φ := trkP3_flowA4 hField hT.le hν0
  have hcontW : Continuous (fun w : C(ℝ≥0, Pos) =>
      (trkS2_flowMap hField hT.le hν0 w s t z).1) := by
    have hcont := trkP3_rf_continuous_eval_s hField hT.le hν0 hν1
      (s := s) (t := t) ⟨hs.1, hs.2.trans ht.2⟩ ⟨hs.2, ht.2⟩
    have h1 : Continuous (fun w : C(ℝ≥0, Pos) =>
        (trkP3_rf hField hT.le hν0 w s z t).1) :=
      continuous_fst.comp (hcont.comp (continuous_id.prodMk continuous_const))
    have hEq : (fun w : C(ℝ≥0, Pos) =>
        (trkS2_flowMap hField hT.le hν0 w s t z).1) =
        fun w => (trkP3_rf hField hT.le hν0 w s z t).1 := by
      funext w
      have hmap := trkP3_flowMap_eq_refFlow hField hT.le hν0
        (s := s) (t := t) ⟨hs.1, hs.2.trans ht.2⟩ ⟨hs.2, ht.2⟩ z w
      rw [hmap, trkP3_rf_eq]
    rw [hEq]
    exact h1
  have hJa : Continuous (fun x : Pos => trkP3_Ja φ (trkP3_a N) y x jc) :=
    trkP3_Ja_continuous hφ ha y jc
  have hFmeas : Measurable (fun w : C(ℝ≥0, Pos) =>
      trkP3_Ja φ (trkP3_a N) y (trkS2_flowMap hField hT.le hν0 w s t z).1 jc) :=
    hJa.measurable.comp hcontW.measurable
  have hFint : Integrable (fun w : C(ℝ≥0, Pos) =>
      trkP3_Ja φ (trkP3_a N) y (trkS2_flowMap hField hT.le hν0 w s t z).1 jc) W := by
    refine Integrable.of_bound hFmeas.aestronglyMeasurable M (Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs]
    rw [trkP3_Ja_eq_A4]
    exact hJ (trkP3_a N) ha y _ jc
  have hconst : Integrable (fun _ : C(ℝ≥0, Pos) => M) W := integrable_const M
  calc |∫ w : C(ℝ≥0, Pos), trkP3_Ja φ (trkP3_a N) y
          (trkS2_flowMap hField hT.le hν0 w s t z).1 jc ∂W|
      = ‖∫ w : C(ℝ≥0, Pos), trkP3_Ja φ (trkP3_a N) y
          (trkS2_flowMap hField hT.le hν0 w s t z).1 jc ∂W‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ w : C(ℝ≥0, Pos), ‖trkP3_Ja φ (trkP3_a N) y
          (trkS2_flowMap hField hT.le hν0 w s t z).1 jc‖ ∂W :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ : C(ℝ≥0, Pos), M ∂W := by
        refine integral_mono hFint.norm hconst fun w => ?_
        rw [Real.norm_eq_abs]
        rw [trkP3_Ja_eq_A4]
        exact hJ (trkP3_a N) ha y _ jc
    _ = M := by
        rw [integral_const, smul_eq_mul, mul_comm]
        rw [probReal_univ, mul_one]

set_option maxHeartbeats 800000 in
/-- Uniform bound of the velocity gradient `G = ∇_v u` on `[0,t] × Phase`. -/
lemma trkP3_grad_bounded {T C₀ m κ ν C₀' : ℝ} {N : ℕ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hD : trkP3_RefData T C₀ m κ ν C₀' N fIn W E γ)
    (hField : trkS2_FieldData T C₀ E)
    (hT : 0 < T) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hN : 2 ≤ N)
    {φ : Pos → ℝ} (hφ : trkP3_Mollifier φ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (y : Pos) (jc : Fin 3) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc (0 : ℝ) t, ∀ z : Phase,
      ‖gradient (fun v : Pos => ∫ w : C(ℝ≥0, Pos), trkP3_Ja φ (trkP3_a N) y
          (trkS2_flowMap hField hT.le hν0 w s t (z.1, v)).1 jc ∂W) z.2‖ ≤ M := by
  have ha : 0 < trkP3_a N := trkP3_a_pos hN
  obtain ⟨K, hK0, hK⟩ := trkA4_G_norm_le_h_uniform (trkP3_mollifier_toA4 hφ) T C₀ hT.le
  let M : ℝ := K * (trkP3_a N) ^ (-(3 : ℝ)) * t
  have hMnn : 0 ≤ M := by
    dsimp only [M]
    exact mul_nonneg (mul_nonneg hK0 (Real.rpow_nonneg ha.le _)) ht.1
  refine ⟨M, hMnn, fun s hs z => ?_⟩
  have hFlow := trkP3_flowA4_isFlow hField hT hν0 hν1 W
  let Φ := trkP3_flowA4 hField hT.le hν0
  have hA := hK ν hν0 E (hD.E_smooth.continuous.measurable) hD.field_le hD.field_lip
    W hD.wiener Φ hFlow s t hs.1 hs.2 ht.2 y jc (trkP3_a N) ha z
  have hfun : (fun v : Pos => ∫ w : C(ℝ≥0, Pos), trkP3_Ja φ (trkP3_a N) y
        (trkS2_flowMap hField hT.le hν0 w s t (z.1, v)).1 jc ∂W) =
      fun v : Pos => trkA4_u φ (trkP3_a N) W Φ s t y jc (z.1, v) := by
    funext v
    unfold trkA4_u
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    change trkP3_Ja φ (trkP3_a N) y
        (trkS2_flowMap hField hT.le hν0 w s t (z.1, v)).1 jc =
      trkA4_Ja φ (trkP3_a N) y (Φ s t (z.1, v) w t).1 jc
    rw [trkP3_Ja_eq_A4]
    have hΦt : (Φ s t (z.1, v) w) t =
        trkS2_flowMap hField hT.le hν0 w s t (z.1, v) := by
      simp only [Φ, trkP3_flowA4_apply, trkP3_flowMap_eq_refFlow hField hT.le hν0
        (s := s) (t := t) ⟨hs.1, hs.2.trans ht.2⟩ ⟨hs.2, ht.2⟩ (z.1, v) w]
    rw [hΦt]
  rw [hfun]
  have hG : trkA4_G φ (trkP3_a N) W Φ s t y jc z =
      gradient (fun v : Pos => trkA4_u φ (trkP3_a N) W Φ s t y jc (z.1, v)) z.2 := rfl
  rw [← hG]
  refine hA.trans ?_
  exact mul_le_mul_of_nonneg_left (by linarith [hs.1])
    (mul_nonneg hK0 (Real.rpow_nonneg ha.le _))

/-- The analytic core of the repaired `Backward` predicate: joint `C²` regularity on
`[0,t] × Phase` and the backward Kolmogorov equation on `Ioo 0 t`. -/
structure trkP3_BackwardCore (ν t : ℝ) (E : ℝ → Pos → Pos) (u : ℝ → Phase → ℝ) : Prop where
  /-- Joint `C²` regularity on `[0,t] × Phase`. -/
  contDiffOn : ContDiffOn ℝ 2 (fun p : ℝ × Phase => u p.1 p.2) (Icc 0 t ×ˢ univ)
  /-- Every time slice is `C³` on phase space. -/
  contDiff_z : ∀ s ∈ Icc (0 : ℝ) t, ContDiff ℝ 3 (u s)
  /-- The first three spatial derivatives have one qualitative bound on the slab. -/
  deriv_bounded_z : ∃ M : ℝ, ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
    ∀ s ∈ Icc (0 : ℝ) t, ∀ z : Phase, ‖iteratedFDeriv ℝ j (u s) z‖ ≤ M
  /-- The backward equation on `Ioo 0 t`. -/
  pde : ∀ s ∈ Ioo (0 : ℝ) t, ∀ z : Phase,
    fderiv ℝ (fun r : ℝ => u r z) s 1
      + inner ℝ z.2 (gradient (fun x => u s (x, z.2)) z.1)
      + inner ℝ (E s z.1) (gradient (fun v => u s (z.1, v)) z.2)
      + ν * Laplacian.laplacian (fun v => u s (z.1, v)) z.2 = 0
  /-- Qualitative regularity in phase (repair P9): `u s` is `C³` with derivatives of orders
  `1, 2, 3` bounded on `[0,t] × Phase` by one constant. -/
  phase_reg : ∃ K : ℝ, ∀ s ∈ Icc (0 : ℝ) t, ContDiff ℝ 3 (u s) ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ z : Phase, ‖iteratedFDeriv ℝ j (u s) z‖ ≤ K

/-- Filling the `Backward` predicate from its core and the two uniform bounds. -/
lemma trkP3_backward_of_core {ν t : ℝ} {E : ℝ → Pos → Pos} {u : ℝ → Phase → ℝ}
    {Gfun : ℝ → Phase → Pos} (hcore : trkP3_BackwardCore ν t E u)
    (hgrad : ∀ s z, Gfun s z = gradient (fun v => u s (z.1, v)) z.2)
    (hub : ∃ M : ℝ, ∀ s ∈ Icc (0 : ℝ) t, ∀ z : Phase, |u s z| ≤ M)
    (hgb : ∃ M : ℝ, ∀ s ∈ Icc (0 : ℝ) t, ∀ z : Phase, ‖Gfun s z‖ ≤ M) :
    trkP3_Backward ν t E u Gfun :=
  { contDiffOn := hcore.contDiffOn
    contDiff_z := hcore.contDiff_z
    deriv_bounded_z := hcore.deriv_bounded_z
    pde := hcore.pde
    grad_eq := hgrad
    u_bounded := hub
    grad_bounded := hgb
    phase_reg := hcore.phase_reg }

/-- P3 obligation (ii) reduced to the analytic core: joint `C²` regularity and the
backward Kolmogorov equation for the backward test `P_{s,t} J_a` of a `RefData` datum. -/
def trkP3_BackwardCore_of_RefData : Prop :=
  ∀ (T C₀ m κ ν C₀' : ℝ) (N : ℕ) (hT : 0 < T),
    3 < m → 0 < κ → 2 ≤ N →
      ∀ (φ : Pos → ℝ), trkP3_Mollifier φ →
        ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
          (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
          trkP3_RefData T C₀ m κ ν C₀' N fIn W E γ →
          ∀ (hField : trkS2_FieldData T C₀ E) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1),
          ∀ (t : ℝ), t ∈ Icc (0 : ℝ) T → ∀ (y : Pos) (jc : Fin 3),
            trkP3_BackwardCore ν t E
              (fun s z => ∫ w : C(ℝ≥0, Pos),
                trkP3_Ja φ (trkP3_a N) y
                  (trkS2_flowMap hField hT.le hν0 w s t z).1 jc ∂W)

/-- `trkP3_BackwardCore_of_RefData` implies the P3 backward obligation
`trkP3_Backward_of_RefData`. -/
theorem trkP3_backward_of_RefData_core
    (hcore : trkP3_BackwardCore_of_RefData) : trkP3_Backward_of_RefData := by
  intro T C₀ m κ ν C₀' N hT hm hκ hN φ hφ fIn W E γ hD hField hν0 hν1 t ht y jc
  have hcore' := hcore T C₀ m κ ν C₀' N hT hm hκ hN φ hφ fIn W E γ hD hField hν0 hν1 t ht y jc
  obtain ⟨Mu, _hMu_nn, hMu⟩ := trkP3_u_bounded hD hField hT hν0 hν1 hN hφ ht y jc
  obtain ⟨Mg, _hMg_nn, hMg⟩ := trkP3_grad_bounded hD hField hT hν0 hν1 hN hφ ht y jc
  refine trkP3_backward_of_core hcore' ?_ ⟨Mu, hMu⟩ ⟨Mg, hMg⟩
  intro s z
  rfl

end VPFPChaos.Tracking.P3
