module

public import VPFPChaos.Tracking.A2.RieszIdent
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# A2: integration by parts for the second Riesz operator

For a compactly supported `C¹` vector field `Q`, the frozen operator `trkA2_DKQ`
equals the convolution of the mollified Coulomb field `K_a = K * φ_a` with the
coordinate divergence of `Q`.  This is the first component of the `L²` bound of
block A2 (no Fourier transform).
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A2

open CoulombCutoff MeasureTheory Set Metric
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- Basis expansion of a vector in `ℝ³`. -/
lemma trkA2_basis_sum (v : Pos) :
    (∑ j : Fin 3, (v j) • EuclideanSpace.basisFun (Fin 3) ℝ j) = v := by
  simpa using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v

/-- Coordinate divergence of a vector field `Q : ℝ³ → ℝ³`. -/
noncomputable def trkA2_div (Q : Pos → Pos) (z : Pos) : ℝ :=
  ∑ j : Fin 3, fderiv ℝ (fun w : Pos => Q w j) z (EuclideanSpace.basisFun (Fin 3) ℝ j)

/-- The coordinate projection is a continuous linear map. -/
noncomputable def trkA2_coord (k : Fin 3) : Pos →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 3 => ℝ) k

@[simp] lemma trkA2_coord_apply (k : Fin 3) (v : Pos) : trkA2_coord k v = v k := rfl

/-- Coordinates of a continuous linear map applied to a vector in the Euclidean basis. -/
lemma trkA2_clm_apply_coord (L : Pos →L[ℝ] Pos) (v : Pos) (k : Fin 3) :
    (L v) k = ∑ j : Fin 3, (v j) * (L (EuclideanSpace.basisFun (Fin 3) ℝ j)) k := by
  conv_lhs => rw [← trkA2_basis_sum v]
  rw [map_sum]
  have hsmul : ∀ j : Fin 3, L ((v j) • EuclideanSpace.basisFun (Fin 3) ℝ j)
      = (v j) • L (EuclideanSpace.basisFun (Fin 3) ℝ j) := fun j => map_smul L _ _
  simp_rw [hsmul]
  simp [Finset.sum_apply]

/-- Derivative of a shifted coordinate of `K_a`, in the direction of a basis vector. -/
lemma trkA2_fderiv_shift_coord {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ} (ha : 0 < a)
    (y z : Pos) (j k : Fin 3) :
    fderiv ℝ (fun w : Pos => (trkA2_K φ a (y - w)) k) z
        (EuclideanSpace.basisFun (Fin 3) ℝ j)
      = - ((fderiv ℝ (trkA2_K φ a) (y - z)
          (EuclideanSpace.basisFun (Fin 3) ℝ j)) k) := by
  have hK : DifferentiableAt ℝ (trkA2_K φ a) (y - z) :=
    trkA2_K_differentiableAt hφ ha (y - z)
  have hsub : HasFDerivAt (fun w : Pos => y - w) (-(ContinuousLinearMap.id ℝ Pos)) z := by
    simpa using ((hasFDerivAt_id z).const_sub y)
  have hcomp : HasFDerivAt (fun w : Pos => trkA2_K φ a (y - w))
      ((fderiv ℝ (trkA2_K φ a) (y - z)).comp (-(ContinuousLinearMap.id ℝ Pos))) z :=
    hK.hasFDerivAt.comp z hsub
  have hproj : HasFDerivAt (fun w : Pos => (trkA2_K φ a (y - w)) k)
      ((trkA2_coord k).comp
        ((fderiv ℝ (trkA2_K φ a) (y - z)).comp (-(ContinuousLinearMap.id ℝ Pos)))) z :=
    (trkA2_coord k).hasFDerivAt.comp z hcomp
  rw [hproj.fderiv]
  simp

/-- Product of a compactly supported continuous function and a bounded measurable one is integrable. -/
lemma trkA2_integrable_mul_of_compactSupport {f H : Pos → ℝ} (hfcont : Continuous f)
    (hfs : HasCompactSupport f) (hHmeas : Measurable H) {C : ℝ}
    (hH : ∀ z, |H z| ≤ C) : Integrable (fun z => f z * H z) := by
  have hfint : Integrable f := hfcont.integrable_of_hasCompactSupport hfs
  have hmeas : AEStronglyMeasurable (fun z => f z * H z) volume :=
    (hfcont.measurable.mul hHmeas).aestronglyMeasurable
  refine (hfint.norm.const_mul C).mono' hmeas (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  calc |f z| * |H z| ≤ |f z| * C := mul_le_mul_of_nonneg_left (hH z) (abs_nonneg _)
    _ = C * ‖f z‖ := by rw [Real.norm_eq_abs, mul_comm]

/-- A coordinate of a compactly supported vector field has compact support. -/
lemma trkA2_coord_hasCompactSupport {Q : Pos → Pos} (hQs : HasCompactSupport Q) (j : Fin 3) :
    HasCompactSupport (fun w : Pos => Q w j) := by
  refine HasCompactSupport.of_support_subset_isCompact hQs.isCompact ?_
  intro w hw
  refine subset_closure ?_
  intro h0
  exact hw (by simp [h0])

/-- A coordinate of `Q` is `C¹` when `Q` is `C¹`. -/
lemma trkA2_coord_contDiff {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (j : Fin 3) :
    ContDiff ℝ 1 (fun w : Pos => Q w j) :=
  (trkA2_coord j).contDiff.comp hQ

/-- The coordinate divergence `trkA2_div Q` is continuous for `C¹` `Q`. -/
lemma trkA2_div_continuous {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) :
    Continuous (trkA2_div Q) := by
  unfold trkA2_div
  refine continuous_finsetSum _ (fun j _ => ?_)
  have hcj : ContDiff ℝ 1 (fun w : Pos => Q w j) := trkA2_coord_contDiff hQ j
  exact (hcj.continuous_fderiv (by norm_num)).clm_apply continuous_const

/-- The coordinate divergence of a compactly supported vector field has compact support. -/
lemma trkA2_div_hasCompactSupport {Q : Pos → Pos} (_hQ : ContDiff ℝ 1 Q)
    (hQs : HasCompactSupport Q) : HasCompactSupport (trkA2_div Q) := by
  refine HasCompactSupport.of_support_subset_isCompact hQs.isCompact ?_
  intro z hz
  by_contra hQz
  apply hz
  unfold trkA2_div
  refine Finset.sum_eq_zero fun j _ => ?_
  have htsub : tsupport (fun w : Pos => Q w j) ⊆ tsupport Q := by
    refine closure_minimal ?_ (isClosed_tsupport Q)
    intro w hw
    refine subset_closure ?_
    intro h0
    exact hw (by simp [h0])
  have hzero : fderiv ℝ (fun w : Pos => Q w j) z = 0 := by
    rw [fderiv_of_notMem_tsupport]
    exact fun hmem => hQz (htsub hmem)
  simp [hzero]

/-- The shifted coordinate of `K_a` is differentiable. -/
lemma trkA2_differentiableAt_shift_coord {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) (y z : Pos) (k : Fin 3) :
    DifferentiableAt ℝ (fun w : Pos => (trkA2_K φ a (y - w)) k) z := by
  have hK : DifferentiableAt ℝ (trkA2_K φ a) (y - z) :=
    trkA2_K_differentiableAt hφ ha (y - z)
  have hsub : HasFDerivAt (fun w : Pos => y - w) (-(ContinuousLinearMap.id ℝ Pos)) z := by
    simpa using ((hasFDerivAt_id z).const_sub y)
  have hcomp : HasFDerivAt (fun w : Pos => trkA2_K φ a (y - w))
      ((fderiv ℝ (trkA2_K φ a) (y - z)).comp (-(ContinuousLinearMap.id ℝ Pos))) z :=
    hK.hasFDerivAt.comp z hsub
  have hproj : HasFDerivAt (fun w : Pos => (trkA2_K φ a (y - w)) k)
      ((trkA2_coord k).comp
        ((fderiv ℝ (trkA2_K φ a) (y - z)).comp (-(ContinuousLinearMap.id ℝ Pos)))) z :=
    (trkA2_coord k).hasFDerivAt.comp z hcomp
  exact hproj.differentiableAt

/-- Uniform bound on the Fréchet derivative of the mollified Coulomb field `K_a`. -/
lemma trkA2_fderiv_K_bound {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w v : Pos), ‖fderiv ℝ (trkA2_K φ a) w v‖ ≤ C * ‖v‖ := by
  obtain ⟨C, hC0, hC⟩ := trkA2_DKernel_bound hφ ha
  refine ⟨C, hC0, fun w v => ?_⟩
  rw [← trkA2_DKernel_eq_fderiv hφ ha w v]
  exact hC w v

/-- Measurability of a map into `ℝ³` from measurability of all its coordinates. -/
lemma trkA2_measurable_pos {α : Type*} [MeasurableSpace α] {g : α → Pos}
    (h : ∀ k : Fin 3, Measurable (fun a => (g a).ofLp k)) : Measurable g := by
  have hpi : Measurable (fun a => (fun k : Fin 3 => (g a).ofLp k)) :=
    measurable_pi_iff.mpr h
  have hto : Measurable (WithLp.toLp 2 : (Fin 3 → ℝ) → Pos) := WithLp.measurable_toLp 2 _
  have heq : g = fun a => WithLp.toLp 2 (fun k : Fin 3 => (g a).ofLp k) := by
    funext a
    exact (WithLp.toLp_ofLp (p := 2) (g a)).symm
  rw [heq]
  exact hto.comp hpi

/-- Measurability of a shifted coordinate of `fderiv K_a`. -/
lemma trkA2_measurable_fderiv_shift_coord {φ : Pos → ℝ} (a : ℝ) (y : Pos) (j k : Fin 3) :
    Measurable (fun z : Pos =>
      (fderiv ℝ (trkA2_K φ a) (y - z) (EuclideanSpace.basisFun (Fin 3) ℝ j)) k) := by
  have hfw : Measurable (fun w : Pos =>
      fderiv ℝ (trkA2_K φ a) w (EuclideanSpace.basisFun (Fin 3) ℝ j)) :=
    measurable_fderiv_apply_const ℝ (trkA2_K φ a) _
  have hcomp : Measurable (fun z : Pos =>
      fderiv ℝ (trkA2_K φ a) (y - z) (EuclideanSpace.basisFun (Fin 3) ℝ j)) :=
    hfw.comp (measurable_const.sub measurable_id)
  exact ((trkA2_coord k).continuous.measurable).comp hcomp

/-- **Integration by parts for `DKQ`.** For a compactly supported `C¹` vector field `Q`,
the second Riesz operator is convolution of `K_a = K * φ_a` with `div Q`. -/
theorem trkA2_DKQ_eq_conv_div {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ} (ha : 0 < a)
    {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q) (y : Pos) :
    trkA2_DKQ φ a Q y =
      ∫ z, trkA2_div Q z • trkA2_K φ a (y - z) := by
  obtain ⟨CK, hCK0, hCK⟩ := trkA2_fderiv_K_bound hφ ha
  obtain ⟨CKb, hCKb0, hCKb⟩ := trkA2_K_bound hφ ha
  have hQcont : Continuous Q := hQ.continuous
  have hKcont : Continuous (trkA2_K φ a) :=
    continuous_iff_continuousAt.mpr fun x =>
      (trkA2_K_differentiableAt hφ ha x).continuousAt
  have hQcs : HasCompactSupport (fun z : Pos => ‖Q z‖) :=
    hQs.comp_left (g := norm) (by simp)
  have hQint : Integrable (fun z : Pos => ‖Q z‖) :=
    hQcont.norm.integrable_of_hasCompactSupport hQcs
  -- Measurability and integrability of the integrand defining `DKQ`.
  have hQmeas : Measurable Q := hQcont.measurable
  have hcoordDK : ∀ k : Fin 3, Measurable (fun z : Pos =>
      (fderiv ℝ (trkA2_K φ a) (y - z) (Q z)) k) := by
    intro k
    have hEq : (fun z : Pos => (fderiv ℝ (trkA2_K φ a) (y - z) (Q z)) k) =
        fun z => ∑ j : Fin 3, Q z j *
          (fderiv ℝ (trkA2_K φ a) (y - z)
            (EuclideanSpace.basisFun (Fin 3) ℝ j)) k := by
      funext z
      exact trkA2_clm_apply_coord (fderiv ℝ (trkA2_K φ a) (y - z)) (Q z) k
    rw [hEq]
    refine Finset.measurable_sum _ fun j _ => ?_
    have hqj : Measurable (fun z : Pos => Q z j) :=
      ((trkA2_coord j).continuous.measurable).comp hQmeas
    exact hqj.mul (trkA2_measurable_fderiv_shift_coord (φ := φ) a y j k)
  have hfderivQmeas : Measurable (fun z : Pos =>
      fderiv ℝ (trkA2_K φ a) (y - z) (Q z)) :=
    trkA2_measurable_pos hcoordDK
  have hDKmeas : Measurable (fun z : Pos => trkA2_DKernel φ a (y - z) (Q z)) := by
    have hEq : (fun z : Pos => trkA2_DKernel φ a (y - z) (Q z)) =
        fun z : Pos => fderiv ℝ (trkA2_K φ a) (y - z) (Q z) := by
      funext z
      exact trkA2_DKernel_eq_fderiv hφ ha (y - z) (Q z)
    rw [hEq]
    exact hfderivQmeas
  have hDKQint : Integrable (fun z : Pos => trkA2_DKernel φ a (y - z) (Q z)) := by
    refine (hQint.const_mul CK).mono' hDKmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [trkA2_DKernel_eq_fderiv hφ ha (y - z) (Q z)]
    exact hCK (y - z) (Q z)
  -- Coordinatewise computation.
  ext k
  -- Termwise integrability of the basis expansion of `fderiv K_a (Q z)`.
  have hterm_int : ∀ j : Fin 3, Integrable (fun z : Pos => Q z j *
      (fderiv ℝ (trkA2_K φ a) (y - z)
        (EuclideanSpace.basisFun (Fin 3) ℝ j)) k) := by
    intro j
    have hqj_cont : Continuous (fun w : Pos => Q w j) := (trkA2_coord_contDiff hQ j).continuous
    have hqj_cs : HasCompactSupport (fun w : Pos => Q w j) :=
      trkA2_coord_hasCompactSupport hQs j
    have hmeas := trkA2_measurable_fderiv_shift_coord (φ := φ) a y j k
    refine trkA2_integrable_mul_of_compactSupport hqj_cont hqj_cs hmeas (C := CK) ?_
    intro z
    have hb := hCK (y - z) (EuclideanSpace.basisFun (Fin 3) ℝ j)
    have hnorm : ‖(fderiv ℝ (trkA2_K φ a) (y - z)
          (EuclideanSpace.basisFun (Fin 3) ℝ j)) k‖ ≤ CK := by
      have h1 : ‖(fderiv ℝ (trkA2_K φ a) (y - z)
            (EuclideanSpace.basisFun (Fin 3) ℝ j)) k‖ ≤
          ‖fderiv ℝ (trkA2_K φ a) (y - z)
            (EuclideanSpace.basisFun (Fin 3) ℝ j)‖ := PiLp.norm_apply_le _ k
      have hbasis : ‖EuclideanSpace.basisFun (Fin 3) ℝ j‖ = 1 := by simp
      have h2 : ‖fderiv ℝ (trkA2_K φ a) (y - z)
            (EuclideanSpace.basisFun (Fin 3) ℝ j)‖ ≤ CK := by
        simpa [hbasis] using hb
      exact h1.trans h2
    simpa [Real.norm_eq_abs] using hnorm
  -- Each term is integrated by parts.
  have hterm_eq : ∀ j : Fin 3,
      (∫ z : Pos, Q z j *
        (fderiv ℝ (trkA2_K φ a) (y - z)
          (EuclideanSpace.basisFun (Fin 3) ℝ j)) k)
      = ∫ z : Pos, fderiv ℝ (fun w : Pos => Q w j) z
          (EuclideanSpace.basisFun (Fin 3) ℝ j) *
          (trkA2_K φ a (y - z)) k := by
    intro j
    let qj : Pos → ℝ := fun w => Q w j
    let Gk : Pos → ℝ := fun w => (trkA2_K φ a (y - w)) k
    let ej : Pos := EuclideanSpace.basisFun (Fin 3) ℝ j
    have hqj_diff : ∀ z : Pos, DifferentiableAt ℝ qj z := fun z =>
      (trkA2_coord_contDiff hQ j).differentiable (by norm_num) z
    have hGk_diff : ∀ z : Pos, DifferentiableAt ℝ Gk z := fun z =>
      trkA2_differentiableAt_shift_coord hφ ha y z k
    have hqj_cont : Continuous qj := (trkA2_coord_contDiff hQ j).continuous
    have hqj_cs : HasCompactSupport qj := trkA2_coord_hasCompactSupport hQs j
    have hqj_deriv_cont : Continuous (fun z : Pos => fderiv ℝ qj z ej) :=
      ((trkA2_coord_contDiff hQ j).continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hqj_cs' : HasCompactSupport (fun z : Pos => fderiv ℝ qj z ej) := by
      have h1 : HasCompactSupport (fun z : Pos => fderiv ℝ qj z) :=
        hqj_cs.fderiv (𝕜 := ℝ)
      exact h1.comp_left (g := fun L : Pos →L[ℝ] ℝ => L ej) (by simp)
    have hGk_cont : Continuous Gk := by
      have h1 : Continuous (fun z : Pos => trkA2_K φ a (y - z)) :=
        hKcont.comp (continuous_const.sub continuous_id)
      exact (trkA2_coord k).continuous.comp h1
    have hGk_bdd : ∀ z : Pos, |Gk z| ≤ CKb := by
      intro z
      have h1 : ‖Gk z‖ ≤ ‖trkA2_K φ a (y - z)‖ := PiLp.norm_apply_le _ k
      have h2 : ‖trkA2_K φ a (y - z)‖ ≤ CKb := hCKb (y - z)
      simpa [Real.norm_eq_abs] using h1.trans h2
    have hf'g_int : Integrable (fun z : Pos => fderiv ℝ qj z ej * Gk z) :=
      trkA2_integrable_mul_of_compactSupport hqj_deriv_cont hqj_cs' hGk_cont.measurable hGk_bdd
    have hGk_deriv_meas : Measurable (fun z : Pos => fderiv ℝ Gk z ej) := by
      have hEq : (fun z : Pos => fderiv ℝ Gk z ej) =
          fun z : Pos => -((fderiv ℝ (trkA2_K φ a) (y - z) ej) k) := by
        funext z
        simpa [Gk, ej] using trkA2_fderiv_shift_coord hφ ha y z j k
      rw [hEq]
      exact (trkA2_measurable_fderiv_shift_coord (φ := φ) a y j k).neg
    have hGk_deriv_bdd : ∀ z : Pos, |fderiv ℝ Gk z ej| ≤ CK := by
      intro z
      have hshift : fderiv ℝ Gk z ej =
          - ((fderiv ℝ (trkA2_K φ a) (y - z) ej) k) := by
        simpa [Gk, ej] using trkA2_fderiv_shift_coord hφ ha y z j k
      rw [hshift, abs_neg]
      have hb := hCK (y - z) ej
      have hnorm : ‖(fderiv ℝ (trkA2_K φ a) (y - z) ej) k‖ ≤
          ‖fderiv ℝ (trkA2_K φ a) (y - z) ej‖ := PiLp.norm_apply_le _ k
      have hbasis : ‖ej‖ = 1 := by simp [ej]
      have hb' : ‖fderiv ℝ (trkA2_K φ a) (y - z) ej‖ ≤ CK := by
        simpa [hbasis] using hb
      simpa [Real.norm_eq_abs] using hnorm.trans hb'
    have hfg'_int : Integrable (fun z : Pos => qj z * fderiv ℝ Gk z ej) :=
      trkA2_integrable_mul_of_compactSupport hqj_cont hqj_cs hGk_deriv_meas hGk_deriv_bdd
    have hfg_int : Integrable (fun z : Pos => qj z * Gk z) :=
      trkA2_integrable_mul_of_compactSupport hqj_cont hqj_cs hGk_cont.measurable hGk_bdd
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := (volume : Measure Pos)) (f := qj) (g := Gk) (v := ej)
      hf'g_int hfg'_int hfg_int
      (fun x _ => hqj_diff x) (fun x _ => hGk_diff x)
    have hGk_shift : ∀ z : Pos, (fderiv ℝ (trkA2_K φ a) (y - z) ej) k =
        - fderiv ℝ Gk z ej := by
      intro z
      have h := trkA2_fderiv_shift_coord hφ ha y z j k
      have h' : fderiv ℝ Gk z ej =
          - ((fderiv ℝ (trkA2_K φ a) (y - z) ej) k) := by
        simpa [Gk, ej] using h
      linarith
    calc (∫ z : Pos, qj z * (fderiv ℝ (trkA2_K φ a) (y - z) ej) k)
        = ∫ z : Pos, -(qj z * fderiv ℝ Gk z ej) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
          change qj z * (fderiv ℝ (trkA2_K φ a) (y - z) ej) k =
            -(qj z * fderiv ℝ Gk z ej)
          rw [hGk_shift z]
          ring
      _ = - ∫ z : Pos, qj z * fderiv ℝ Gk z ej := integral_neg _
      _ = ∫ z : Pos, fderiv ℝ qj z ej * Gk z := by
          rw [hibp]
          simp
      _ = ∫ z : Pos, fderiv ℝ (fun w : Pos => Q w j) z
            (EuclideanSpace.basisFun (Fin 3) ℝ j) * (trkA2_K φ a (y - z)) k := rfl
  -- Coordinate of the left-hand side as a sum of integrals.
  have hL : (trkA2_DKQ φ a Q y) k =
      ∑ j : Fin 3, ∫ z : Pos, Q z j *
        (fderiv ℝ (trkA2_K φ a) (y - z)
          (EuclideanSpace.basisFun (Fin 3) ℝ j)) k := by
    have hcoord := (trkA2_coord k).integral_comp_comm hDKQint
    calc (trkA2_DKQ φ a Q y) k
        = trkA2_coord k (∫ z, trkA2_DKernel φ a (y - z) (Q z)) := rfl
      _ = ∫ z, trkA2_coord k (trkA2_DKernel φ a (y - z) (Q z)) := hcoord.symm
      _ = ∫ z, (trkA2_DKernel φ a (y - z) (Q z)) k := by
          simp [trkA2_coord_apply]
      _ = ∫ z, ∑ j : Fin 3, Q z j *
            (fderiv ℝ (trkA2_K φ a) (y - z)
              (EuclideanSpace.basisFun (Fin 3) ℝ j)) k := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
          change (trkA2_DKernel φ a (y - z) (Q z)) k =
            ∑ j : Fin 3, Q z j *
              (fderiv ℝ (trkA2_K φ a) (y - z)
                (EuclideanSpace.basisFun (Fin 3) ℝ j)) k
          rw [trkA2_DKernel_eq_fderiv hφ ha (y - z) (Q z)]
          exact trkA2_clm_apply_coord _ _ k
      _ = ∑ j : Fin 3, ∫ z : Pos, Q z j *
            (fderiv ℝ (trkA2_K φ a) (y - z)
              (EuclideanSpace.basisFun (Fin 3) ℝ j)) k :=
          integral_finsetSum _ (fun j _ => hterm_int j)
  -- Coordinate of the right-hand side.
  have hsmul_meas : AEStronglyMeasurable
      (fun z : Pos => trkA2_div Q z • trkA2_K φ a (y - z)) volume := by
    have hdiv_cont : Continuous (trkA2_div Q) := trkA2_div_continuous hQ
    have h1 : Continuous (fun z : Pos => trkA2_K φ a (y - z)) :=
      hKcont.comp (continuous_const.sub continuous_id)
    exact (hdiv_cont.smul h1).aestronglyMeasurable
  have hsmul_int : Integrable (fun z : Pos => trkA2_div Q z • trkA2_K φ a (y - z)) := by
    have hdiv_cont : Continuous (trkA2_div Q) := trkA2_div_continuous hQ
    have hdiv_cs : HasCompactSupport (trkA2_div Q) := trkA2_div_hasCompactSupport hQ hQs
    have hdivnorm_int : Integrable (fun z : Pos => ‖trkA2_div Q z‖) :=
      hdiv_cont.norm.integrable_of_hasCompactSupport hdiv_cs.norm
    refine (hdivnorm_int.const_mul CKb).mono' hsmul_meas
      (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    calc |trkA2_div Q z| * ‖trkA2_K φ a (y - z)‖
        ≤ |trkA2_div Q z| * CKb :=
          mul_le_mul_of_nonneg_left (hCKb (y - z)) (abs_nonneg _)
      _ = CKb * |trkA2_div Q z| := by ring
  have hinvterm_cont : ∀ j : Fin 3, Continuous (fun z : Pos =>
      fderiv ℝ (fun w : Pos => Q w j) z (EuclideanSpace.basisFun (Fin 3) ℝ j)) := by
    intro j
    exact ((trkA2_coord_contDiff hQ j).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hinvterm_cs : ∀ j : Fin 3, HasCompactSupport (fun z : Pos =>
      fderiv ℝ (fun w : Pos => Q w j) z (EuclideanSpace.basisFun (Fin 3) ℝ j)) := by
    intro j
    have h1 : HasCompactSupport (fun z : Pos => fderiv ℝ (fun w : Pos => Q w j) z) :=
      (trkA2_coord_hasCompactSupport hQs j).fderiv (𝕜 := ℝ)
    exact h1.comp_left (g := fun L : Pos →L[ℝ] ℝ =>
      L (EuclideanSpace.basisFun (Fin 3) ℝ j)) (by simp)
  have hinvterm_int : ∀ j : Fin 3, Integrable (fun z : Pos =>
      fderiv ℝ (fun w : Pos => Q w j) z (EuclideanSpace.basisFun (Fin 3) ℝ j) *
        (trkA2_K φ a (y - z)) k) := by
    intro j
    have hGk_cont : Continuous (fun z : Pos => (trkA2_K φ a (y - z)) k) := by
      have h1 : Continuous (fun z : Pos => trkA2_K φ a (y - z)) :=
        hKcont.comp (continuous_const.sub continuous_id)
      exact (trkA2_coord k).continuous.comp h1
    have hGk_bdd : ∀ z : Pos, |(trkA2_K φ a (y - z)) k| ≤ CKb := by
      intro z
      have h1 : ‖(trkA2_K φ a (y - z)) k‖ ≤ ‖trkA2_K φ a (y - z)‖ := PiLp.norm_apply_le _ k
      have h2 : ‖trkA2_K φ a (y - z)‖ ≤ CKb := hCKb (y - z)
      simpa [Real.norm_eq_abs] using h1.trans h2
    exact trkA2_integrable_mul_of_compactSupport (hinvterm_cont j) (hinvterm_cs j)
      hGk_cont.measurable hGk_bdd
  have hR : (∫ z, trkA2_div Q z • trkA2_K φ a (y - z)) k =
      ∑ j : Fin 3, ∫ z : Pos, fderiv ℝ (fun w : Pos => Q w j) z
          (EuclideanSpace.basisFun (Fin 3) ℝ j) *
          (trkA2_K φ a (y - z)) k := by
    have hcoord := (trkA2_coord k).integral_comp_comm hsmul_int
    calc (∫ z, trkA2_div Q z • trkA2_K φ a (y - z)) k
        = trkA2_coord k (∫ z, trkA2_div Q z • trkA2_K φ a (y - z)) := rfl
      _ = ∫ z, trkA2_coord k (trkA2_div Q z • trkA2_K φ a (y - z)) := hcoord.symm
      _ = ∫ z, trkA2_div Q z * (trkA2_K φ a (y - z)) k := by
          simp [trkA2_coord_apply, smul_eq_mul]
      _ = ∫ z, ∑ j : Fin 3, fderiv ℝ (fun w : Pos => Q w j) z
            (EuclideanSpace.basisFun (Fin 3) ℝ j) *
            (trkA2_K φ a (y - z)) k := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
          change trkA2_div Q z * (trkA2_K φ a (y - z)) k =
            ∑ j : Fin 3, fderiv ℝ (fun w : Pos => Q w j) z
              (EuclideanSpace.basisFun (Fin 3) ℝ j) *
              (trkA2_K φ a (y - z)) k
          simp [trkA2_div, Finset.sum_mul]
      _ = ∑ j : Fin 3, ∫ z : Pos, fderiv ℝ (fun w : Pos => Q w j) z
            (EuclideanSpace.basisFun (Fin 3) ℝ j) *
            (trkA2_K φ a (y - z)) k :=
          integral_finsetSum _ (fun j _ => hinvterm_int j)
  rw [hL, hR]
  exact Finset.sum_congr rfl fun j _ => hterm_eq j

end VPFPChaos.Tracking.A2
