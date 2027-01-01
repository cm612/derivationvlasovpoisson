module

public import VPFPChaos.Tracking.Interface.A1
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Block A1: elementary properties of the mollifier and its convolution

This file records the elementary analytic properties used by the Newton theorem for
`φ_a * φ_a`: positivity, radiality, support bounds, smoothness, integrability and unit
mass of `φ_a` and of the convolution `φ_a * φ_a`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A1

open CoulombCutoff MeasureTheory Set
open VPFPChaos.Tracking.Interface
open Filter
open scoped NNReal ENNReal

/-- The first standard basis vector of `Pos = ℝ³`. -/
noncomputable def trkA1_e1 : Pos := EuclideanSpace.single 0 (1 : ℝ)

/-- The first basis vector has norm one. -/
lemma trkA1_e1_norm : ‖trkA1_e1‖ = 1 :=
  EuclideanSpace.orthonormal_single.1 0

/-- Every unit vector can be mapped to every other by a linear isometry of `ℝ³`. -/
lemma trkA1_exists_isometry_map_unit {u v : Pos} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ Q : Pos ≃ₗᵢ[ℝ] Pos, Q u = v := by
  classical
  have hcard : Module.finrank ℝ Pos = Fintype.card (Fin 3) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  let vv : Fin 3 → Pos := fun i => if i = 0 then u else 0
  let ww : Fin 3 → Pos := fun i => if i = 0 then v else 0
  let s : Set (Fin 3) := {0}
  have hu_inner : inner ℝ u u = 1 := by
    rw [real_inner_self_eq_norm_sq, hu]
    norm_num
  have hv_inner : inner ℝ v v = 1 := by
    rw [real_inner_self_eq_norm_sq, hv]
    norm_num
  have horth : Orthonormal ℝ (s.domRestrict vv) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : i.1 = 0 := by simpa only [s, Set.mem_singleton_iff] using i.2
    have hj : j.1 = 0 := by simpa only [s, Set.mem_singleton_iff] using j.2
    have hij : i = j := Subtype.ext (by rw [hi, hj])
    rw [hij]
    have hval : s.domRestrict vv j = u := by simp [Set.domRestrict, vv, hj]
    rw [hval, if_pos rfl, hu_inner]
  have horthw : Orthonormal ℝ (s.domRestrict ww) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : i.1 = 0 := by simpa only [s, Set.mem_singleton_iff] using i.2
    have hj : j.1 = 0 := by simpa only [s, Set.mem_singleton_iff] using j.2
    have hij : i = j := Subtype.ext (by rw [hi, hj])
    rw [hij]
    have hval : s.domRestrict ww j = v := by simp [Set.domRestrict, ww, hj]
    rw [hval, if_pos rfl, hv_inner]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard horth
  obtain ⟨b', hb'⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard horthw
  have hb0 : b 0 = u := hb 0 (by simp [s])
  have hb0' : b' 0 = v := hb' 0 (by simp [s])
  refine ⟨b.equiv b' (Equiv.refl (Fin 3)), ?_⟩
  rw [← hb0, OrthonormalBasis.equiv_apply_basis]
  exact hb0'

section Mollifier

variable {φ : Pos → ℝ}

/-- A mollifier in the sense of `trkA1_Mollifier` is continuous. -/
lemma trkA1_mollifier_continuous (hφ : trkA1_Mollifier φ) : Continuous φ :=
  hφ.1.continuous

/-- A mollifier in the sense of `trkA1_Mollifier` is nonnegative. -/
lemma trkA1_mollifier_nonneg (hφ : trkA1_Mollifier φ) (x : Pos) : 0 ≤ φ x :=
  hφ.2.1 x

/-- A mollifier in the sense of `trkA1_Mollifier` is radial. -/
lemma trkA1_mollifier_radial (hφ : trkA1_Mollifier φ) :
    ∃ f : ℝ → ℝ, ∀ x : Pos, φ x = f ‖x‖ :=
  hφ.2.2.1

/-- A mollifier in the sense of `trkA1_Mollifier` is supported in the closed ball of radius `1/2`. -/
lemma trkA1_mollifier_support (hφ : trkA1_Mollifier φ) {x : Pos} (hx : φ x ≠ 0) :
    ‖x‖ ≤ 1 / 2 :=
  hφ.2.2.2.1 x hx

/-- A mollifier has unit integral. -/
lemma trkA1_mollifier_integral (hφ : trkA1_Mollifier φ) : ∫ x : Pos, φ x = 1 :=
  hφ.2.2.2.2

/-- A mollifier has compact support. -/
lemma trkA1_mollifier_hasCompactSupport (hφ : trkA1_Mollifier φ) : HasCompactSupport φ := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Pos) (1 / 2)) fun x hx => ?_
  by_contra hne
  exact hx (by simpa [Metric.mem_closedBall] using trkA1_mollifier_support hφ hne)

/-- A mollifier is integrable. -/
lemma trkA1_mollifier_integrable (hφ : trkA1_Mollifier φ) : Integrable φ :=
  (trkA1_mollifier_continuous hφ).integrable_of_hasCompactSupport
    (trkA1_mollifier_hasCompactSupport hφ)

/-- A radial nonnegative function is invariant under every linear isometry. -/
lemma trkA1_radial_isometry {ψ : Pos → ℝ} (hψ : ∃ f : ℝ → ℝ, ∀ x : Pos, ψ x = f ‖x‖)
    (Q : Pos ≃ₗᵢ[ℝ] Pos) (x : Pos) : ψ (Q x) = ψ x := by
  obtain ⟨f, hf⟩ := hψ
  rw [hf, hf, Q.norm_map]

/-- The rescaled mollifier is smooth. -/
lemma trkA1_phiA_contDiff (hφ : trkA1_Mollifier φ) (a : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (trkA1_phiA φ a) := by
  unfold trkA1_phiA
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun x : Pos => a⁻¹ • x) :=
    contDiff_const_smul (𝕜 := ℝ) (n := (⊤ : ℕ∞)) a⁻¹
  exact contDiff_const.mul (hφ.1.comp hlin)

/-- The rescaled mollifier is continuous. -/
lemma trkA1_phiA_continuous (hφ : trkA1_Mollifier φ) (a : ℝ) :
    Continuous (trkA1_phiA φ a) :=
  (trkA1_phiA_contDiff hφ a).continuous

/-- The rescaled mollifier is nonnegative for `a > 0`. -/
lemma trkA1_phiA_nonneg (hφ : trkA1_Mollifier φ) {a : ℝ} (ha : 0 < a) (x : Pos) :
    0 ≤ trkA1_phiA φ a x := by
  unfold trkA1_phiA
  exact mul_nonneg (by positivity) (trkA1_mollifier_nonneg hφ _)

/-- The rescaled mollifier is radial. -/
lemma trkA1_phiA_radial (hφ : trkA1_Mollifier φ) {a : ℝ} (ha : 0 < a) :
    ∃ g : ℝ → ℝ, ∀ x : Pos, trkA1_phiA φ a x = g ‖x‖ := by
  obtain ⟨f, hf⟩ := trkA1_mollifier_radial hφ
  refine ⟨fun r => (a ^ 3)⁻¹ * f (a⁻¹ * r), fun x => ?_⟩
  unfold trkA1_phiA
  rw [hf]
  have hnorm : ‖a⁻¹ • x‖ = a⁻¹ * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
  rw [hnorm]

/-- The rescaled mollifier is supported in the closed ball of radius `a / 2`. -/
lemma trkA1_phiA_support (hφ : trkA1_Mollifier φ) {a : ℝ} (ha : 0 < a) {x : Pos}
    (hx : trkA1_phiA φ a x ≠ 0) : ‖x‖ ≤ a / 2 := by
  unfold trkA1_phiA at hx
  have hφx : φ (a⁻¹ • x) ≠ 0 := by
    intro h0
    exact hx (by rw [h0, mul_zero])
  have hle : ‖a⁻¹ • x‖ ≤ 1 / 2 := trkA1_mollifier_support hφ hφx
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)] at hle
  have h1 : ‖x‖ ≤ a * (1 / 2) := by
    have := mul_le_mul_of_nonneg_left hle ha.le
    field_simp at this
    linarith
  linarith

/-- The rescaled mollifier has unit integral. -/
lemma trkA1_phiA_integral (hφ : trkA1_Mollifier φ) {a : ℝ} (ha : 0 < a) :
    ∫ x : Pos, trkA1_phiA φ a x = 1 := by
  unfold trkA1_phiA
  rw [integral_const_mul, Measure.integral_comp_smul]
  have hd : Module.finrank ℝ Pos = 3 := finrank_euclideanSpace_fin
  rw [hd, hφ.2.2.2.2]
  have hinv : ((a⁻¹ : ℝ) ^ 3)⁻¹ = a ^ 3 := by
    rw [inv_pow, inv_inv]
  rw [hinv, abs_of_pos (by positivity), smul_eq_mul, mul_one]
  field_simp

/-- The rescaled mollifier is integrable. -/
lemma trkA1_phiA_integrable (hφ : trkA1_Mollifier φ) {a : ℝ} (ha : 0 < a) :
    Integrable (trkA1_phiA φ a) := by
  unfold trkA1_phiA
  have hcomp : Integrable (fun x : Pos => φ (a⁻¹ • x)) :=
    (trkA1_mollifier_integrable hφ).comp_smul (inv_ne_zero ha.ne')
  exact hcomp.const_mul ((a ^ 3)⁻¹)

/-- The rescaled mollifier has compact support. -/
lemma trkA1_phiA_hasCompactSupport (hφ : trkA1_Mollifier φ) {a : ℝ} (ha : 0 < a) :
    HasCompactSupport (trkA1_phiA φ a) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Pos) (a / 2)) fun x hx => ?_
  by_contra hne
  exact hx (by simpa [Metric.mem_closedBall] using trkA1_phiA_support hφ ha hne)

/-- The convolution `φ_a * φ_a` is the Mathlib convolution of `φ_a` with itself. -/
lemma trkA1_phi2_eq_convolution (φ : Pos → ℝ) (a : ℝ) :
    trkA1_phi2 φ a =
      convolution (trkA1_phiA φ a) (trkA1_phiA φ a) (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
  funext y
  rw [trkA1_phi2, convolution_eq_swap]
  simp [ContinuousLinearMap.lsmul_apply]

/-- The convolution `φ_a * φ_a` is smooth. -/
lemma trkA1_phi2_contDiff (hφ : trkA1_Mollifier φ) {a : ℝ} (ha : 0 < a) :
    ContDiff ℝ (⊤ : ℕ∞) (trkA1_phi2 φ a) := by
  rw [trkA1_phi2_eq_convolution]
  exact (trkA1_phiA_hasCompactSupport hφ ha).contDiff_convolution_right
    (ContinuousLinearMap.lsmul ℝ ℝ) (trkA1_phiA_continuous hφ a).locallyIntegrable
    (trkA1_phiA_contDiff hφ a)

/-- The convolution `φ_a * φ_a` is continuous. -/
lemma trkA1_phi2_continuous (hφ : trkA1_Mollifier φ) {a : ℝ} (ha : 0 < a) :
    Continuous (trkA1_phi2 φ a) :=
  (trkA1_phi2_contDiff hφ ha).continuous

/-- The convolution `φ_a * φ_a` is nonnegative for `a > 0`. -/
lemma trkA1_phi2_nonneg (hφ : trkA1_Mollifier φ) {a : ℝ} (ha : 0 < a) (y : Pos) :
    0 ≤ trkA1_phi2 φ a y := by
  unfold trkA1_phi2
  exact integral_nonneg fun z =>
    mul_nonneg (trkA1_phiA_nonneg hφ ha _) (trkA1_phiA_nonneg hφ ha _)

/-- The convolution `φ_a * φ_a` is supported in the closed ball of radius `a`. -/
lemma trkA1_phi2_support (hφ : trkA1_Mollifier φ) {a : ℝ} (ha : 0 < a) {y : Pos}
    (hy : trkA1_phi2 φ a y ≠ 0) : ‖y‖ ≤ a := by
  rw [trkA1_phi2_eq_convolution] at hy
  have hmem : y ∈ Function.support
      (convolution (trkA1_phiA φ a) (trkA1_phiA φ a)
        (ContinuousLinearMap.lsmul ℝ ℝ) volume) := hy
  have hsub := MeasureTheory.support_convolution_subset
    (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume) hmem
  rcases hsub with ⟨u, hu, v, hv, huv⟩
  have hu' : ‖u‖ ≤ a / 2 := trkA1_phiA_support hφ ha hu
  have hv' : ‖v‖ ≤ a / 2 := trkA1_phiA_support hφ ha hv
  rw [← huv]
  calc ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
    _ ≤ a / 2 + a / 2 := add_le_add hu' hv'
    _ = a := by ring

/-- The convolution `φ_a * φ_a` has unit integral. -/
lemma trkA1_phi2_integral (hφ : trkA1_Mollifier φ) {a : ℝ} (ha : 0 < a) :
    ∫ y : Pos, trkA1_phi2 φ a y = 1 := by
  rw [trkA1_phi2_eq_convolution]
  rw [MeasureTheory.integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ)
    (trkA1_phiA_integrable hφ ha) (trkA1_phiA_integrable hφ ha)]
  simp [trkA1_phiA_integral hφ ha, ContinuousLinearMap.lsmul_apply]

/-- The convolution `φ_a * φ_a` has compact support. -/
lemma trkA1_phi2_hasCompactSupport (hφ : trkA1_Mollifier φ) {a : ℝ} (ha : 0 < a) :
    HasCompactSupport (trkA1_phi2 φ a) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Pos) a) fun y hy => ?_
  by_contra hne
  exact hy (by simpa [Metric.mem_closedBall] using trkA1_phi2_support hφ ha hne)

/-- The convolution `φ_a * φ_a` is integrable. -/
lemma trkA1_phi2_integrable (hφ : trkA1_Mollifier φ) {a : ℝ} (ha : 0 < a) :
    Integrable (trkA1_phi2 φ a) :=
  (trkA1_phi2_continuous hφ ha).integrable_of_hasCompactSupport
    (trkA1_phi2_hasCompactSupport hφ ha)

/-- The convolution `φ_a * φ_a` is invariant under linear isometries. -/
lemma trkA1_phi2_isometry (hφ : trkA1_Mollifier φ) {a : ℝ} (ha : 0 < a)
    (Q : Pos ≃ₗᵢ[ℝ] Pos) (y : Pos) :
    trkA1_phi2 φ a (Q y) = trkA1_phi2 φ a y := by
  unfold trkA1_phi2
  have hf : ∀ z : Pos, trkA1_phiA φ a (Q z) = trkA1_phiA φ a z :=
    trkA1_radial_isometry (trkA1_phiA_radial hφ ha) Q
  have h := Q.measurePreserving.integral_comp Q.toMeasurableEquiv.measurableEmbedding
    (fun z : Pos =>
      trkA1_phiA φ a (Q y - z) * trkA1_phiA φ a z)
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  change trkA1_phiA φ a (Q y - Q w) * trkA1_phiA φ a (Q w) =
    trkA1_phiA φ a (y - w) * trkA1_phiA φ a w
  have hsub : Q y - Q w = Q (y - w) := by rw [map_sub]
  rw [hsub, hf w, hf (y - w)]

/-- The convolution `φ_a * φ_a` is radial. -/
lemma trkA1_phi2_radial (hφ : trkA1_Mollifier φ) {a : ℝ} (ha : 0 < a) :
    ∃ g : ℝ → ℝ, ∀ y : Pos, trkA1_phi2 φ a y = g ‖y‖ := by
  refine ⟨fun r => trkA1_phi2 φ a (r • trkA1_e1), fun y => ?_⟩
  by_cases hy : y = 0
  · subst y; simp
  · have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    let u : Pos := trkA1_e1
    let v : Pos := ‖y‖⁻¹ • y
    have hu : ‖u‖ = 1 := by simpa [u] using trkA1_e1_norm
    have hv : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    obtain ⟨Q, hQ⟩ := trkA1_exists_isometry_map_unit hu hv
    have hy_eq : y = Q (‖y‖ • trkA1_e1) := by
      have hyv : y = ‖y‖ • v := by
        rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      have hQe : Q trkA1_e1 = v := by simpa [u] using hQ
      calc y = ‖y‖ • v := hyv
        _ = ‖y‖ • Q trkA1_e1 := by rw [hQe]
        _ = Q (‖y‖ • trkA1_e1) := by rw [map_smul]
    conv_lhs => rw [hy_eq]
    exact trkA1_phi2_isometry hφ ha Q (‖y‖ • trkA1_e1)

end Mollifier

end VPFPChaos.Tracking.A1
