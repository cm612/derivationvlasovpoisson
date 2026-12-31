module

public import VPFPChaos.Tracking.A1.PotentialGradient
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Block A1: the two-ball average of the Coulomb kernel

For two rescaled mollifiers `φ_a`, `φ_b`, the convolution `φ_a * φ_b` is a radial
probability density supported in the ball of radius `(a + b) / 2`.  Consequently the
two-ball average of `K` is `θ • K(c - d)` with `θ ∈ [0,1]`, and equals `K(c - d)` for
disjoint balls.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A1

open CoulombCutoff MeasureTheory Set Real
open VPFPChaos.Tracking.Interface
open Filter
open scoped NNReal ENNReal

/-- The convolution `φ_a * φ_b` of two rescaled mollifiers. -/
noncomputable def trkA1_twoBall_conv (φ : Pos → ℝ) (a b : ℝ) : Pos → ℝ :=
  convolution (trkA1_phiA φ a) (trkA1_phiA φ b) (ContinuousLinearMap.lsmul ℝ ℝ) volume

/-- `φ_a * φ_b` is nonnegative. -/
lemma trkA1_twoBall_conv_nonneg {φ : Pos → ℝ} (hφ : trkA1_Mollifier φ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (y : Pos) :
    0 ≤ trkA1_twoBall_conv φ a b y := by
  unfold trkA1_twoBall_conv convolution
  refine integral_nonneg fun z => ?_
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  exact mul_nonneg (trkA1_phiA_nonneg hφ ha z) (trkA1_phiA_nonneg hφ hb (y - z))

/-- `φ_a * φ_b` is continuous. -/
lemma trkA1_twoBall_conv_continuous {φ : Pos → ℝ} (hφ : trkA1_Mollifier φ)
    {a b : ℝ} (_ha : 0 < a) (hb : 0 < b) :
    Continuous (trkA1_twoBall_conv φ a b) := by
  unfold trkA1_twoBall_conv
  exact (trkA1_phiA_hasCompactSupport hφ hb).continuous_convolution_right
    (L := ContinuousLinearMap.lsmul ℝ ℝ)
    (trkA1_phiA_continuous hφ a).locallyIntegrable (trkA1_phiA_continuous hφ b)

/-- `φ_a * φ_b` is invariant under linear isometries. -/
lemma trkA1_twoBall_conv_isometry {φ : Pos → ℝ} (hφ : trkA1_Mollifier φ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (Q : Pos ≃ₗᵢ[ℝ] Pos) (y : Pos) :
    trkA1_twoBall_conv φ a b (Q y) = trkA1_twoBall_conv φ a b y := by
  unfold trkA1_twoBall_conv
  rw [convolution_def, convolution_def]
  have h := Q.measurePreserving.integral_comp Q.toMeasurableEquiv.measurableEmbedding
    (fun z : Pos =>
      (ContinuousLinearMap.lsmul ℝ ℝ) (trkA1_phiA φ a z)
        (trkA1_phiA φ b (Q y - z)))
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  change (ContinuousLinearMap.lsmul ℝ ℝ) (trkA1_phiA φ a (Q w))
      (trkA1_phiA φ b (Q y - Q w)) =
    (ContinuousLinearMap.lsmul ℝ ℝ) (trkA1_phiA φ a w)
      (trkA1_phiA φ b (y - w))
  rw [ContinuousLinearMap.lsmul_apply, ContinuousLinearMap.lsmul_apply]
  have hsub : Q y - Q w = Q (y - w) := by rw [map_sub]
  rw [trkA1_radial_isometry (trkA1_phiA_radial hφ ha) Q w,
      hsub, trkA1_radial_isometry (trkA1_phiA_radial hφ hb) Q (y - w)]

/-- `φ_a * φ_b` is radial. -/
lemma trkA1_twoBall_conv_radial {φ : Pos → ℝ} (hφ : trkA1_Mollifier φ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ g : ℝ → ℝ, ∀ y : Pos, trkA1_twoBall_conv φ a b y = g ‖y‖ := by
  refine ⟨fun r => trkA1_twoBall_conv φ a b (r • trkA1_e1), fun y => ?_⟩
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
    exact trkA1_twoBall_conv_isometry hφ ha hb Q (‖y‖ • trkA1_e1)

/-- `φ_a * φ_b` is supported in the closed ball of radius `(a + b) / 2`. -/
lemma trkA1_twoBall_conv_support {φ : Pos → ℝ} (hφ : trkA1_Mollifier φ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {y : Pos}
    (hy : trkA1_twoBall_conv φ a b y ≠ 0) : ‖y‖ ≤ (a + b) / 2 := by
  unfold trkA1_twoBall_conv at hy
  have hmem : y ∈ Function.support
      (convolution (trkA1_phiA φ a) (trkA1_phiA φ b)
        (ContinuousLinearMap.lsmul ℝ ℝ) volume) := hy
  have hsub := MeasureTheory.support_convolution_subset
    (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume) hmem
  rcases hsub with ⟨u, hu, v, hv, huv⟩
  have hu' : ‖u‖ ≤ a / 2 := trkA1_phiA_support hφ ha hu
  have hv' : ‖v‖ ≤ b / 2 := trkA1_phiA_support hφ hb hv
  rw [← huv]
  calc ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
    _ ≤ a / 2 + b / 2 := add_le_add hu' hv'
    _ = (a + b) / 2 := by ring

/-- `φ_a * φ_b` has unit integral. -/
lemma trkA1_twoBall_conv_integral {φ : Pos → ℝ} (hφ : trkA1_Mollifier φ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ y : Pos, trkA1_twoBall_conv φ a b y = 1 := by
  unfold trkA1_twoBall_conv
  rw [MeasureTheory.integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ)
    (trkA1_phiA_integrable hφ ha) (trkA1_phiA_integrable hφ hb)]
  simp [trkA1_phiA_integral hφ ha, trkA1_phiA_integral hφ hb, ContinuousLinearMap.lsmul_apply]

/-- `φ_a * φ_b` is a radial probability density supported in the ball of radius
`(a + b) / 2`. -/
lemma trkA1_twoBall_conv_radialDensity {φ : Pos → ℝ} (hφ : trkA1_Mollifier φ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    trkA1_RadialDensity (trkA1_twoBall_conv φ a b) ((a + b) / 2) where
  nonneg_R := by positivity
  continuous := trkA1_twoBall_conv_continuous hφ ha hb
  nonneg := trkA1_twoBall_conv_nonneg hφ ha hb
  radial := trkA1_twoBall_conv_radial hφ ha hb
  support := fun _x hx => trkA1_twoBall_conv_support hφ ha hb hx
  mass := trkA1_twoBall_conv_integral hφ ha hb

/-- The norm of the Coulomb kernel is locally integrable on `ℝ³`. -/
lemma trkA1_twoBall_kC_locallyIntegrable :
    LocallyIntegrable (fun x : Pos => ‖kC x‖) volume := by
  have hdim : (1 : ℕ) ≤ Module.finrank ℝ Pos := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  have hα : (2 : ℝ) < (Module.finrank ℝ Pos : ℝ) := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  have hdecay : ∀ᵐ x : Pos ∂volume,
      ‖(fun x : Pos => ‖kC x‖) x‖ ≤ 1 * ‖x‖ ^ (-(2 : ℝ)) := by
    filter_upwards with x
    have hnorm : ‖‖kC x‖‖ = ‖x‖ ^ (-(2 : ℝ)) := by
      rw [Real.norm_of_nonneg (norm_nonneg _), VPFPChaos.Tracking.A2.trkA2_kC_norm]
    rw [hnorm]
    simp
  have hmeas : AEStronglyMeasurable (fun x : Pos => ‖kC x‖) volume :=
    trkA1_measurable_kC.norm.aestronglyMeasurable
  exact locallyIntegrable_of_norm_le_rpow (μ := volume)
    (f := fun x : Pos => ‖kC x‖) (C := 1) (α := 2) hdim hα hdecay hmeas

/-- The convolution of `‖φ_b‖` with `‖K‖` is continuous. -/
lemma trkA1_twoBall_norm_conv_continuous {φ : Pos → ℝ} (hφ : trkA1_Mollifier φ)
    {b : ℝ} (hb : 0 < b) :
    Continuous (convolution (fun x : Pos => ‖trkA1_phiA φ b x‖)
      (fun x : Pos => ‖kC x‖) (ContinuousLinearMap.mul ℝ ℝ) volume) := by
  have hcs : HasCompactSupport (fun x : Pos => ‖trkA1_phiA φ b x‖) :=
    (trkA1_phiA_hasCompactSupport hφ hb).comp_left (g := fun t : ℝ => ‖t‖) (by simp)
  refine hcs.continuous_convolution_left (L := ContinuousLinearMap.mul ℝ ℝ) ?_ ?_
  · exact (trkA1_phiA_continuous hφ b).norm
  · exact trkA1_twoBall_kC_locallyIntegrable

/-- Translation of the density in the Coulomb convolution. -/
lemma trkA1_twoBall_convK_shift (ψ : Pos → ℝ) (c x : Pos) :
    trkA1_convK (fun y => ψ (y - c)) x = trkA1_convK ψ (x - c) := by
  unfold trkA1_convK
  rw [← integral_add_left_eq_self (μ := volume)
    (fun y : Pos => ψ (y - c) • kC (x - y)) c]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  rw [show c + z - c = z by abel, show x - (c + z) = x - c - z by abel]

/-- The rescaled mollifier is even. -/
lemma trkA1_twoBall_phiA_neg {φ : Pos → ℝ} (hφ : trkA1_Mollifier φ) {a : ℝ} (ha : 0 < a)
    (z : Pos) : trkA1_phiA φ a (-z) = trkA1_phiA φ a z := by
  obtain ⟨g, hg⟩ := trkA1_phiA_radial hφ ha
  rw [hg, hg, norm_neg]

/-- The two-ball average is the Coulomb convolution against `φ_a * φ_b`. -/
lemma trkA1_twoBall_integral_eq_convK {φ : Pos → ℝ} (hφ : trkA1_Mollifier φ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c d : Pos) :
    (∫ x : Pos, trkA1_phiA φ a (x - c) •
        trkA1_convK (fun y => trkA1_phiA φ b (y - d)) x)
      = trkA1_convK (trkA1_twoBall_conv φ a b) (c - d) := by
  let q : Pos := c - d
  have hinner : ∀ x : Pos,
      trkA1_convK (fun y => trkA1_phiA φ b (y - d)) x =
        trkA1_convK (trkA1_phiA φ b) (x - d) :=
    fun x => trkA1_twoBall_convK_shift (trkA1_phiA φ b) d x
  have houter : (∫ x : Pos, trkA1_phiA φ a (x - c) •
        trkA1_convK (trkA1_phiA φ b) (x - d))
      = ∫ z : Pos, trkA1_phiA φ a z •
        trkA1_convK (trkA1_phiA φ b) (q + z) := by
    rw [← integral_add_left_eq_self (μ := volume)
      (fun x : Pos => trkA1_phiA φ a (x - c) •
        trkA1_convK (trkA1_phiA φ b) (x - d)) c]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only [q]
    rw [show c + z - c = z by abel, show c + z - d = c - d + z by abel]
  have heven : (∫ z : Pos, trkA1_phiA φ a z •
        trkA1_convK (trkA1_phiA φ b) (q + z))
      = ∫ z : Pos, trkA1_phiA φ a z •
        trkA1_convK (trkA1_phiA φ b) (q - z) := by
    rw [← integral_neg_eq_self (μ := volume)
      (fun z : Pos => trkA1_phiA φ a z •
        trkA1_convK (trkA1_phiA φ b) (q + z))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [trkA1_twoBall_phiA_neg hφ ha z]
    rw [show q + -z = q - z by abel]
  let f : Pos → ℝ := trkA1_phiA φ a
  let g : Pos → ℝ := trkA1_phiA φ b
  let k : Pos → Pos := fun x => kC x
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  let L₂ : ℝ →L[ℝ] Pos →L[ℝ] Pos := ContinuousLinearMap.lsmul ℝ ℝ
  let H : Pos → ℝ := convolution (fun x : Pos => ‖g x‖)
    (fun x : Pos => ‖k x‖) (ContinuousLinearMap.mul ℝ ℝ) volume
  have hL : ∀ (x y : ℝ) (z : Pos), (L₂ (L x y)) z = (L₂ x) ((L₂ y) z) := by
    intro x y z
    simp only [L, L₂, ContinuousLinearMap.lsmul_apply, smul_smul, smul_eq_mul]
  have hf_meas : AEStronglyMeasurable f volume :=
    (trkA1_phiA_continuous hφ a).aestronglyMeasurable
  have hg_meas : AEStronglyMeasurable g volume :=
    (trkA1_phiA_continuous hφ b).aestronglyMeasurable
  have hk_meas : AEStronglyMeasurable k volume :=
    trkA1_measurable_kC.aestronglyMeasurable
  have hfg : ∀ᵐ y : Pos ∂volume, ConvolutionExistsAt f g y L volume := by
    have hconv : ConvolutionExists f g L volume :=
      (trkA1_phiA_hasCompactSupport hφ hb).convolutionExists_right
        (L := L) (trkA1_phiA_continuous hφ a).locallyIntegrable
        (trkA1_phiA_continuous hφ b)
    exact Filter.Eventually.of_forall hconv
  have hgk : ∀ᵐ x : Pos ∂volume,
      ConvolutionExistsAt (fun x : Pos => ‖g x‖) (fun x : Pos => ‖k x‖) x
        (ContinuousLinearMap.mul ℝ ℝ) volume := by
    refine Filter.Eventually.of_forall fun x => ?_
    unfold ConvolutionExistsAt
    have hint := trkA1_integrable_convK (trkA1_phiA_continuous hφ b)
      (trkA1_phiA_hasCompactSupport hφ hb) x
    have hnorm := hint.norm
    refine hnorm.congr ?_
    filter_upwards with y
    simp [ContinuousLinearMap.mul_apply', norm_smul, g, k]
  have hHcont : Continuous H := by
    simpa only [H, g, k] using trkA1_twoBall_norm_conv_continuous (φ := φ) hφ hb
  have hfgk : ConvolutionExistsAt (fun x : Pos => ‖f x‖) H q
      (ContinuousLinearMap.mul ℝ ℝ) volume := by
    unfold ConvolutionExistsAt
    have hcont : Continuous (fun z : Pos => ‖f z‖ * H (q - z)) := by
      refine (trkA1_phiA_continuous hφ a).norm.mul ?_
      exact hHcont.comp (continuous_const.sub continuous_id)
    have hcs : HasCompactSupport (fun z : Pos => ‖f z‖ * H (q - z)) := by
      have hcsnorm : HasCompactSupport (fun z : Pos => ‖f z‖) :=
        (trkA1_phiA_hasCompactSupport hφ ha).comp_left (g := fun t : ℝ => ‖t‖) (by simp)
      exact hcsnorm.mul_right (f' := fun z : Pos => H (q - z))
    have hint : Integrable (fun z : Pos => ‖f z‖ * H (q - z)) volume :=
      hcont.integrable_of_hasCompactSupport hcs
    simpa only [ContinuousLinearMap.mul_apply'] using hint
  have hassoc := MeasureTheory.convolution_assoc
    (μ := volume) (ν := volume) (f := f) (g := g) (k := k)
    (L := L) (L₂ := L₂) (L₃ := L₂) (L₄ := L₂)
    hL (x₀ := q) hf_meas hg_meas hk_meas hfg hgk hfgk
  have hleft : convolution (convolution f g L volume) k L₂ volume q =
      trkA1_convK (trkA1_twoBall_conv φ a b) q := by
    simp only [L, L₂, k, f, g, trkA1_twoBall_conv, trkA1_convK, convolution_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [ContinuousLinearMap.lsmul_apply]
  have hright : convolution f (convolution g k L₂ volume) L₂ volume q =
      ∫ z : Pos, trkA1_phiA φ a z •
        trkA1_convK (trkA1_phiA φ b) (q - z) := by
    simp only [L₂, k, f, g, trkA1_convK, convolution_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [ContinuousLinearMap.lsmul_apply]
    congr 1
  calc
    (∫ x : Pos, trkA1_phiA φ a (x - c) •
        trkA1_convK (fun y => trkA1_phiA φ b (y - d)) x)
        = ∫ x : Pos, trkA1_phiA φ a (x - c) •
            trkA1_convK (trkA1_phiA φ b) (x - d) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          dsimp only
          rw [hinner x]
    _ = ∫ z : Pos, trkA1_phiA φ a z •
            trkA1_convK (trkA1_phiA φ b) (q + z) := houter
    _ = ∫ z : Pos, trkA1_phiA φ a z •
            trkA1_convK (trkA1_phiA φ b) (q - z) := heven
    _ = trkA1_convK (trkA1_twoBall_conv φ a b) q := by
          rw [← hleft, hassoc, hright]
    _ = trkA1_convK (trkA1_twoBall_conv φ a b) (c - d) := rfl

/-- **Two-ball average, theta form**: the two-ball average is `θ • K(c - d)` with
`θ ∈ [0,1]`. -/
theorem trkA1_twoBall_theta {φ : Pos → ℝ} (hφ : trkA1_Mollifier φ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c d : Pos) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
      (∫ x : Pos, trkA1_phiA φ a (x - c) •
          trkA1_convK (fun y => trkA1_phiA φ b (y - d)) x)
        = θ • kC (c - d) := by
  rw [trkA1_twoBall_integral_eq_convK hφ ha hb c d]
  have hρ : trkA1_RadialDensity (trkA1_twoBall_conv φ a b) ((a + b) / 2) :=
    trkA1_twoBall_conv_radialDensity hφ ha hb
  by_cases hq : c - d = 0
  · rw [hq]
    refine ⟨0, le_refl 0, by norm_num, ?_⟩
    rw [trkA1_convK_zero hρ.radial]
    simp [kC]
  · refine ⟨trkA1_theta (trkA1_twoBall_conv φ a b) ‖c - d‖,
      trkA1_theta_nonneg hρ (norm_nonneg _),
      trkA1_theta_le_one hρ (norm_nonneg _), ?_⟩
    exact trkA1_convK_radial_eq hρ hq

/-- **Two-ball average, disjoint balls**: if the balls of radii `a / 2` and `b / 2`
around `c` and `d` are disjoint, the average equals the point force `K(c - d)`. -/
theorem trkA1_twoBall_disjoint {φ : Pos → ℝ} (hφ : trkA1_Mollifier φ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c d : Pos)
    (hdis : a / 2 + b / 2 ≤ ‖c - d‖) :
    (∫ x : Pos, trkA1_phiA φ a (x - c) •
        trkA1_convK (fun y => trkA1_phiA φ b (y - d)) x)
      = kC (c - d) := by
  rw [trkA1_twoBall_integral_eq_convK hφ ha hb c d]
  have hρ : trkA1_RadialDensity (trkA1_twoBall_conv φ a b) ((a + b) / 2) :=
    trkA1_twoBall_conv_radialDensity hφ ha hb
  have hdis' : (a + b) / 2 ≤ ‖c - d‖ := by
    rw [show (a + b) / 2 = a / 2 + b / 2 by ring]
    exact hdis
  exact trkA1_convK_eq_kC_of_le hρ hdis'

/-- The two two-ball conjuncts of the frozen `trkA1All`. -/
theorem trkA1_twoBall_conjuncts {φ : Pos → ℝ} (hφ : trkA1_Mollifier φ)
    {a : ℝ} (ha : 0 < a) :
    (∀ (c d : Pos) (b : ℝ), 0 < b → ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
      (∫ x : Pos, trkA1_phiA φ a (x - c) •
          trkA1_convK (fun y => trkA1_phiA φ b (y - d)) x)
        = θ • kC (c - d)) ∧
    (∀ (c d : Pos) (b : ℝ), 0 < b → a / 2 + b / 2 ≤ ‖c - d‖ →
      (∫ x : Pos, trkA1_phiA φ a (x - c) •
          trkA1_convK (fun y => trkA1_phiA φ b (y - d)) x)
        = kC (c - d)) := by
  constructor
  · intro c d b hb
    exact trkA1_twoBall_theta hφ ha hb c d
  · intro c d b hb hdis
    exact trkA1_twoBall_disjoint hφ ha hb c d hdis

end VPFPChaos.Tracking.A1
