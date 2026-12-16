module

public import CoulombCutoff.Infra.Potential.Derivative
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Regularised Coulomb kernels `K_ε = (1 - χ(·/ε)) K`

Infrastructure I3, node A.I3.5 (PLAN §3), kernel part (a), (b) of the plan for
`exists_regularisation` (rev4 L279-295; Gilbarg--Trudinger Lemma 4.4).
For `ε > 0` the regularised kernel (with `ω = 1`) is `K_ε(z) = ε⁻² k(z/ε)`, `k = kFar 1 =
(1 - kcut) K`; by homogeneity of `K` this is `(1 - kcut(z/ε)) K(z)`.

Lean form / route: all bounds uniform in `ε` come from the scaling `K_ε(z) = ε⁻² k(z/ε)` and
compactness for `k` (no explicit formula for `∇K` or `∇²K` is used):
* `‖∇K_ε(z)‖ (ε + |z|)³ ≤ C₁`, `‖∇²K_ε(z)‖ (ε + |z|)⁴ ≤ C₂` (absolute `C₁`, `C₂`);
* mean value form: `‖∇K_ε(z) - ∇K_ε(z - h)‖ ≤ 16 C₂ |h| (ε + |z|)⁻⁴` for `2|h| ≤ ε`;
* zero mean: `∫ (∇K_ε - ∇K_δ) = 0` (compactly supported derivative, integration by parts),
  instead of the paper's cancellation of `∇K` on spherical shells.

Main declarations: `regKernel`, `exists_regKernel_bounds`, `norm_fderiv_regKernel_sub_le`,
`integral_fderiv_regKernel_sub`, `integral_add_norm_rpow`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Metric

/-- Derivative of `z ↦ a g(c z)`. -/
lemma hasFDerivAt_smul_comp_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Pos → F} {g' : Pos →L[ℝ] F} (a c : ℝ) {z : Pos} (hg : HasFDerivAt g g' (c • z)) :
    HasFDerivAt (fun z => a • g (c • z)) ((a * c) • g') z := by
  have h1 : HasFDerivAt (fun z : Pos => c • z) (c • ContinuousLinearMap.id ℝ Pos) z :=
    (hasFDerivAt_id z).const_smul c
  have h2 : HasFDerivAt (fun z => a • g (c • z))
      (a • g'.comp (c • ContinuousLinearMap.id ℝ Pos)) z := (hg.comp z h1).const_smul a
  refine h2.congr_fderiv ?_
  ext v
  simp [smul_smul]

/-- `fderiv` of `z ↦ a g(c z)` for differentiable `g`. -/
lemma fderiv_smul_comp_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Pos → F} (hg : Differentiable ℝ g) (a c : ℝ) :
    fderiv ℝ (fun z => a • g (c • z)) = fun z => (a * c) • fderiv ℝ g (c • z) :=
  funext fun _ => (hasFDerivAt_smul_comp_smul a c (hg _).hasFDerivAt).fderiv

/-- `K` (with `ω = 1`) is `C²` away from the origin. -/
lemma contDiffAt_two_coulombKernel {z : Pos} (hz : z ≠ 0) :
    ContDiffAt ℝ 2 (coulombKernel 1) z := by
  unfold coulombKernel
  have h1 : ContDiffAt ℝ 2 (fun z : Pos => ‖z‖) z := contDiffAt_norm ℝ hz
  have h2 : ContDiffAt ℝ 2 (fun z : Pos => (‖z‖ ^ 3)⁻¹) z :=
    (h1.pow 3).inv (pow_ne_zero 3 (norm_ne_zero_iff.mpr hz))
  exact (contDiffAt_const.mul h2).smul contDiffAt_id

/-- The far part `k = kFar 1` is `C²`. -/
lemma contDiff_two_kFar : ContDiff ℝ 2 (kFar 1) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    have : kFar 1 =ᶠ[nhds 0] fun _ => 0 := by
      filter_upwards [kcut.eventuallyEq_one] with y hy
      simp [kFar, hy]
    exact (contDiffAt_const).congr_of_eventuallyEq this
  · exact (contDiffAt_const.sub (kcut.contDiffAt (n := 2))).smul (contDiffAt_two_coulombKernel hz)

/-- Homogeneity of `K`: `K(c z) = c⁻² K(z)` for `c > 0`. -/
lemma coulombKernel_smul {c : ℝ} (hc : 0 < c) (z : Pos) :
    coulombKernel 1 (c • z) = (c ^ 2)⁻¹ • coulombKernel 1 z := by
  unfold coulombKernel
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul, smul_smul, mul_pow]
  congr 1
  have : c ≠ 0 := hc.ne'
  field_simp

/-- The regularised kernel `K_ε(z) = ε⁻² k(z/ε)` (`ω = 1`, `k = kFar 1`). -/
noncomputable def regKernel (ε : ℝ) (z : Pos) : Pos := (ε⁻¹ ^ 2) • kFar 1 (ε⁻¹ • z)

/-- `K_ε(z) = (1 - χ(z/ε)) K(z)`. -/
lemma regKernel_eq_cutoff {ε : ℝ} (hε : 0 < ε) (z : Pos) :
    regKernel ε z = (1 - kcut (ε⁻¹ • z)) • coulombKernel 1 z := by
  rw [regKernel, kFar, coulombKernel_smul (inv_pos.mpr hε), smul_smul, smul_smul]
  congr 1
  have : ε ≠ 0 := hε.ne'
  field_simp

/-- `K_ε = K` outside `B_{2ε}`. -/
lemma regKernel_eq_of_le {ε : ℝ} (hε : 0 < ε) {z : Pos} (hz : 2 * ε ≤ ‖z‖) :
    regKernel ε z = coulombKernel 1 z := by
  rw [regKernel_eq_cutoff hε]
  have : kcut (ε⁻¹ • z) = 0 := by
    refine kcut.zero_of_le_dist ?_
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
    show (2 : ℝ) ≤ _
    rw [le_inv_mul_iff₀ hε]
    linarith
  simp [this]

/-- `‖K_ε‖ ≤ ε⁻²`. -/
lemma norm_regKernel_le (ε : ℝ) (z : Pos) : ‖regKernel ε z‖ ≤ ε⁻¹ ^ 2 := by
  rw [regKernel, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have := norm_kFar_le 1 (ε⁻¹ • z)
  rw [abs_one] at this
  calc ε⁻¹ ^ 2 * ‖kFar 1 (ε⁻¹ • z)‖ ≤ ε⁻¹ ^ 2 * 1 := by gcongr
    _ = _ := mul_one _

/-- `K_ε` is `C²`. -/
lemma contDiff_regKernel (ε : ℝ) : ContDiff ℝ 2 (regKernel ε) := by
  unfold regKernel
  exact (contDiff_two_kFar.comp (contDiff_id.const_smul ε⁻¹)).const_smul _

/-- `K_ε` is differentiable. -/
lemma differentiable_regKernel (ε : ℝ) : Differentiable ℝ (regKernel ε) :=
  (contDiff_regKernel ε).differentiable (by norm_num)

/-- `∇K_ε` is continuous. -/
lemma continuous_fderiv_regKernel (ε : ℝ) : Continuous (fderiv ℝ (regKernel ε)) :=
  (contDiff_regKernel ε).continuous_fderiv (by norm_num)

/-- `∇K_ε` is differentiable. -/
lemma differentiable_fderiv_regKernel (ε : ℝ) : Differentiable ℝ (fderiv ℝ (regKernel ε)) :=
  ((contDiff_regKernel ε).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)

/-- Scaling of `∇K_ε`. -/
lemma fderiv_regKernel (ε : ℝ) :
    fderiv ℝ (regKernel ε) = fun z => (ε⁻¹ ^ 2 * ε⁻¹) • fderiv ℝ (kFar 1) (ε⁻¹ • z) :=
  fderiv_smul_comp_smul (contDiff_two_kFar.differentiable (by norm_num)) _ _

/-- Scaling of `∇²K_ε`. -/
lemma fderiv_fderiv_regKernel (ε : ℝ) :
    fderiv ℝ (fderiv ℝ (regKernel ε)) =
      fun z => (ε⁻¹ ^ 2 * ε⁻¹ * ε⁻¹) • fderiv ℝ (fderiv ℝ (kFar 1)) (ε⁻¹ • z) := by
  rw [fderiv_regKernel]
  exact fderiv_smul_comp_smul
    ((contDiff_two_kFar.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) _ _

/-- `k = K_t` near points `z` with `|z| > 2` and `|z| > 2t`. -/
lemma kFar_eventuallyEq_regKernel {t : ℝ} (ht : 0 < t) {z : Pos} (hz2 : 2 < ‖z‖)
    (hzt : 2 * t < ‖z‖) : kFar 1 =ᶠ[nhds z] regKernel t := by
  have hU : IsOpen {w : Pos | 2 < ‖w‖ ∧ 2 * t < ‖w‖} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_const continuous_norm)
  filter_upwards [hU.mem_nhds ⟨hz2, hzt⟩] with w hw
  rw [kFar_eq_of_two_le 1 hw.1.le, regKernel_eq_of_le ht hw.2.le]

/-- `∇k = ∇K_t` near points `z` with `|z| > 2` and `|z| > 2t`. -/
lemma fderiv_kFar_eventuallyEq {t : ℝ} (ht : 0 < t) {z : Pos} (hz2 : 2 < ‖z‖)
    (hzt : 2 * t < ‖z‖) : fderiv ℝ (kFar 1) =ᶠ[nhds z] fderiv ℝ (regKernel t) := by
  have hU : IsOpen {w : Pos | 2 < ‖w‖ ∧ 2 * t < ‖w‖} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_const continuous_norm)
  filter_upwards [hU.mem_nhds ⟨hz2, hzt⟩] with w hw
  exact (kFar_eventuallyEq_regKernel ht hw.1 hw.2).fderiv_eq

/-- Bounds for `k = kFar 1`: `‖∇k(z)‖ (1 + |z|)³ ≤ C₁`, `‖∇²k(z)‖ (1 + |z|)⁴ ≤ C₂`
(compactness on `B̄₃`, homogeneity of `K` outside). -/
lemma exists_kFar_bounds : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ z : Pos,
    ‖fderiv ℝ (kFar 1) z‖ * (1 + ‖z‖) ^ 3 ≤ C₁ ∧
    ‖fderiv ℝ (fderiv ℝ (kFar 1)) z‖ * (1 + ‖z‖) ^ 4 ≤ C₂ := by
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : Pos) 3).exists_bound_of_continuousOn
    (contDiff_two_kFar.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (0 : Pos) 3).exists_bound_of_continuousOn
    ((contDiff_two_kFar.fderiv_right (m := 1) (by norm_num)).continuous_fderiv
      (by norm_num)).continuousOn
  have h0 : (0 : Pos) ∈ closedBall (0 : Pos) 3 := mem_closedBall_self (by norm_num)
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0 h0)
  have hM₂0 : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0 h0)
  refine ⟨216 * M₁, 1296 * M₂, by positivity, by positivity, fun z => ?_⟩
  by_cases hz : ‖z‖ ≤ 3
  · have hzb : z ∈ closedBall (0 : Pos) 3 := by simpa using hz
    have h4 : 1 + ‖z‖ ≤ 4 := by linarith
    have h4' : 0 ≤ 1 + ‖z‖ := by positivity
    constructor
    · calc ‖fderiv ℝ (kFar 1) z‖ * (1 + ‖z‖) ^ 3 ≤ M₁ * 4 ^ 3 := by
            gcongr
            exact hM₁ z hzb
        _ ≤ 216 * M₁ := by linarith
    · calc ‖fderiv ℝ (fderiv ℝ (kFar 1)) z‖ * (1 + ‖z‖) ^ 4 ≤ M₂ * 4 ^ 4 := by
            gcongr
            exact hM₂ z hzb
        _ ≤ 1296 * M₂ := by linarith
  · push Not at hz
    obtain ⟨t, ht_def⟩ : ∃ t : ℝ, t = ‖z‖ / 3 := ⟨_, rfl⟩
    have ht : 0 < t := by rw [ht_def]; linarith
    have hz2 : 2 < ‖z‖ := by linarith
    have hzt : 2 * t < ‖z‖ := by rw [ht_def]; linarith
    have hw : ‖t⁻¹ • z‖ = 3 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), ht_def]
      field_simp
    have hwb : t⁻¹ • z ∈ closedBall (0 : Pos) 3 := by
      rw [mem_closedBall, dist_zero_right, hw]
    have e1 : fderiv ℝ (kFar 1) z = (t⁻¹ ^ 2 * t⁻¹) • fderiv ℝ (kFar 1) (t⁻¹ • z) := by
      rw [(kFar_eventuallyEq_regKernel ht hz2 hzt).fderiv_eq, fderiv_regKernel]
    have e2 : fderiv ℝ (fderiv ℝ (kFar 1)) z =
        (t⁻¹ ^ 2 * t⁻¹ * t⁻¹) • fderiv ℝ (fderiv ℝ (kFar 1)) (t⁻¹ • z) := by
      rw [(fderiv_kFar_eventuallyEq ht hz2 hzt).fderiv_eq, fderiv_fderiv_regKernel]
    have h1z : 1 + ‖z‖ ≤ 6 * t := by rw [ht_def]; linarith
    have h1z' : 0 ≤ 1 + ‖z‖ := by positivity
    have ht' : 0 < t⁻¹ := inv_pos.mpr ht
    constructor
    · rw [e1, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      calc t⁻¹ ^ 2 * t⁻¹ * ‖fderiv ℝ (kFar 1) (t⁻¹ • z)‖ * (1 + ‖z‖) ^ 3
          ≤ t⁻¹ ^ 2 * t⁻¹ * M₁ * (6 * t) ^ 3 := by
            gcongr
            exact hM₁ _ hwb
        _ = 216 * M₁ := by field_simp; ring
    · rw [e2]
      refine (mul_le_mul_of_nonneg_right
        (ContinuousLinearMap.opNorm_smul_le (t⁻¹ ^ 2 * t⁻¹ * t⁻¹ : ℝ)
        (fderiv ℝ (fderiv ℝ (kFar 1)) (t⁻¹ • z))) (by positivity)).trans ?_
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      calc t⁻¹ ^ 2 * t⁻¹ * t⁻¹ * ‖fderiv ℝ (fderiv ℝ (kFar 1)) (t⁻¹ • z)‖ * (1 + ‖z‖) ^ 4
          ≤ t⁻¹ ^ 2 * t⁻¹ * t⁻¹ * M₂ * (6 * t) ^ 4 := by
            gcongr
            exact hM₂ _ hwb
        _ = 1296 * M₂ := by field_simp; ring

/-- (a) Kernel bounds uniform in `ε`: `‖∇K_ε(z)‖ (ε + |z|)³ ≤ C₁` and
`‖∇²K_ε(z)‖ (ε + |z|)⁴ ≤ C₂`, with absolute constants. -/
lemma exists_regKernel_bounds : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ ε : ℝ, 0 < ε → ∀ z : Pos,
    ‖fderiv ℝ (regKernel ε) z‖ * (ε + ‖z‖) ^ 3 ≤ C₁ ∧
    ‖fderiv ℝ (fderiv ℝ (regKernel ε)) z‖ * (ε + ‖z‖) ^ 4 ≤ C₂ := by
  obtain ⟨C₁, C₂, h1, h2, hC⟩ := exists_kFar_bounds
  refine ⟨C₁, C₂, h1, h2, fun ε hε z => ?_⟩
  have hε' : 0 < ε⁻¹ := inv_pos.mpr hε
  have e : ε + ‖z‖ = ε * (1 + ‖ε⁻¹ • z‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε']
    field_simp
  obtain ⟨a, b⟩ := hC (ε⁻¹ • z)
  constructor
  · rw [fderiv_regKernel, e, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc ε⁻¹ ^ 2 * ε⁻¹ * ‖fderiv ℝ (kFar 1) (ε⁻¹ • z)‖ * (ε * (1 + ‖ε⁻¹ • z‖)) ^ 3
        = ‖fderiv ℝ (kFar 1) (ε⁻¹ • z)‖ * (1 + ‖ε⁻¹ • z‖) ^ 3 := by field_simp
      _ ≤ C₁ := a
  · rw [fderiv_fderiv_regKernel, e]
    refine (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_smul_le (ε⁻¹ ^ 2 * ε⁻¹ * ε⁻¹ : ℝ)
      (fderiv ℝ (fderiv ℝ (kFar 1)) (ε⁻¹ • z))) (by positivity)).trans ?_
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc ε⁻¹ ^ 2 * ε⁻¹ * ε⁻¹ * ‖fderiv ℝ (fderiv ℝ (kFar 1)) (ε⁻¹ • z)‖ *
          (ε * (1 + ‖ε⁻¹ • z‖)) ^ 4
        = ‖fderiv ℝ (fderiv ℝ (kFar 1)) (ε⁻¹ • z)‖ * (1 + ‖ε⁻¹ • z‖) ^ 4 := by field_simp
      _ ≤ C₂ := b

/-- Mean value form of (a): for `2|h| ≤ ε`,
`‖∇K_ε(z) - ∇K_ε(z - h)‖ ≤ 16 C₂ |h| (ε + |z|)⁻⁴`. -/
lemma norm_fderiv_regKernel_sub_le {ε C₂ : ℝ} (hε : 0 < ε)
    (hC₂ : ∀ u, ‖fderiv ℝ (fderiv ℝ (regKernel ε)) u‖ * (ε + ‖u‖) ^ 4 ≤ C₂) {z h : Pos}
    (hh : 2 * ‖h‖ ≤ ε) :
    ‖fderiv ℝ (regKernel ε) z - fderiv ℝ (regKernel ε) (z - h)‖ ≤
      16 * C₂ * ‖h‖ * ((ε + ‖z‖) ^ 4)⁻¹ := by
  have hpos : 0 < ε + ‖z‖ := by positivity
  have hb : ∀ u ∈ closedBall z ‖h‖,
      ‖fderiv ℝ (fderiv ℝ (regKernel ε)) u‖ ≤ 16 * C₂ * ((ε + ‖z‖) ^ 4)⁻¹ := by
    intro u hu
    have hu' : ‖u - z‖ ≤ ‖h‖ := by simpa [dist_eq_norm] using hu
    have h1 : ‖z‖ ≤ ‖u‖ + ‖h‖ := by
      have := norm_sub_norm_le z u
      rw [norm_sub_rev] at this
      linarith
    have h2 : ε + ‖z‖ ≤ 2 * (ε + ‖u‖) := by linarith [norm_nonneg u]
    have h3 : (ε + ‖z‖) ^ 4 ≤ 16 * (ε + ‖u‖) ^ 4 := by
      calc (ε + ‖z‖) ^ 4 ≤ (2 * (ε + ‖u‖)) ^ 4 := pow_le_pow_left₀ hpos.le h2 4
        _ = 16 * (ε + ‖u‖) ^ 4 := by ring
    rw [le_mul_inv_iff₀ (by positivity)]
    calc ‖fderiv ℝ (fderiv ℝ (regKernel ε)) u‖ * (ε + ‖z‖) ^ 4
        ≤ ‖fderiv ℝ (fderiv ℝ (regKernel ε)) u‖ * (16 * (ε + ‖u‖) ^ 4) := by gcongr
      _ = 16 * (‖fderiv ℝ (fderiv ℝ (regKernel ε)) u‖ * (ε + ‖u‖) ^ 4) := by ring
      _ ≤ 16 * C₂ := by linarith [hC₂ u]
  have hmem : z - h ∈ closedBall z ‖h‖ := by simp
  have := (convex_closedBall z ‖h‖).norm_image_sub_le_of_norm_fderiv_le
    (fun u _ => differentiable_fderiv_regKernel ε u) hb hmem
    (mem_closedBall_self (norm_nonneg _))
  rw [sub_sub_cancel] at this
  calc _ ≤ _ := this
    _ = _ := by ring

/-- `K_ε - K_δ` vanishes outside `B_{2 max(ε, δ)}`. -/
lemma hasCompactSupport_regKernel_sub {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    HasCompactSupport (fun z => regKernel ε z - regKernel δ z) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Pos) (2 * max ε δ)) fun z hz => ?_
  have hz' : 2 * max ε δ < ‖z‖ := by simpa using hz
  rw [regKernel_eq_of_le hε (by linarith [le_max_left ε δ]),
    regKernel_eq_of_le hδ (by linarith [le_max_right ε δ]), sub_self]

/-- `∇(K_ε - K_δ) = ∇K_ε - ∇K_δ`. -/
lemma fderiv_regKernel_sub (ε δ : ℝ) :
    fderiv ℝ (fun z => regKernel ε z - regKernel δ z) =
      fun z => fderiv ℝ (regKernel ε) z - fderiv ℝ (regKernel δ) z :=
  funext fun z => fderiv_sub (differentiable_regKernel ε z) (differentiable_regKernel δ z)

/-- `∇K_ε - ∇K_δ` has compact support. -/
lemma hasCompactSupport_fderiv_regKernel_sub {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    HasCompactSupport (fun z => fderiv ℝ (regKernel ε) z - fderiv ℝ (regKernel δ) z) := by
  rw [← fderiv_regKernel_sub]
  exact (hasCompactSupport_regKernel_sub hε hδ).fderiv (𝕜 := ℝ)

/-- `∇K_ε - ∇K_δ` is integrable. -/
lemma integrable_fderiv_regKernel_sub {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    Integrable (fun z => fderiv ℝ (regKernel ε) z - fderiv ℝ (regKernel δ) z) :=
  ((continuous_fderiv_regKernel ε).sub
    (continuous_fderiv_regKernel δ)).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_regKernel_sub hε hδ)

/-- (b) Zero mean: `∫ (∇K_ε - ∇K_δ) = 0` (integration by parts against `1`). -/
lemma integral_fderiv_regKernel_sub {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∫ z, (fderiv ℝ (regKernel ε) z - fderiv ℝ (regKernel δ) z) = 0 := by
  have hg : ContDiff ℝ 2 (fun z => regKernel ε z - regKernel δ z) :=
    (contDiff_regKernel ε).sub (contDiff_regKernel δ)
  have hgi : Integrable (fun z => regKernel ε z - regKernel δ z) :=
    hg.continuous.integrable_of_hasCompactSupport (hasCompactSupport_regKernel_sub hε hδ)
  have hg'i := integrable_fderiv_regKernel_sub hε hδ
  refine ContinuousLinearMap.ext fun v => ?_
  rw [ContinuousLinearMap.integral_apply hg'i v]
  show _ = (0 : Pos)
  have hv : Integrable (fun z => (fderiv ℝ (regKernel ε) z - fderiv ℝ (regKernel δ) z) v) :=
    (ContinuousLinearMap.apply ℝ Pos v).integrable_comp hg'i
  have hIBP := integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable (μ := volume)
    (f := fun _ : Pos => (1 : ℝ)) (f' := fun _ => 0)
    (g := fun z => regKernel ε z - regKernel δ z)
    (g' := fun z => fderiv ℝ (regKernel ε) z - fderiv ℝ (regKernel δ) z) (v := v)
    (B := ContinuousLinearMap.lsmul ℝ ℝ) (by simp) (by simpa using hv) (by simpa using hgi)
    (fun x _ => hasFDerivAt_const _ _)
    (fun x _ => by
      have := (hg.differentiable (by norm_num) x).hasFDerivAt
      rwa [fderiv_regKernel_sub] at this)
  simpa using hIBP

/-- `z ↦ (δ + |z|)^{-(4-α)}` is integrable on `ℝ³` (`α < 1`, `δ > 0`). -/
lemma integrable_add_norm_rpow {α δ : ℝ} (hα : α < 1) (hδ : 0 < δ) :
    Integrable (fun z : Pos => (δ + ‖z‖) ^ (-(4 - α))) := by
  have e : ∀ z : Pos, (δ + ‖z‖) ^ (-(4 - α)) = δ ^ (-(4 - α)) * (1 + ‖δ⁻¹ • z‖) ^ (-(4 - α)) := by
    intro z
    have : δ + ‖z‖ = δ * (1 + ‖δ⁻¹ • z‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ)]
      field_simp
    rw [this, Real.mul_rpow hδ.le (by positivity)]
  simp_rw [e]
  have h3 : (Module.finrank ℝ Pos : ℝ) < 4 - α := by simp; linarith
  exact (((integrable_one_add_norm (μ := (volume : Measure Pos)) h3).comp_smul
    (inv_ne_zero hδ.ne')).const_mul _)

/-- Scaling: `∫ (δ + |z|)^{-(4-α)} dz = δ^{α-1} ∫ (1 + |w|)^{-(4-α)} dw`. -/
lemma integral_add_norm_rpow {α δ : ℝ} (hδ : 0 < δ) :
    ∫ z : Pos, (δ + ‖z‖) ^ (-(4 - α)) = δ ^ (α - 1) * ∫ w : Pos, (1 + ‖w‖) ^ (-(4 - α)) := by
  have e : ∀ z : Pos, (δ + ‖z‖) ^ (-(4 - α)) = δ ^ (-(4 - α)) * (1 + ‖δ⁻¹ • z‖) ^ (-(4 - α)) := by
    intro z
    have : δ + ‖z‖ = δ * (1 + ‖δ⁻¹ • z‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ)]
      field_simp
    rw [this, Real.mul_rpow hδ.le (by positivity)]
  simp_rw [e]
  rw [integral_const_mul, Measure.integral_comp_inv_smul (volume : Measure Pos)
    (fun w : Pos => (1 + ‖w‖) ^ (-(4 - α))) δ]
  simp only [finrank_euclideanSpace_fin, smul_eq_mul]
  rw [abs_of_pos (by positivity), ← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hδ]
  congr 2
  push_cast
  ring

end CoulombCutoff
