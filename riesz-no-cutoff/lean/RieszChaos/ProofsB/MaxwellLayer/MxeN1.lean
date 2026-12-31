module

public import RieszChaos.ProofsB.MaxwellLayer.MxwDefs
public import RieszChaos.ProofsB.MaxwellLayer.MxeB
public import RieszChaos.ProofsB.MaxwellLayer.MxeC
public import RieszChaos.ProofsB.MaxwellLayer.MxeM1
public import RieszChaos.ProofsB.MaxwellLayer.MxkB1
public import RieszChaos.ProofsB.MaxwellLayer.MxkD2
public import RieszChaos.ProofsB.KernelGeometry

/-! # The velocity kernel of the energy correction: pointwise and radial bounds

The gradient of the truncated potential vanishes inside the ball of radius `r` and is bounded by
`C |y|⁻²`; the square is dominated by the radial kernel `|y|⁻⁴ 1_{|y| ≥ r}`, whose integral is
`C / r`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw

/-- The kernel `|y|⁻⁴` on `Pos`. -/
noncomputable def mxeK4 (y : Pos) : ℝ := (‖y‖ ^ 4)⁻¹

/-- The kernel `|y|⁻⁴ 1_{|y| ≥ r}`. -/
noncomputable def mxeKr (r : ℝ) (y : Pos) : ℝ := Set.indicator {y : Pos | r ≤ ‖y‖} mxeK4 y

lemma mxeK4_nonneg (y : Pos) : 0 ≤ mxeK4 y := by
  unfold mxeK4; positivity

lemma mxeKr_nonneg (r : ℝ) (y : Pos) : 0 ≤ mxeKr r y := by
  unfold mxeKr
  by_cases h : y ∈ {y : Pos | r ≤ ‖y‖}
  · rw [Set.indicator_of_mem h]; exact mxeK4_nonneg y
  · rw [Set.indicator_of_notMem h]

/-- The gradient of the truncated potential vanishes inside the ball of radius `r`. -/
lemma mxe_n1_grad_zero {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    (hrτ : r ≤ τ) {y : Pos} (hy : ‖y‖ < r) : gradient (Y χ τ r) y = 0 := by
  have hev : Y χ τ r =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
    have hball : Metric.ball (0 : Pos) r ∈ 𝓝 y := by
      apply Metric.isOpen_ball.mem_nhds
      rw [mem_ball_zero_iff]
      exact hy
    filter_upwards [hball] with y' hy'
    rw [mem_ball_zero_iff] at hy'
    exact mxe_Y_eq_zero_of_lt hχ hτ hr hrτ hy'
  have hfd : fderiv ℝ (Y χ τ r) y = 0 := by
    rw [hev.fderiv_eq]
    simp
  unfold gradient
  rw [hfd, map_zero]

/-- The squared gradient of the truncated potential is dominated by `C² |y|⁻⁴ 1_{|y| ≥ r}`. -/
lemma mxe_n1_grad_sq_le {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ r : ℝ), 0 < τ → 0 < r → r ≤ τ → ∀ y : Pos,
      ‖gradient (Y χ τ r) y‖ ^ 2 ≤ C * mxeKr r y := by
  obtain ⟨C, hC, hbd⟩ := mxk_grad_bound hχ
  refine ⟨C ^ 2, sq_nonneg _, fun τ r hτ hr hrτ y => ?_⟩
  by_cases hy : r ≤ ‖y‖
  · have hy0 : y ≠ 0 := by
      intro h
      rw [h, norm_zero] at hy
      linarith
    have hpos : 0 < ‖y‖ := norm_pos_iff.2 hy0
    have h1 := hbd τ r hτ hr y hy0
    have h2 : ‖gradient (Y χ τ r) y‖ ^ 2 ≤ (C * ‖y‖ ^ (-(2 : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have e : (‖y‖ ^ (-(2 : ℝ))) ^ 2 = mxeK4 y := by
      unfold mxeK4
      rw [Real.rpow_neg (norm_nonneg y), Real.rpow_two, inv_pow, ← pow_mul]
    have hind : mxeKr r y = mxeK4 y := by
      unfold mxeKr
      exact Set.indicator_of_mem (show y ∈ {y : Pos | r ≤ ‖y‖} from hy) _
    rw [hind]
    calc ‖gradient (Y χ τ r) y‖ ^ 2 ≤ (C * ‖y‖ ^ (-(2 : ℝ))) ^ 2 := h2
      _ = C ^ 2 * mxeK4 y := by rw [mul_pow, e]
  · have hy' : ‖y‖ < r := lt_of_not_ge hy
    have hg := mxe_n1_grad_zero hχ hτ hr hrτ hy'
    have hind : mxeKr r y = 0 := by
      unfold mxeKr
      exact Set.indicator_of_notMem (show y ∉ {y : Pos | r ≤ ‖y‖} from hy) _
    rw [hg, hind]
    simp

/-- The radial kernel `|y|⁻⁴ 1_{|y| ≥ 1}` is integrable on `Pos`. -/
lemma mxe_n1_K1_integrable : Integrable (mxeKr 1) (volume : Measure Pos) := by
  have hmeas : Measurable (mxeKr 1) := by
    unfold mxeKr
    refine Measurable.indicator ?_ (measurableSet_le measurable_const measurable_norm)
    unfold mxeK4
    exact (measurable_norm.pow_const 4).inv
  refine Integrable.mono' (mxkPhi_integrable.const_mul 4) hmeas.aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (mxeKr_nonneg 1 y)]
  by_cases h : y ∈ {y : Pos | (1 : ℝ) ≤ ‖y‖}
  · have hy : (1 : ℝ) ≤ ‖y‖ := h
    have hind : mxeKr 1 y = mxeK4 y := by
      unfold mxeKr
      exact Set.indicator_of_mem h _
    rw [hind, mxkPhi_eq]
    unfold mxeK4
    have hy2 : (1 : ℝ) ≤ ‖y‖ ^ 2 := by nlinarith
    have h1 : (1 + ‖y‖ ^ 2) ^ 2 ≤ 4 * ‖y‖ ^ 4 := by nlinarith
    calc (‖y‖ ^ 4)⁻¹ = (4 * ‖y‖ ^ 4)⁻¹ * 4 := by
          field_simp
      _ ≤ ((1 + ‖y‖ ^ 2) ^ 2)⁻¹ * 4 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) h1) (by norm_num)
      _ = 4 * ((1 + ‖y‖ ^ 2) ^ 2)⁻¹ := mul_comm _ _
  · have hind : mxeKr 1 y = 0 := by
      unfold mxeKr
      exact Set.indicator_of_notMem h _
    rw [hind]
    have := mxkPhi_nonneg y
    linarith

/-- The integral of the radial kernel `|y|⁻⁴ 1_{|y| ≥ 1}`. -/
noncomputable def mxeI : ℝ := ∫ y : Pos, mxeKr 1 y

lemma mxeI_nonneg : 0 ≤ mxeI := integral_nonneg fun y => mxeKr_nonneg 1 y

/-- Scaling: `|y|⁻⁴ 1_{|y| ≥ r} = r⁻⁴ · F(r⁻¹ y)` with `F = mxeKr 1`. -/
lemma mxe_n1_scale {r : ℝ} (hr : 0 < r) (y : Pos) :
    mxeKr r y = (r⁻¹) ^ 4 * mxeKr 1 (r⁻¹ • y) := by
  have hn : ‖r⁻¹ • y‖ = r⁻¹ * ‖y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
  unfold mxeKr
  by_cases h : y ∈ {y : Pos | r ≤ ‖y‖}
  · have hy : r ≤ ‖y‖ := h
    have h' : r⁻¹ • y ∈ {y : Pos | (1 : ℝ) ≤ ‖y‖} := by
      show (1 : ℝ) ≤ ‖r⁻¹ • y‖
      rw [hn, inv_mul_eq_div, one_le_div hr]
      exact hy
    rw [Set.indicator_of_mem h, Set.indicator_of_mem h']
    unfold mxeK4
    rw [hn]
    have hpos : 0 < ‖y‖ := lt_of_lt_of_le hr hy
    field_simp
  · have h' : r⁻¹ • y ∉ {y : Pos | (1 : ℝ) ≤ ‖y‖} := by
      show ¬ (1 : ℝ) ≤ ‖r⁻¹ • y‖
      rw [hn, inv_mul_eq_div, one_le_div hr]
      exact h
    rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h', mul_zero]

/-- The integral of `mxeKr r` is `I / r`. -/
lemma mxe_n1_integral {r : ℝ} (hr : 0 < r) : ∫ y : Pos, mxeKr r y = mxeI / r := by
  have hfun : (fun y : Pos => mxeKr r y) = fun y => (r⁻¹) ^ 4 * mxeKr 1 (r⁻¹ • y) :=
    funext fun y => mxe_n1_scale hr y
  rw [hfun, integral_const_mul]
  have hsc := MeasureTheory.Measure.integral_comp_smul (μ := (volume : Measure Pos)) (mxeKr 1) r⁻¹
  rw [RieszChaos.Geometry.finrank_pos_eq_three] at hsc
  unfold mxeI
  rw [hsc, smul_eq_mul]
  have habs : |((r⁻¹) ^ 3)⁻¹| = r ^ 3 := by
    rw [inv_pow, inv_inv, abs_of_pos (by positivity)]
  rw [habs]
  field_simp

/-- The lower integral of `mxeKr r`. -/
lemma mxe_n1_lintegral {r : ℝ} (hr : 0 < r) :
    ∫⁻ y : Pos, ENNReal.ofReal (mxeKr r y) = ENNReal.ofReal (mxeI / r) := by
  have hint : Integrable (mxeKr r) (volume : Measure Pos) := by
    have h := mxe_n1_K1_integrable.comp_smul (R := r⁻¹) (inv_ne_zero hr.ne')
    have hfun : mxeKr r = fun y => (r⁻¹) ^ 4 * mxeKr 1 (r⁻¹ • y) :=
      funext fun y => mxe_n1_scale hr y
    rw [hfun]
    exact h.const_mul _
  rw [← mxe_n1_integral hr, ← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun y => mxeKr_nonneg r y)]

end RieszChaos.ProofsB.Mxw
