module

public import RieszChaos.ProofsB.SoftReverse.SdyDefs
public import RieszChaos.ProofsB.SoftUniform.T1aSupport
public import RieszChaos.ProofsB.ECM1TimeIntegral
public import RieszChaos.ProofsB.KernelGeometry

/-! # Kernel and phase-space elementary bounds for `sdy_of_setup` (prefix `sdy_`) -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.ProofsB.SoftUniform RieszChaos.ProofsB.M6

/-- The envelope `(max |x| d)^{-2}` dominates the regularised kernel. -/
lemma sdy_norm_regKernel_le {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {d : ℝ} (hd : 0 < d) (x : Pos) :
    ‖regularisedKernel 2 χ d x‖ ≤ sdyE 2 d x := by
  have hm := m4_regKernel_min_bound hχ hd x
  have hM : 0 < max ‖x‖ d := lt_max_of_lt_right hd
  unfold sdyE
  rw [Real.rpow_neg hM.le, Real.rpow_two]
  rcases le_total ‖x‖ d with h | h
  · rw [max_eq_right h]
    calc ‖regularisedKernel 2 χ d x‖ ≤ min (d⁻¹ ^ 2) (‖x‖⁻¹ ^ 2) := hm
      _ ≤ d⁻¹ ^ 2 := min_le_left _ _
      _ = (d ^ 2)⁻¹ := inv_pow d 2
  · rw [max_eq_left h]
    have hx : 0 < ‖x‖ := lt_of_lt_of_le hd h
    calc ‖regularisedKernel 2 χ d x‖ ≤ min (d⁻¹ ^ 2) (‖x‖⁻¹ ^ 2) := hm
      _ ≤ ‖x‖⁻¹ ^ 2 := min_le_right _ _
      _ = (‖x‖ ^ 2)⁻¹ := inv_pow _ 2

/-- The envelope `(max |x| d)^{-3}` dominates the derivative of the regularised kernel, with
the constant `max (8 D) 2` where `D` is the bound of `sun_regKernel_fderiv_bound_scaled`. -/
lemma sdy_fderiv_regKernel_le {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ R : ℝ, 0 < R → ∀ x : Pos, ‖fderiv ℝ (regularisedKernel 2 χ R) x‖ ≤ D / R ^ 3)
    {d : ℝ} (hd : 0 < d) (x : Pos) :
    ‖fderiv ℝ (regularisedKernel 2 χ d) x‖ ≤ max (8 * D) 2 * sdyE 3 d x := by
  have hM : 0 < max ‖x‖ d := lt_max_of_lt_right hd
  unfold sdyE
  rw [Real.rpow_neg hM.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  by_cases hfar : 2 * d < ‖x‖
  · have hx0 : x ≠ 0 := by
      intro h
      rw [h, norm_zero] at hfar
      linarith
    have hev : regularisedKernel 2 χ d =ᶠ[𝓝 x] rieszKernel 2 := by
      have hopen : {y : Pos | 2 * d < ‖y‖} ∈ 𝓝 x :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds hfar
      filter_upwards [hopen] with y hy
      have h2 : 2 ≤ ‖y‖ / d := by
        rw [le_div_iff₀ hd]
        linarith
      rw [regularisedKernel_of_pos hd, hχ.eq_zero _ h2, sub_zero, one_smul]
    rw [hev.fderiv_eq]
    have h1 := RieszChaos.Geometry.norm_fderiv_rieszKernel_le_of_one_le (α := 2) (by norm_num) hx0
    have e : ‖x‖ ^ (-(1 + (2 : ℝ))) = (‖x‖ ^ 3)⁻¹ := by
      rw [show -(1 + (2 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (norm_nonneg _),
        Real.rpow_natCast]
    have hmax : max ‖x‖ d = ‖x‖ := max_eq_left (by linarith)
    rw [hmax]
    calc ‖fderiv ℝ (rieszKernel 2) x‖ ≤ 2 * ‖x‖ ^ (-(1 + (2 : ℝ))) := h1
      _ = 2 * (‖x‖ ^ 3)⁻¹ := by rw [e]
      _ ≤ max (8 * D) 2 * (‖x‖ ^ 3)⁻¹ :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · have hM2 : max ‖x‖ d ≤ 2 * d := max_le (by linarith) (by linarith)
    have hMd : d ≤ max ‖x‖ d := le_max_right _ _
    have hM3 : (max ‖x‖ d) ^ 3 ≤ 8 * d ^ 3 := by
      calc (max ‖x‖ d) ^ 3 ≤ (2 * d) ^ 3 := pow_le_pow_left₀ hM.le hM2 3
        _ = 8 * d ^ 3 := by ring
    have hinv : (8 * d ^ 3)⁻¹ ≤ ((max ‖x‖ d) ^ 3)⁻¹ :=
      (inv_le_inv₀ (by positivity) (by positivity)).mpr hM3
    have key : (d ^ 3)⁻¹ = 8 * (8 * d ^ 3)⁻¹ := by
      field_simp
    calc ‖fderiv ℝ (regularisedKernel 2 χ d) x‖ ≤ D / d ^ 3 := hD d hd x
      _ = D * (d ^ 3)⁻¹ := div_eq_mul_inv _ _
      _ = (8 * D) * (8 * d ^ 3)⁻¹ := by rw [key]; ring
      _ ≤ (8 * D) * ((max ‖x‖ d) ^ 3)⁻¹ :=
        mul_le_mul_of_nonneg_left hinv (by linarith)
      _ ≤ max (8 * D) 2 * ((max ‖x‖ d) ^ 3)⁻¹ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- The distance of two phase points `(x, 0)`, `(y, 0)` is the distance of `x`, `y`. -/
lemma sdy_phaseDist_zero (x y : Pos) : phaseDist (x, 0) (y, 0) = ‖x - y‖ := by
  simp only [phaseDist, phaseNorm, phaseNormSq, Prod.mk_sub_mk, sub_zero, norm_zero]
  rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (norm_nonneg _)]

/-- The Euclidean phase distance is at most twice the sup-distance. -/
lemma sdy_phaseDist_le_two (z z' : Phase) : phaseDist z z' ≤ 2 * dist z z' := by
  have hdist : dist z z' = max ‖z.1 - z'.1‖ ‖z.2 - z'.2‖ := by
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
  have ha : ‖z.1 - z'.1‖ ≤ dist z z' := hdist ▸ le_max_left _ _
  have hb : ‖z.2 - z'.2‖ ≤ dist z z' := hdist ▸ le_max_right _ _
  have h0 : 0 ≤ dist z z' := dist_nonneg
  unfold phaseDist phaseNorm phaseNormSq
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  simp only [Prod.fst_sub, Prod.snd_sub]
  nlinarith [norm_nonneg (z.1 - z'.1), norm_nonneg (z.2 - z'.2)]

/-- The position projection is `dist`-Lipschitz. -/
lemma sdy_norm_position_sub_le (a b : Phase) : ‖position a - position b‖ ≤ dist a b := by
  rw [Prod.dist_eq, dist_eq_norm]
  exact le_max_left _ _

end RieszChaos.ProofsB
