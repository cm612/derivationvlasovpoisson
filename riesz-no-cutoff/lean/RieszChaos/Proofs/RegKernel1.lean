module

public import RieszChaos.Proofs.RegBackward1
public import RieszChaos.ProofsB.RieszFlowPotential
public import RieszChaos.Proofs.Centring

/-!
# Regularised kernel and field: smoothness and derivative bounds (JOB 1a, 1b)

* `K^R = regularisedKernel α χ R` is `C¹` on the whole space, vanishes on the closed
  ball of radius `R`, equals the Riesz kernel outside `2R`, and has bounded derivative.
* The regularised field `E^R_t(x) = ∫ ρ_t(y) K^R(x - y) dy` is `C¹` in `x`, with derivative
  `∫ ρ_t(y) DK^R(x - y) dy`, which is bounded by one and jointly continuous in `(t, x)`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace
open RieszChaos RieszChaos.ProofsB

namespace RieszChaos.Proofs

/-- The regularised kernel vanishes on the closed ball of radius `R` (TeX 391–393). -/
lemma rk_regKernel_eq_zero_of_norm_le {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ}
    (hR : 0 < R) {x : Pos} (hx : ‖x‖ ≤ R) : regularisedKernel α χ R x = 0 := by
  rw [regularisedKernel_of_pos hR,
    hχ.one_of_mem_Icc (div_nonneg (norm_nonneg _) hR.le) ((div_le_one hR).2 hx),
    sub_self, zero_smul]

/-- The regularised kernel is `C¹` at every point (TeX 391–393). -/
lemma rk_regKernel_contDiffAt {α : ℝ} (hα : 1 < α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {R : ℝ} (hR : 0 < R) (x : Pos) : ContDiffAt ℝ 1 (regularisedKernel α χ R) x := by
  by_cases hx : ‖x‖ < R
  · have hev : regularisedKernel α χ R =ᶠ[𝓝 x] fun _ => (0 : Pos) := by
      have hopen : {y : Pos | ‖y‖ < R} ∈ 𝓝 x :=
        (isOpen_lt continuous_norm continuous_const).mem_nhds hx
      filter_upwards [hopen] with y hy
      exact rk_regKernel_eq_zero_of_norm_le hχ hR hy.le
    exact (contDiffAt_const (c := (0 : Pos))).congr_of_eventuallyEq hev
  · have hx0 : x ≠ 0 := by
      intro h
      subst h
      simp at hx
      linarith
    have hpos : 0 < ‖x‖ / R := div_pos (norm_pos_iff.2 hx0) hR
    have hc : ContDiffAt ℝ 1 (fun y : Pos => χ (‖y‖ / R)) x := by
      have h1 : ContDiffAt ℝ (⊤ : ℕ∞) χ (‖x‖ / R) :=
        hχ.contDiffOn.contDiffAt (Ici_mem_nhds hpos)
      exact (h1.comp x ((contDiffAt_norm ℝ hx0).div_const R)).of_le (by exact_mod_cast le_top)
    have hfun : regularisedKernel α χ R =ᶠ[𝓝 x]
        fun y : Pos => (1 - χ (‖y‖ / R)) • rieszKernel α y := by
      refine Filter.Eventually.of_forall fun y => ?_
      exact regularisedKernel_of_pos hR y
    refine ContDiffAt.congr_of_eventuallyEq ?_ hfun
    exact (contDiffAt_const.sub hc).smul (contDiffAt_rieszKernel_one hα hx0)

/-- The regularised kernel is globally `C¹` (TeX 391–393). -/
lemma rk_regKernel_contDiff {α : ℝ} (hα : 1 < α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {R : ℝ} (hR : 0 < R) : ContDiff ℝ 1 (regularisedKernel α χ R) :=
  contDiff_iff_contDiffAt.2 (rk_regKernel_contDiffAt hα hχ hR)

/-- The regularised kernel coincides with the Riesz kernel outside `2R`. -/
lemma rk_regKernel_eq_riesz_of_two_mul_le {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {R : ℝ} (hR : 0 < R) {x : Pos} (hx : 2 * R ≤ ‖x‖) :
    regularisedKernel α χ R x = rieszKernel α x := by
  rw [regularisedKernel_of_pos hR, hχ.zero_of_mem_Ici (r := ‖x‖ / R), sub_zero, one_smul]
  rw [le_div_iff₀ hR]
  linarith

/-- The derivative of the regularised kernel is bounded on `Pos` (TeX 391–393). -/
lemma rk_regKernel_fderiv_bound {α : ℝ} (hα : 1 < α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {R : ℝ} (hR : 0 < R) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x : Pos, ‖fderiv ℝ (regularisedKernel α χ R) x‖ ≤ D := by
  have hK := rk_regKernel_contDiff hα hχ hR
  have hcont : Continuous (fderiv ℝ (regularisedKernel α χ R)) :=
    hK.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Pos) (2 * R)).exists_bound_of_continuousOn
    hcont.continuousOn
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 0 (Metric.mem_closedBall_self (by positivity)))
  have hB : 0 ≤ (2 + α) * (2 * R) ^ (-(1 + α)) := by positivity
  refine ⟨max C ((2 + α) * (2 * R) ^ (-(1 + α))), le_max_of_le_left hC0, fun x => ?_⟩
  by_cases hx : ‖x‖ ≤ 2 * R
  · refine le_trans (hC x ?_) (le_max_left _ _)
    simpa [Metric.mem_closedBall, dist_zero_right] using hx
  · push Not at hx
    have hx0 : x ≠ 0 := by
      intro h
      subst h
      simp at hx
      linarith
    have hev : regularisedKernel α χ R =ᶠ[𝓝 x] rieszKernel α := by
      have hopen : {y : Pos | 2 * R < ‖y‖} ∈ 𝓝 x :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds hx
      filter_upwards [hopen] with y hy
      exact rk_regKernel_eq_riesz_of_two_mul_le hχ hR hy.le
    rw [hev.fderiv_eq]
    refine le_trans (norm_fderiv_rieszKernel_le hα hx0) (le_trans ?_ (le_max_right _ _))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hx.le (by linarith)

end RieszChaos.Proofs

end
