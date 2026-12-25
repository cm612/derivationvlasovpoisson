module

public import RieszChaos.Proofs.SchurOperator

/-!
# Integration by parts in the velocity variable (static error, step C1)

For a `C¹` function `q` on phase space with bounded value and bounded velocity gradient, and a
measurable vector field `a` on position space with `∫ ‖a(x)‖ dμ < ∞`, the velocity integration by
parts for the one-particle measure `μ = f_s dz` reads
`∫ ⟪∇_v q(w), a(x_w)⟫ dμ(w) = -∫ q(w) ⟪ψ(w), a(x_w)⟫ dμ(w)`, where `ψ = ∇_v log f`.
The proof is Fubini in `(x, v)` followed by Mathlib's one-dimensional-line integration by parts
in `v` for each fixed `x`.
-/

@[expose] public section

open MeasureTheory Finset

namespace RieszChaos.Proofs

/-- The inner product with a gradient is the directional derivative. -/
theorem be_inner_gradient (u : Pos → ℝ) (v a : Pos) :
    inner ℝ (gradient u v) a = fderiv ℝ u v a := by
  unfold gradient
  rw [InnerProductSpace.toDual_symm_apply]

/-- The derivative of a slice in the velocity variable is the phase derivative in the direction
`(0, a)`. -/
theorem be_fderiv_slice {F : Phase → ℝ} (hF : Differentiable ℝ F) (x v a : Pos) :
    fderiv ℝ (fun u : Pos => F (x, u)) v a = fderiv ℝ F (x, v) (0, a) := by
  have h := ((hF (x, v)).hasFDerivAt.comp v (hasFDerivAt_prodMk_right x v)).fderiv
  have e : (fun u : Pos => F (x, u)) = F ∘ (fun u : Pos => (x, u)) := rfl
  rw [e, h]
  simp

/-- Measurability of `w ↦ ∂_{(0, a(x_w))} G(w)` for a differentiable `G` and a measurable `a`. -/
theorem be_measurable_fderiv_apply {G : Phase → ℝ} {a : Pos → Pos} (ha : Measurable a) :
    Measurable (fun w : Phase => fderiv ℝ G w (0, a w.1)) := by
  have hΦ : Continuous (fun p : (Phase →L[ℝ] ℝ) × Phase => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact hΦ.measurable.comp (Measurable.prodMk (measurable_fderiv (𝕜 := ℝ) (f := G)) (measurable_const.prodMk (ha.comp measurable_fst)))

/-- Integrability from a linear majorant by an integrable function. -/
theorem be_integrable_of_le {g φ : Pos → ℝ} {M : ℝ} (hφ : Integrable φ)
    (hm : AEStronglyMeasurable g (volume : Measure Pos)) (hb : ∀ v, ‖g v‖ ≤ M * φ v) :
    Integrable g (volume : Measure Pos) :=
  (hφ.const_mul M).mono' hm (Filter.Eventually.of_forall fun v => hb v)

/-- One-dimensional integration by parts in `v` for a fixed position `x` (Mathlib's lemma in the
direction `a`, applied to the slices `v ↦ f_s(x, v)` and `v ↦ q(x, v)`). -/
theorem be_slice_ibp {φ u : Pos → ℝ} (a : Pos) (hφ : ∀ v, DifferentiableAt ℝ φ v)
    (hu : ∀ v, DifferentiableAt ℝ u v)
    (h1 : Integrable (fun v => fderiv ℝ φ v a * u v) (volume : Measure Pos))
    (h2 : Integrable (fun v => φ v * fderiv ℝ u v a) (volume : Measure Pos))
    (h3 : Integrable (fun v => φ v * u v) (volume : Measure Pos)) :
    ∫ v, φ v * fderiv ℝ u v a = -∫ v, fderiv ℝ φ v a * u v :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3 (fun v _ => hφ v)
    (fun v _ => hu v)

/-- **C1, integration by parts in velocity.** For `q` of class `C¹` with `|q| ≤ C` and
`‖∇_v q‖ ≤ C`, and a measurable position field `a` with `∫ ‖a(x_w)‖ dμ(w) < ∞`,
`∫ ⟪∇_v q(w), a(x_w)⟫ dμ(w) = -∫ q(w) ⟪ψ(w), a(x_w)⟫ dμ(w)`, where `μ = f_s dz`. -/
theorem be_ibp {α T : ℝ} {f : ℝ → Phase → ℝ} (h : BaseProfile α T f) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) {q : Phase → ℝ} (hq : ContDiff ℝ 1 q) {C : ℝ}
    (hqb : ∀ z : Phase, |q z| ≤ C)
    (hqg : ∀ z : Phase, ‖gradient (fun v : Pos => q (z.1, v)) z.2‖ ≤ C)
    {a : Pos → Pos} (ha : Measurable a)
    (haI : Integrable (fun w : Phase => ‖a w.1‖) (vlasovMeasure f s)) :
    ∫ w, inner ℝ (gradient (fun v : Pos => q (w.1, v)) w.2) (a w.1) ∂(vlasovMeasure f s)
      = -∫ w, q w * inner ℝ (velocityScore f s w) (a w.1) ∂(vlasovMeasure f s) := by
  obtain ⟨B, hB0, hB⟩ := pr_score_bound h.toC2
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hqb 0)
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (f s) := h.schwartz.contDiff s hs
  have hfc : Continuous (f s) := hcd.continuous
  have hfd : Continuous (fderiv ℝ (f s)) := hcd.continuous_fderiv (by simp)
  have hfdiff : Differentiable ℝ (f s) := hcd.differentiable (by simp)
  have hqdiff : Differentiable ℝ q := hq.differentiable (by simp)
  have hqc : Continuous q := hq.continuous
  have hfpos : ∀ w, 0 < f s w := fun w => h.positive s hs w
  have hDq : ∀ w : Phase, inner ℝ (gradient (fun v : Pos => q (w.1, v)) w.2) (a w.1)
      = fderiv ℝ q w (0, a w.1) := by
    intro w
    rw [be_inner_gradient, be_fderiv_slice hqdiff]
  have hψ : ∀ w : Phase, f s w * inner ℝ (velocityScore f s w) (a w.1)
      = fderiv ℝ (f s) w (0, a w.1) := fun w => pr_score_inner h.toC2 hs w (a w.1)
  have hqa : ∀ w : Phase, ‖fderiv ℝ q w (0, a w.1)‖ ≤ C * ‖a w.1‖ := by
    intro w
    rw [← hDq w]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hqg w) (norm_nonneg _))
  have hψa : ∀ w : Phase, ‖inner ℝ (velocityScore f s w) (a w.1)‖ ≤ B * ‖a w.1‖ := fun w =>
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hB s hs w) (norm_nonneg _))
  have hDf : ∀ w : Phase, ‖fderiv ℝ (f s) w (0, a w.1)‖ ≤ f s w * (B * ‖a w.1‖) := by
    intro w
    rw [← hψ w, norm_mul, Real.norm_of_nonneg (hfpos w).le]
    exact mul_le_mul_of_nonneg_left (hψa w) (hfpos w).le
  have hm1 : Measurable (fun w : Phase => fderiv ℝ q w (0, a w.1)) :=
    be_measurable_fderiv_apply ha
  have hm2 : Measurable (fun w : Phase => fderiv ℝ (f s) w (0, a w.1)) :=
    be_measurable_fderiv_apply ha
  have hfa : Integrable (fun w : Phase => f s w * ‖a w.1‖) (volume : Measure Phase) := by
    have := (pr_vlasov_integrable h.toC2 hs (fun w : Phase => ‖a w.1‖)).1 haI
    simpa [smul_eq_mul] using this
  have hG1 : Integrable (fun w : Phase => f s w * fderiv ℝ q w (0, a w.1))
      (volume : Measure Phase) := by
    refine (hfa.const_mul C).mono' (hfc.measurable.mul hm1).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hfpos w).le]
    calc f s w * ‖fderiv ℝ q w (0, a w.1)‖ ≤ f s w * (C * ‖a w.1‖) :=
          mul_le_mul_of_nonneg_left (hqa w) (hfpos w).le
      _ = C * (f s w * ‖a w.1‖) := by ring
  have hG2 : Integrable (fun w : Phase => q w * fderiv ℝ (f s) w (0, a w.1))
      (volume : Measure Phase) := by
    refine ((hfa.const_mul (C * B))).mono' (hqc.measurable.mul hm2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    calc |q w| * ‖fderiv ℝ (f s) w (0, a w.1)‖ ≤ C * (f s w * (B * ‖a w.1‖)) :=
          mul_le_mul (hqb w) (hDf w) (norm_nonneg _) hC0
      _ = C * B * (f s w * ‖a w.1‖) := by ring
  have hslice : ∀ x : Pos, ∫ v : Pos, f s (x, v) * fderiv ℝ q (x, v) (0, a x)
      = -∫ v : Pos, q (x, v) * fderiv ℝ (f s) (x, v) (0, a x) := by
    intro x
    have hpr : ∀ v : Pos, DifferentiableAt ℝ (fun u : Pos => ((x, u) : Phase)) v :=
      fun v => (differentiableAt_const x).prodMk differentiableAt_id
    have hφd : ∀ v : Pos, DifferentiableAt ℝ (fun u : Pos => f s (x, u)) v :=
      fun v => (hfdiff (x, v)).comp v (hpr v)
    have hud : ∀ v : Pos, DifferentiableAt ℝ (fun u : Pos => q (x, u)) v :=
      fun v => (hqdiff (x, v)).comp v (hpr v)
    have eq_q : ∀ v : Pos, fderiv ℝ q (x, v) (0, a x)
        = fderiv ℝ (fun u : Pos => q (x, u)) v (a x) :=
      fun v => (be_fderiv_slice hqdiff x v (a x)).symm
    have eq_f : ∀ v : Pos, fderiv ℝ (f s) (x, v) (0, a x)
        = fderiv ℝ (fun u : Pos => f s (x, u)) v (a x) :=
      fun v => (be_fderiv_slice hfdiff x v (a x)).symm
    have hφcd : ContDiff ℝ (⊤ : ℕ∞) (fun u : Pos => f s (x, u)) :=
      hcd.comp (contDiff_const.prodMk contDiff_id)
    have hucd : ContDiff ℝ 1 (fun u : Pos => q (x, u)) :=
      hq.comp (contDiff_const.prodMk contDiff_id)
    have hφI : Integrable (fun v : Pos => f s (x, v)) (volume : Measure Pos) :=
      h.classical.spatialDensity_integrable s hs x
    have hφc : Continuous (fun v : Pos => f s (x, v)) :=
      hfc.comp (continuous_const.prodMk continuous_id)
    have huc : Continuous (fun v : Pos => q (x, v)) :=
      hqc.comp (continuous_const.prodMk continuous_id)
    have hdφ_c : Continuous (fun v : Pos => fderiv ℝ (fun u : Pos => f s (x, u)) v (a x)) :=
      (hφcd.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdu_c : Continuous (fun v : Pos => fderiv ℝ (fun u : Pos => q (x, u)) v (a x)) :=
      (hucd.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdφ_bd : ∀ v : Pos, ‖fderiv ℝ (fun u : Pos => f s (x, u)) v (a x)‖
        ≤ f s (x, v) * (B * ‖a x‖) := by
      intro v
      rw [← eq_f v]
      exact hDf (x, v)
    have hdu_bd : ∀ v : Pos, ‖fderiv ℝ (fun u : Pos => q (x, u)) v (a x)‖ ≤ C * ‖a x‖ := by
      intro v
      rw [← eq_q v]
      exact hqa (x, v)
    have h1 : Integrable (fun v : Pos => fderiv ℝ (fun u : Pos => f s (x, u)) v (a x)
        * q (x, v)) (volume : Measure Pos) := by
      refine be_integrable_of_le (M := C * (B * ‖a x‖)) hφI
        (hdφ_c.mul huc).aestronglyMeasurable (fun v => ?_)
      rw [norm_mul]
      calc ‖fderiv ℝ (fun u : Pos => f s (x, u)) v (a x)‖ * ‖q (x, v)‖
          ≤ (f s (x, v) * (B * ‖a x‖)) * C := by
            rw [Real.norm_eq_abs]
            exact mul_le_mul (hdφ_bd v) (hqb (x, v)) (norm_nonneg _)
              (mul_nonneg (hfpos _).le (mul_nonneg hB0 (norm_nonneg _)))
        _ = C * (B * ‖a x‖) * f s (x, v) := by ring
    have h2 : Integrable (fun v : Pos => f s (x, v)
        * fderiv ℝ (fun u : Pos => q (x, u)) v (a x)) (volume : Measure Pos) := by
      refine be_integrable_of_le (M := C * ‖a x‖) hφI
        (hφc.mul hdu_c).aestronglyMeasurable (fun v => ?_)
      rw [norm_mul, Real.norm_of_nonneg (hfpos _).le]
      calc f s (x, v) * ‖fderiv ℝ (fun u : Pos => q (x, u)) v (a x)‖
          ≤ f s (x, v) * (C * ‖a x‖) := mul_le_mul_of_nonneg_left (hdu_bd v) (hfpos _).le
        _ = C * ‖a x‖ * f s (x, v) := by ring
    have h3 : Integrable (fun v : Pos => f s (x, v) * q (x, v)) (volume : Measure Pos) := by
      refine be_integrable_of_le (M := C) hφI (hφc.mul huc).aestronglyMeasurable (fun v => ?_)
      rw [norm_mul, Real.norm_of_nonneg (hfpos _).le]
      calc f s (x, v) * ‖q (x, v)‖ ≤ f s (x, v) * C := by
            rw [Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hqb _) (hfpos _).le
        _ = C * f s (x, v) := by ring
    have key := be_slice_ibp (a x) hφd hud h1 h2 h3
    simp only [eq_q, eq_f]
    rw [key]
    congr 1
    congr 1
    funext v
    ring
  have hLHS : ∫ w : Phase, f s w * fderiv ℝ q w (0, a w.1)
      = ∫ x : Pos, ∫ v : Pos, f s (x, v) * fderiv ℝ q (x, v) (0, a x) := by
    rw [Measure.volume_eq_prod]
    exact integral_prod _ (by rw [← Measure.volume_eq_prod]; exact hG1)
  have hRHS : ∫ w : Phase, q w * fderiv ℝ (f s) w (0, a w.1)
      = ∫ x : Pos, ∫ v : Pos, q (x, v) * fderiv ℝ (f s) (x, v) (0, a x) := by
    rw [Measure.volume_eq_prod]
    exact integral_prod _ (by rw [← Measure.volume_eq_prod]; exact hG2)
  have hL : ∫ w, inner ℝ (gradient (fun v : Pos => q (w.1, v)) w.2) (a w.1)
      ∂(vlasovMeasure f s) = ∫ w : Phase, f s w * fderiv ℝ q w (0, a w.1) := by
    simp only [hDq]
    rw [pr_vlasov_integral h.toC2 hs (fun w : Phase => fderiv ℝ q w (0, a w.1))]
    simp only [smul_eq_mul]
  have hR : ∫ w, q w * inner ℝ (velocityScore f s w) (a w.1) ∂(vlasovMeasure f s)
      = ∫ w : Phase, q w * fderiv ℝ (f s) w (0, a w.1) := by
    rw [pr_vlasov_integral h.toC2 hs (fun w : Phase => q w * inner ℝ (velocityScore f s w) (a w.1))]
    congr 1
    funext w
    simp only [smul_eq_mul]
    rw [← hψ w]
    ring
  rw [hL, hR, hLHS, hRHS]
  calc ∫ x : Pos, ∫ v : Pos, f s (x, v) * fderiv ℝ q (x, v) (0, a x)
      = ∫ x : Pos, -∫ v : Pos, q (x, v) * fderiv ℝ (f s) (x, v) (0, a x) :=
        integral_congr_ae (Filter.Eventually.of_forall hslice)
    _ = -∫ x : Pos, ∫ v : Pos, q (x, v) * fderiv ℝ (f s) (x, v) (0, a x) := integral_neg _

end RieszChaos.Proofs
