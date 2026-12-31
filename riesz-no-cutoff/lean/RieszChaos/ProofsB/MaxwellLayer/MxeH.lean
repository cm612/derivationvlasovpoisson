module

public import RieszChaos.ProofsB.MaxwellLayer.MxeG

/-! # Derivatives of the Lagrangian integrals of `Y` and the push-forward identities

The derivative of `t ↦ Y(a t - b t)` for two paths, the derivative of the one-variable mean and of
the double mean of `Y` along the characteristics, and the identification of the Lagrangian
integrals with integrals against the time-`s` density. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos

namespace ProofsB.Mxw

/-- The gradient of `Y` is continuous. -/
theorem mxe_gradient_continuous {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {τ r : ℝ} (hτ : 0 < τ)
    (hr : 0 < r) (hrτ : r ≤ τ) : Continuous (gradient (Y χ τ r)) := by
  have hC1 := mxe_Y_contDiff hχ hτ hr hrτ
  have hcont : Continuous (fderiv ℝ (Y χ τ r)) := hC1.continuous_fderiv (by norm_num)
  unfold gradient
  exact (InnerProductSpace.toDual ℝ Pos).symm.continuous.comp hcont

/-- The derivative of `Y` in a direction is the inner product with its gradient. -/
theorem mxe_fderiv_apply_eq_inner {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {τ r : ℝ} (hτ : 0 < τ)
    (hr : 0 < r) (hrτ : r ≤ τ) (y w : Pos) :
    fderiv ℝ (Y χ τ r) y w = ⟪gradient (Y χ τ r) y, w⟫_ℝ := by
  unfold gradient
  rw [InnerProductSpace.toDual_symm_apply]

/-- The derivative within a set of `Y(a u - b u)` for two paths with derivatives `α` and `β`. -/
theorem mxe_Y_pair_hasDerivWithin {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {τ r : ℝ} (hτ : 0 < τ)
    (hr : 0 < r) (hrτ : r ≤ τ) {I : Set ℝ} {a b α β : ℝ → Pos} {t : ℝ}
    (ha : HasDerivWithinAt a (α t) I t) (hb : HasDerivWithinAt b (β t) I t) :
    HasDerivWithinAt (fun u => Y χ τ r (a u - b u))
      ⟪gradient (Y χ τ r) (a t - b t), α t - β t⟫_ℝ I t := by
  have hC1 := mxe_Y_contDiff hχ hτ hr hrτ
  have hd : HasFDerivAt (Y χ τ r) (fderiv ℝ (Y χ τ r) (a t - b t)) (a t - b t) :=
    ((hC1.differentiable (by norm_num)) _).hasFDerivAt
  have h := hd.comp_hasDerivWithinAt t (ha.sub hb)
  rw [← mxe_fderiv_apply_eq_inner hχ hτ hr hrτ]
  exact h

/-- Measurability of the gradient along a measurable path. -/
theorem mxe_gradient_comp_measurable {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {τ r : ℝ} (hτ : 0 < τ)
    (hr : 0 < r) (hrτ : r ≤ τ) {α : Type*} [MeasurableSpace α] {g : α → Pos}
    (hg : Measurable g) : Measurable (fun a => gradient (Y χ τ r) (g a)) :=
  (mxe_gradient_continuous hχ hτ hr hrτ).measurable.comp hg

/-- The one-variable mean along the characteristics: derivative within the interval. -/
theorem mxe_mean_hasDerivWithin {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {τ r : ℝ} (hτ : 0 < τ)
    (hr : 0 < r) (hrτ : r ≤ τ) {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovFrame 2 T f Φ) {x : ℝ → Pos} {v : ℝ → Pos}
    (hx : ∀ t ∈ profileTimeInterval T, HasDerivWithinAt x (v t) (profileTimeInterval T) t)
    (hvb : ∃ V : ℝ, ∀ t ∈ profileTimeInterval T, ‖v t‖ ≤ V) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) :
    HasDerivWithinAt (fun u => ∫ z, Y χ τ r (x u - position (Φ u 0 z)) ∂(vlasovMeasure f 0))
      (∫ z, ⟪gradient (Y χ τ r) (x s - position (Φ s 0 z)),
        v s - velocity (Φ s 0 z)⟫_ℝ ∂(vlasovMeasure f 0))
      (profileTimeInterval T) s := by
  haveI := mxe_prob_zero h
  obtain ⟨Vb, hVb⟩ := hvb
  obtain ⟨Cg, hCg0, hCg⟩ := mxe_gradient_Y_bound hχ hτ hr hrτ
  obtain ⟨E, hE0, hE⟩ := mxe_vel_bound hΦ h
  have hmp : ∀ t ∈ profileTimeInterval T, Measurable (fun z : Phase => Φ t 0 z) :=
    fun t ht => (hΦ.pushes_measure t ht).measurable
  have hPm : ∀ t ∈ profileTimeInterval T, Measurable (fun z : Phase => position (Φ t 0 z)) :=
    fun t ht => measurable_fst.comp (hmp t ht)
  have hVm : ∀ t ∈ profileTimeInterval T, Measurable (fun z : Phase => velocity (Φ t 0 z)) :=
    fun t ht => measurable_snd.comp (hmp t ht)
  have hYc : Continuous (Y χ τ r) := (mxe_Y_contDiff hχ hτ hr hrτ).continuous
  refine mxe_hasDerivWithinAt_integral (g := fun u z => Y χ τ r (x u - position (Φ u 0 z)))
    (g' := fun t z => ⟪gradient (Y χ τ r) (x t - position (Φ t 0 z)),
      v t - velocity (Φ t 0 z)⟫_ℝ) (mxe_convex_interval T) hs ?_ ?_ ?_
    (fun z => Cg * ((Vb + E) + ‖velocity z‖))
    (((integrable_const _).add (mxe_vel_integrable h)).const_mul Cg) ?_
  · intro t ht
    refine (integrable_const r⁻¹).mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
    · exact (hYc.measurable.comp (measurable_const.sub (hPm t ht))).aestronglyMeasurable
    · have := mxe_Y_abs_le hχ hτ hr hrτ (x t - position (Φ t 0 z))
      simpa [Real.norm_eq_abs] using this
  · intro z t ht
    exact mxe_Y_pair_hasDerivWithin hχ hτ hr hrτ (a := x) (b := fun u => position (Φ u 0 z))
      (α := v) (β := fun u => velocity (Φ u 0 z)) (hx t ht) (mxe_pos_hasDerivWithin hΦ ht h z)
  · intro t ht
    have hm1 : Measurable (fun z : Phase => x t - position (Φ t 0 z)) :=
      measurable_const.sub (hPm t ht)
    have hg1 := mxe_gradient_comp_measurable hχ hτ hr hrτ hm1
    have hg2 : Measurable (fun z : Phase => v t - velocity (Φ t 0 z)) :=
      measurable_const.sub (hVm t ht)
    exact (Measurable.inner (𝕜 := ℝ) hg1 hg2).aestronglyMeasurable
  · intro t ht z
    have h1 := norm_inner_le_norm (𝕜 := ℝ) (gradient (Y χ τ r) (x t - position (Φ t 0 z)))
      (v t - velocity (Φ t 0 z))
    have h2 := hCg (x t - position (Φ t 0 z))
    have h3 := norm_sub_le (v t) (velocity (Φ t 0 z))
    have h4 := hVb t ht
    have h5 := hE t ht z
    calc ‖⟪gradient (Y χ τ r) (x t - position (Φ t 0 z)), v t - velocity (Φ t 0 z)⟫_ℝ‖
        ≤ ‖gradient (Y χ τ r) (x t - position (Φ t 0 z))‖ * ‖v t - velocity (Φ t 0 z)‖ := h1
      _ ≤ Cg * ‖v t - velocity (Φ t 0 z)‖ :=
          mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ ≤ Cg * (Vb + (‖velocity z‖ + E)) := mul_le_mul_of_nonneg_left (by linarith) hCg0
      _ = Cg * ((Vb + E) + ‖velocity z‖) := by ring

end ProofsB.Mxw
end RieszChaos
