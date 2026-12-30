module

public import RieszChaos.ProofsB.VarSup.LossModelLimit
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace RieszChaos.ProofsB

open Filter MeasureTheory Set
open scoped Topology

/-- Rescale the encounter about its interior time and pass to the full-line limit. -/
theorem varSup_loss_dilation {α t σ C : ℝ} (ha : 1 < α) (hσ : σ ∈ Ioo 0 t)
    (F : ℝ → ℝ → ℝ) (g : ℝ → ℝ)
    (hm : ∀ r : ℝ, 0 < r → Measurable (F r))
    (hb : ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ s ∈ Icc 0 t, |F r s| ≤ C * ((r + |s - σ|) / 2) ^ (-α))
    (hl : ∀ u : ℝ, Tendsto (fun r : ℝ => r ^ α * F r (σ + r * u)) (𝓝[>] 0) (𝓝 (g u))) :
    Integrable g volume ∧
      Tendsto (fun r : ℝ => r ^ (α - 1) * ∫ s in Icc 0 t, F r s)
        (𝓝[>] 0) (𝓝 (∫ u, g u)) := by
  let G (r u : ℝ) : ℝ :=
    if 0 < r then r ^ α * (Icc 0 t).indicator (F r) (σ + r * u) else 0
  let B (u : ℝ) : ℝ := C * ((1 + |u|) / 2) ^ (-α)
  have hσ' : σ ∈ Icc 0 t := Ioo_subset_Icc_self hσ
  have hC : 0 ≤ C := by
    have h := (abs_nonneg (F 1 σ)).trans (hb 1 one_pos le_rfl σ hσ')
    exact nonneg_of_mul_nonneg_left h (Real.rpow_pos_of_pos (by positivity) _)
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r ≤ 1 := by
    have hone : ∀ᶠ r : ℝ in 𝓝 0, r ≤ 1 := Iic_mem_nhds zero_lt_one
    exact hpos.and (hone.filter_mono nhdsWithin_le_nhds)
  have hGm (r : ℝ) : AEStronglyMeasurable (G r) volume := by
    by_cases hr : 0 < r
    · simp only [G, ite_eq_left hr]
      have hm' := (hm r hr).indicator (s := Icc 0 t) measurableSet_Icc
      have hmap : Measurable (fun u : ℝ => σ + r * u) := by fun_prop
      exact (measurable_const.mul (hm'.comp hmap)).aestronglyMeasurable
    · simp only [G, ite_eq_right hr]
      exact aestronglyMeasurable_const
  have hGB (r u : ℝ) (hr : 0 < r) (hr₁ : r ≤ 1) : ‖G r u‖ ≤ B u := by
    by_cases hu : σ + r * u ∈ Icc 0 t
    · have hbase : (r + |σ + r * u - σ|) / 2 = r * ((1 + |u|) / 2) := by
        rw [show σ + r * u - σ = r * u by ring, abs_mul, abs_of_pos hr]
        ring
      have hcancel : r ^ α * (C * (r * ((1 + |u|) / 2)) ^ (-α)) = B u := by
        rw [Real.mul_rpow hr.le (by positivity)]
        calc
          r ^ α * (C * (r ^ (-α) * ((1 + |u|) / 2) ^ (-α))) =
              (r ^ α * r ^ (-α)) * B u := by unfold B; ring
          _ = B u := by rw [← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, one_mul]
      simp only [G, ite_eq_left hr, indicator_of_mem hu, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg hr.le _)]
      exact (mul_le_mul_of_nonneg_left (hb r hr hr₁ _ hu) (Real.rpow_nonneg hr.le _)).trans
        (by rw [hbase, hcancel])
    · simp only [G, ite_eq_left hr, indicator_of_notMem hu, mul_zero, norm_zero]
      unfold B
      positivity
  have hGl (u : ℝ) : Tendsto (fun r : ℝ => G r u) (𝓝[>] 0) (𝓝 (g u)) := by
    have hcont : Continuous (fun r : ℝ => σ + r * u) := by fun_prop
    have htime : ∀ᶠ r : ℝ in 𝓝[>] 0, σ + r * u ∈ Ioo 0 t := by
      have ht : Tendsto (fun r : ℝ => σ + r * u) (𝓝[>] 0) (𝓝 σ) := by
        simpa [ContinuousWithinAt] using (hcont.continuousWithinAt (s := Ioi 0) (x := 0))
      exact ht.eventually (isOpen_Ioo.mem_nhds hσ)
    refine (hl u).congr' ?_
    filter_upwards [hpos, htime] with r hr ht
    simp [G, hr, indicator_of_mem (Ioo_subset_Icc_self ht)]
  have hBi : Integrable B volume := varSup_loss_majorant ha C
  have hGlae : ∀ᵐ u ∂volume, Tendsto (fun r : ℝ => G r u) (𝓝[>] 0) (𝓝 (g u)) :=
    ae_of_all _ hGl
  have hGi : Integrable g volume := by
    refine hBi.mono' (aestronglyMeasurable_of_tendsto_ae _ hGm hGlae) ?_
    exact ae_of_all _ fun u => le_of_tendsto (hGl u).norm (hsmall.mono fun r hr => hGB r u hr.1 hr.2)
  refine ⟨hGi, ?_⟩
  have hD := tendsto_integral_filter_of_dominated_convergence B
    (Eventually.of_forall hGm) (hsmall.mono fun r hr => ae_of_all _ fun u => hGB r u hr.1 hr.2)
    hBi hGlae
  refine hD.congr' ?_
  filter_upwards [hpos] with r hr
  let f := (Icc (0 : ℝ) t).indicator (F r)
  change (∫ u : ℝ, (if 0 < r then r ^ α * f (σ + r * u) else 0)) =
    r ^ (α - 1) * ∫ s in Icc 0 t, F r s
  simp only [ite_eq_left hr, integral_const_mul]
  rw [Measure.integral_comp_mul_left (fun s : ℝ => f (σ + s)) r,
    integral_add_left_eq_self, abs_of_pos (inv_pos.mpr hr), smul_eq_mul,
    ← mul_assoc, Real.rpow_sub_one hr.ne', div_eq_mul_inv]
  rw [show (∫ s, f s) = ∫ s in Icc 0 t, F r s from integral_indicator measurableSet_Icc]

end RieszChaos.ProofsB
