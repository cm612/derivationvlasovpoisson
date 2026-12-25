module
public import RepulsiveChaos.Fast.Metric
public import RepulsiveChaos.Fast.Passage.Kinetic

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Classical

/-- Translation of a set integral over `[0,t]` to `[α, α + t]` (as `Icc α (t + α)`). -/
theorem setIntegral_Icc_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E)
    (α t : ℝ) (ht : 0 ≤ t) :
    ∫ s in Icc 0 t, f (s + α) = ∫ s in Icc α (t + α), f s := by
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht,
    ← intervalIntegral.integral_of_le (by linarith : α ≤ t + α)]
  have h := intervalIntegral.integral_comp_add_right f α (a := 0) (b := t)
  rw [zero_add] at h
  exact h

/-- (Gap path, square-root form) Along a path in the ball on `[α, β]` satisfying the fundamental
theorem of calculus, the squared increment of `gapMetric` is bounded by the energy integral,
via `convex_gap_metric` applied to the translated path `u ↦ Z (u + α)` on `[0, β - α]`. -/
theorem gapMetric_path_sq (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : Space d → ℝ), ConvexLip φ → ∀ (center : Space d) (R κ : ℝ),
      0 < κ → κ ≤ R →
      ∀ (Z Z' : ℝ → Space d) (α β : ℝ), 0 ≤ α → α ≤ β → IntegrableOn Z' (Icc α β) →
      IntegrableOn (fun t => metricEnergy φ center R κ (Z t) (Z' t)) (Icc α β) →
      (∀ t ∈ Icc α β, Z t ∈ Metric.closedBall center R) →
      (∀ t ∈ Icc α β, Z t = Z α + ∫ s in Icc α t, Z' s) →
      ∀ ξ ∈ Metric.closedBall (0 : Space d) 1,
        (gapMetric φ center ξ (Z β) R κ - gapMetric φ center ξ (Z α) R κ) ^ 2 ≤
          C * (β - α) * ∫ t in Icc α β, metricEnergy φ center R κ (Z t) (Z' t) := by
  obtain ⟨C, hC, h⟩ := convex_gap_metric d hd
  refine ⟨C, hC, ?_⟩
  intro φ hφ center R κ hκ hκR Z Z' α β hα hαβ hI hE hball hrepr ξ hξ
  have hT : 0 ≤ β - α := sub_nonneg.mpr hαβ
  have hR : 0 ≤ R := hκ.le.trans hκR
  have hIv : IntervalIntegrable Z' volume α β :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hαβ).mpr hI
  have hIs : IntegrableOn (fun u => Z' (u + α)) (Icc 0 (β - α)) := by
    have h2 := hIv.comp_add_right α
    rw [sub_self] at h2
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp h2
  have hEv : IntervalIntegrable (fun t => metricEnergy φ center R κ (Z t) (Z' t)) volume α β :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hαβ).mpr hE
  have hEs : IntegrableOn (fun u => metricEnergy φ center R κ (Z (u + α)) (Z' (u + α)))
      (Icc 0 (β - α)) := by
    have h2 := hEv.comp_add_right α
    rw [sub_self] at h2
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp h2
  have hballs : ∀ t ∈ Icc 0 (β - α), Z (t + α) ∈ Metric.closedBall center R := fun t ht =>
    hball _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hrepr' : ∀ t ∈ Icc 0 (β - α), Z (t + α) = Z (0 + α) + ∫ s in Icc 0 t, Z' (s + α) := by
    intro t ht
    rw [zero_add, setIntegral_Icc_shift Z' α t ht.1]
    exact hrepr (t + α) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcv := ((h φ hφ center R κ (β - α) hκ hκR hT (fun u => Z (u + α)) (fun u => Z' (u + α))
    hIs hballs hrepr').2 ξ hξ 0 (β - α) le_rfl hT le_rfl)
  have hnn : 0 ≤ᵐ[volume.restrict (Icc 0 (β - α))]
      (fun u => metricEnergy φ center R κ (Z (u + α)) (Z' (u + α))) :=
    ae_of_all _ (fun u => metricEnergy_nn hd hφ center R κ hR hκ.le _ _)
  rw [← ofReal_integral_eq_lintegral_ofReal hEs hnn] at hcv
  have hsh := setIntegral_Icc_shift (fun t => metricEnergy φ center R κ (Z t) (Z' t)) α (β - α) hT
  simp only [sub_add_cancel] at hsh
  rw [hsh] at hcv
  have hI0 : 0 ≤ ∫ t in Icc α β, metricEnergy φ center R κ (Z t) (Z' t) :=
    setIntegral_nonneg measurableSet_Icc (fun t _ => metricEnergy_nn hd hφ center R κ hR hκ.le _ _)
  have hpos : 0 ≤ C * (β - α) * ∫ t in Icc α β, metricEnergy φ center R κ (Z t) (Z' t) :=
    mul_nonneg (mul_nonneg hC.le (by linarith)) hI0
  simp only [sub_add_cancel, zero_add, sub_zero] at hcv
  rw [← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_mul (mul_nonneg hC.le (by linarith)),
    ENNReal.ofReal_le_ofReal_iff hpos] at hcv
  rw [← sq_abs]
  simpa [mul_assoc] using hcv

end RepulsiveChaos
