module
public import RepulsiveChaos.Fast.Passage.Basic

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

theorem gap_sup_bound (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : Space d → ℝ), ConvexLip φ → ∀ (center : Space d) (R κ T : ℝ), 0 < κ → κ ≤ R →
      0 ≤ T → ∀ (Z Z' : ℝ → Space d), IntegrableOn Z' (Icc 0 T) →
      (∀ t ∈ Icc 0 T, Z t ∈ Metric.closedBall center R) →
      (∀ t ∈ Icc 0 T, Z t = Z 0 + ∫ s in Icc 0 t, Z' s) →
      ∀ ξ ∈ Metric.closedBall (0 : Space d) 1, ∀ α β, 0 ≤ α → α ≤ β → β ≤ T → ∀ τ₀ ∈ Icc α β, ∀ τ ∈ Icc α β,
        ENNReal.ofReal (supportGap φ center ξ (Z τ) R) ≤
          ENNReal.ofReal (2 * (κ + supportGap φ center ξ (Z τ₀) R)) +
            ENNReal.ofReal (2 * C * (β - α)) *
              ∫⁻ t in Icc α β, ENNReal.ofReal (metricEnergy φ center R κ (Z t) (Z' t)) := by
  obtain ⟨C,hC,h⟩ := convex_gap_metric d hd
  refine ⟨C,hC,?_⟩
  intro φ hφ center R κ T hκ hκR hT Z Z' hI hball hrepr ξ hξ α β hα hαβ hβ τ₀ hτ₀ τ hτ
  have hR : 0 ≤ R := hκ.le.trans hκR
  let g (t : ℝ) := gapMetric φ center ξ (Z t) R κ
  let E (t : ℝ) := ENNReal.ofReal (metricEnergy φ center R κ (Z t) (Z' t))
  have hsg (t : ℝ) (ht : t ∈ Icc α β) : 0 ≤ supportGap φ center ξ (Z t) R :=
    ((supportGap_facts hφ center hR (hball t ⟨hα.trans ht.1,ht.2.trans hβ⟩)).1 ξ hξ).1
  have hsq (t : ℝ) (ht : t ∈ Icc α β) : g t^2 = κ+supportGap φ center ξ (Z t) R := by
    unfold g gapMetric
    exact Real.sq_sqrt (add_nonneg hκ.le (hsg t ht))
  have hh (x y : ℝ) (hx : x ∈ Icc α β) (hy : y ∈ Icc α β) (hxy : x ≤ y) :
      ENNReal.ofReal |g y-g x|^2 ≤ ENNReal.ofReal (C*(β-α))*∫⁻ t in Icc α β,E t := by
    refine ((h φ hφ center R κ T hκ hκR hT Z Z' hI hball hrepr).2 ξ hξ x y (hα.trans hx.1) hxy (hy.2.trans hβ)).trans ?_
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith [hx.1,hy.2]) hC.le))
      (lintegral_mono_set (Icc_subset_Icc hx.1 hy.2))
  have hdiff : ENNReal.ofReal |g τ-g τ₀|^2 ≤ ENNReal.ofReal (C*(β-α))*∫⁻ t in Icc α β,E t := by
    rcases le_total τ₀ τ with hle|hle
    · exact hh τ₀ τ hτ₀ hτ hle
    · rw [abs_sub_comm]
      exact hh τ τ₀ hτ hτ₀ hle
  have hreal : supportGap φ center ξ (Z τ) R ≤ 2*(κ+supportGap φ center ξ (Z τ₀) R)+2*|g τ-g τ₀|^2 := by
    rw [← hsq τ₀ hτ₀,sq_abs]
    nlinarith [hsq τ hτ,sq_nonneg (g τ-2*g τ₀)]
  calc
    _ ≤ ENNReal.ofReal (2*(κ+supportGap φ center ξ (Z τ₀) R)+2*|g τ-g τ₀|^2) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (2*(κ+supportGap φ center ξ (Z τ₀) R)) + ENNReal.ofReal 2*ENNReal.ofReal |g τ-g τ₀|^2 := by
      rw [ENNReal.ofReal_add (by have hn := hsg τ₀ hτ₀; positivity) (by positivity)]
      simp only [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
      rw [ENNReal.ofReal_pow (abs_nonneg _)]
    _ ≤ _ := by
      refine (add_le_add_right (mul_le_mul_right hdiff _) _).trans_eq ?_
      rw [← mul_assoc,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
      unfold E
      congr 1 <;> ring

end RepulsiveChaos
