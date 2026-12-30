module

public import RieszChaos.ProofsB.VarSup.Cycle
public import RieszChaos.ProofsB.VarSup.Weight

/-! # Three time differences suffice in a cycle of four kernels -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Function Set
open scoped ENNReal

/-- Row and two-edge estimates on the physical interval. -/
structure VarSupRows {X : Type} [MeasurableSpace X] (μ : Measure X)
    (K : ℝ → X → X → ℝ≥0∞) (α T : ℝ) (R : ℝ≥0∞) : Prop where
  meas : Measurable (fun p : ℝ × X × X => K p.1 p.2.1 p.2.2)
  symm : ∀ s x y, K s x y = K s y x
  row : ∀ s ∈ Icc 0 T, ∀ x, (∫⁻ y, K s x y ∂μ) ≤ R
  pair : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ x z,
    (∫⁻ y, K s x y * K t y z ∂μ) ≤ R * varSupWeight α s t

theorem varSupWeight_cube (α s t : ℝ) :
    varSupWeight α s t = varSupWeight (α/3) s t ^ 3 := by
  unfold varSupWeight
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  congr 1
  norm_num

private theorem varSup_three {M R x y z : ℝ≥0∞}
    (hx : M ≤ R * x^3 * (R*R)) (hy : M ≤ R * y^3 * (R*R))
    (hz : M ≤ R * z^3 * (R*R)) : M ≤ R^3 * (x*y*z) := by
  let w := min x (min y z)
  have hw : M ≤ R * w^3 * (R*R) := by
    unfold w
    simp only [min_def]
    split_ifs <;> assumption
  have h₁ : w ≤ x := min_le_left _ _
  have h₂ : w ≤ y := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : w ≤ z := (min_le_right _ _).trans (min_le_right _ _)
  refine hw.trans ?_
  rw [show R * w^3 * (R*R) = R^3 * (w*w*w) by ring]
  gcongr

theorem varSupCycle_bound {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {K : ℝ → X → X → ℝ≥0∞} {α T : ℝ} {R : ℝ≥0∞} (h : VarSupRows μ K α T R)
    {s t u v : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hu : u ∈ Icc 0 T) (hv : v ∈ Icc 0 T) :
    varSupCycle μ (K s) (K t) (K u) (K v) ≤ R^3 *
      (varSupWeight (α/3) s t * varSupWeight (α/3) t u * varSupWeight (α/3) u v) := by
  have hm (r) : Measurable (uncurry (K r)) := h.meas.comp (measurable_const.prodMk measurable_id)
  have hb (a b c d : ℝ) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
      (hc : c ∈ Icc 0 T) (hd : d ∈ Icc 0 T) :
      varSupCycle μ (K a) (K b) (K c) (K d) ≤ R * varSupWeight (α/3) a b ^ 3 * (R*R) := by
    rw [← varSupWeight_cube]
    exact varSupCycle_le μ _ _ _ _ (hm a) (hm b) (hm c) (hm d) _ _
      (h.pair a ha b hb) (fun w => by simp_rw [h.symm c _ w]; exact h.row c hc w) (h.row d hd)
  have h₁ := varSupCycle_rotate μ _ _ _ _ (hm s) (hm t) (hm u) (hm v)
  have h₂ := varSupCycle_rotate μ _ _ _ _ (hm t) (hm u) (hm v) (hm s)
  exact varSup_three (hb s t u v hs ht hu hv) (h₁.le.trans (hb t u v s ht hu hv hs))
    ((h₁.trans h₂).le.trans (hb u v s t hu hv hs ht))

end RieszChaos.ProofsB
