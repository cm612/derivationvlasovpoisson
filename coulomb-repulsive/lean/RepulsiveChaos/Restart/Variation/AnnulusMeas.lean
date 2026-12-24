module

public import RepulsiveChaos.Restart.Variation.VisitMeas

@[expose] public section
namespace RepulsiveChaos
open CoulombCutoff MeasureTheory Set
open scoped Topology ENNReal

/-- Joint measurability of the clamped annulus integrand in `((z, z', w), u)`. -/
lemma annulus_integrand_measurable {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) {a b t : ℝ} (ha : a ∈ paddedWindow T pad)
    (hb : b ∈ paddedWindow T pad) (hab : a ≤ b) (ht : t ∈ paddedWindow T pad)
    (ball r ell : ℝ) :
    Measurable (fun p : (Phase × Phase × ℝ) × ℝ =>
      if |‖(φ (max a (min b (t + p.2))) t p.1.1).1 - (φ (max a (min b (t + p.2))) t p.1.2.1).1‖ - r|
            ≤ ball * r * p.1.2.2 ∧
          ‖(φ (max a (min b (t + p.2))) t p.1.1).1 - (φ (max a (min b (t + p.2))) t p.1.2.1).1‖
            ≤ ball * r then
        ell + min 1 (r + ‖(φ (max a (min b (t + p.2))) t p.1.1).2
          - (φ (max a (min b (t + p.2))) t p.1.2.1).2‖)
      else 0) := by
  have hA := clampFlow_comp hφ ha hb hab ht (fun p : (Phase × Phase × ℝ) × ℝ => p.2)
    continuous_snd (fun p => p.1.1) (continuous_fst.fst)
  have hB := clampFlow_comp hφ ha hb hab ht (fun p : (Phase × Phase × ℝ) × ℝ => p.2)
    continuous_snd (fun p => p.1.2.1) (continuous_fst.snd.fst)
  have hn : Measurable (fun p : (Phase × Phase × ℝ) × ℝ =>
      ‖(φ (max a (min b (t + p.2))) t p.1.1).1 - (φ (max a (min b (t + p.2))) t p.1.2.1).1‖) :=
    ((hA.fst.sub hB.fst).norm).measurable
  have hn2 : Measurable (fun p : (Phase × Phase × ℝ) × ℝ =>
      ‖(φ (max a (min b (t + p.2))) t p.1.1).2 - (φ (max a (min b (t + p.2))) t p.1.2.1).2‖) :=
    ((hA.snd.sub hB.snd).norm).measurable
  have hw : Measurable (fun p : (Phase × Phase × ℝ) × ℝ => p.1.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_fst)
  have hd : Measurable (fun p : (Phase × Phase × ℝ) × ℝ =>
      |‖(φ (max a (min b (t + p.2))) t p.1.1).1 - (φ (max a (min b (t + p.2))) t p.1.2.1).1‖ - r|) :=
    (hn.sub measurable_const).abs
  have hS1 : MeasurableSet {p : (Phase × Phase × ℝ) × ℝ |
      |‖(φ (max a (min b (t + p.2))) t p.1.1).1 - (φ (max a (min b (t + p.2))) t p.1.2.1).1‖ - r|
        ≤ ball * r * p.1.2.2} :=
    measurableSet_le hd (measurable_const.mul hw)
  have hS2 : MeasurableSet {p : (Phase × Phase × ℝ) × ℝ |
      ‖(φ (max a (min b (t + p.2))) t p.1.1).1 - (φ (max a (min b (t + p.2))) t p.1.2.1).1‖
        ≤ ball * r} := measurableSet_le hn measurable_const
  have hset : MeasurableSet {p : (Phase × Phase × ℝ) × ℝ |
      |‖(φ (max a (min b (t + p.2))) t p.1.1).1 - (φ (max a (min b (t + p.2))) t p.1.2.1).1‖ - r|
          ≤ ball * r * p.1.2.2 ∧
        ‖(φ (max a (min b (t + p.2))) t p.1.1).1 - (φ (max a (min b (t + p.2))) t p.1.2.1).1‖
          ≤ ball * r} := hS1.inter hS2
  have hΦ : Continuous (fun x : ℝ => ell + min 1 (r + x)) := by fun_prop
  have hc1 : Measurable (fun p : (Phase × Phase × ℝ) × ℝ => ell + min 1 (r +
      ‖(φ (max a (min b (t + p.2))) t p.1.1).2 - (φ (max a (min b (t + p.2))) t p.1.2.1).2‖)) :=
    hΦ.measurable.comp hn2
  exact Measurable.ite hset hc1 measurable_const

/-- Joint measurability of the lag integral of the clamped annulus integrand in `(z, z', w)`. -/
lemma annulus_lag_integral_measurable {T pad : ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) {a b t : ℝ} (ha : a ∈ paddedWindow T pad)
    (hb : b ∈ paddedWindow T pad) (hab : a ≤ b) (ht : t ∈ paddedWindow T pad)
    (ball r ell lo hi : ℝ) :
    Measurable (fun q : Phase × Phase × ℝ => ∫ u in Icc lo hi,
      (if |‖(φ (max a (min b (t + u))) t q.1).1 - (φ (max a (min b (t + u))) t q.2.1).1‖ - r|
            ≤ ball * r * q.2.2 ∧
          ‖(φ (max a (min b (t + u))) t q.1).1 - (φ (max a (min b (t + u))) t q.2.1).1‖
            ≤ ball * r then
        ell + min 1 (r + ‖(φ (max a (min b (t + u))) t q.1).2
          - (φ (max a (min b (t + u))) t q.2.1).2‖)
      else 0)) := by
  have hF := (annulus_integrand_measurable hφ ha hb hab ht ball r ell).stronglyMeasurable
  have hI := hF.integral_prod_right' (ν := volume.restrict (Icc lo hi))
  exact hI.measurable

end RepulsiveChaos
