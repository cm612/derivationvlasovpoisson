module

public import RieszChaos.ProofsB.VarSup.ProjectionMoving
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Filter
open scoped Topology

private theorem varSup_projection_weight_continuous {d : ℕ}
    (H : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ) :
    Continuous (fun p : ℝ × (Fin d → ℝ) => Real.exp (-p.1) * H (WithLp.toLp 2 p.2)) :=
  (Real.continuous_exp.comp continuous_fst.neg).mul
    ((H.continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ))).comp continuous_snd)

/-- A clipped overlap test for two likelihoods converges along moving
deterministic observation times. -/
theorem varSup_projection_test {d : ℕ} {I : Type*} [MetricSpace I] [CompactSpace I]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {X : ∀ n, Ω n → C(I, (Fin d → ℝ) × ℝ)}
    {Y : Ω' → C(I, (Fin d → ℝ) × ℝ)}
    (h : TendstoInDistribution X atTop Y μ ν)
    (s t : ℕ → I) (a b : I) (hs : Tendsto s atTop (𝓝 a)) (ht : Tendsto t atTop (𝓝 b))
    (H : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ)
    (hH : ∀ x, 0 ≤ H x) {K : ℝ} (hK : 0 < K) :
    Tendsto (fun n => ∫ z, min (min (Real.exp (-((X n z) (s n)).2))
      (Real.exp (-((X n z) (t n)).2) * H (WithLp.toLp 2 ((X n z) (t n)).1))) K ∂μ n)
      atTop (𝓝 (∫ z, min (min (Real.exp (-((Y z) a).2))
        (Real.exp (-((Y z) b).2) * H (WithLp.toLp 2 ((Y z) b).1))) K ∂ν)) := by
  let g (x y : ℝ) (z : Fin d → ℝ) :=
    min (min (Real.exp (-x)) (Real.exp (-y) * H (WithLp.toLp 2 z))) K
  have hg : Continuous (fun p : ℝ × ℝ × (Fin d → ℝ) => g p.1 p.2.1 p.2.2) :=
    ((Real.continuous_exp.comp continuous_fst.neg).min
      ((varSup_projection_weight_continuous H).comp continuous_snd)).min continuous_const
  apply varSup_projection_moving h s t a b hs ht g hg K
  intro x y z
  have hg0 : 0 ≤ g x y z :=
    le_min (le_min (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (hH _))) hK.le
  rw [Real.norm_of_nonneg hg0]
  exact min_le_right _ _

/-- A clipped likelihood weighted by a nonnegative observation test converges
at a moving deterministic observation time. -/
theorem varSup_projection_single {d : ℕ} {I : Type*} [MetricSpace I] [CompactSpace I]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {X : ∀ n, Ω n → C(I, (Fin d → ℝ) × ℝ)}
    {Y : Ω' → C(I, (Fin d → ℝ) × ℝ)}
    (h : TendstoInDistribution X atTop Y μ ν)
    (t : ℕ → I) (b : I) (ht : Tendsto t atTop (𝓝 b))
    (H : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ)
    (hH : ∀ x, 0 ≤ H x) {K : ℝ} (hK : 0 < K) :
    Tendsto (fun n => ∫ z, min (Real.exp (-((X n z) (t n)).2) *
      H (WithLp.toLp 2 ((X n z) (t n)).1)) K ∂μ n) atTop
      (𝓝 (∫ z, min (Real.exp (-((Y z) b).2) * H (WithLp.toLp 2 ((Y z) b).1)) K ∂ν)) := by
  let g (_ y : ℝ) (z : Fin d → ℝ) := min (Real.exp (-y) * H (WithLp.toLp 2 z)) K
  have hg : Continuous (fun p : ℝ × ℝ × (Fin d → ℝ) => g p.1 p.2.1 p.2.2) :=
    ((varSup_projection_weight_continuous H).comp continuous_snd).min continuous_const
  apply varSup_projection_moving h t t b b ht ht g hg K
  intro x y z
  have hg0 : 0 ≤ g x y z := le_min (mul_nonneg (Real.exp_pos _).le (hH _)) hK.le
  rw [Real.norm_of_nonneg hg0]
  exact min_le_right _ _

end RieszChaos.ProofsB
