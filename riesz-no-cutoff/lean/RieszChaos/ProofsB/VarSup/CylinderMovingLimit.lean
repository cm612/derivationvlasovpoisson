module

public import RieszChaos.ProofsB.VarSup.CylinderData
public import RieszChaos.ProofsB.VarSup.ProjectionTest

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Filter
open scoped Topology

/-- A clipped Gaussian likelihood overlap with a fixed cylinder test
converges along converging deterministic endpoints. -/
theorem varSup_cylinder_moving_limit {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f}
    (P : VarSupExperiment hf) (h : P.Joint) {d : ℕ} (a : Fin d → VarSupTest (vlasovMeasure f 0))
    (s t : ℕ → processTimeInterval T) (u v : processTimeInterval T)
    (hs : Tendsto s atTop (𝓝 u)) (ht : Tendsto t atTop (𝓝 v))
    (H : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ)
    (hH : ∀ x, 0 ≤ H x) {K : ℝ} (hK : 0 < K) :
    letI := P.W.mΩ
    Tendsto (fun n => ∫ z, min (min (Real.exp (-P.logL (s n) z))
      (Real.exp (-P.logL (t n) z) * H (P.field a (t n) z))) K ∂P.W.μ) atTop
      (𝓝 (∫ z, min (min (Real.exp (-P.logL u z))
        (Real.exp (-P.logL v z) * H (P.field a v z))) K ∂P.W.μ)) := by
  let _ := P.W.mΩ
  let _ := P.W.prob
  let : ∀ n, IsProbabilityMeasure (initialProductLaw (f 0) n) :=
    fun n => isProbabilityMeasure_initialProductLaw_of_base hf n
  let : CompactSpace (processTimeInterval T) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨X, Y, hXY, _, hY⟩ := h a
  have hconst : TendstoInDistribution (fun _ : ℕ => Y) atTop Y (fun _ => P.W.μ) P.W.μ :=
    tendstoInDistribution_const hXY.aemeasurable_limit
  have hconv := varSup_projection_test hconst s t u v hs ht H hH hK
  have heq (r q : processTimeInterval T) :
      (∫ z, min (min (Real.exp (-((Y z) r).2))
        (Real.exp (-((Y z) q).2) * H (WithLp.toLp 2 ((Y z) q).1))) K ∂P.W.μ) =
      ∫ z, min (min (Real.exp (-P.logL r z))
        (Real.exp (-P.logL q z) * H (P.field a q z))) K ∂P.W.μ := by
    apply integral_congr_ae
    filter_upwards [hY r, hY q] with z hrz hqz
    rw [hrz.2, hqz.2, hqz.1]
  simpa only [heq] using hconv

end RieszChaos.ProofsB
