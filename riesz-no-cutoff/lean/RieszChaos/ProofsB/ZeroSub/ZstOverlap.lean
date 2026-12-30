module

public import RieszChaos.ProofsB.ZeroSub.ZstJoint
public import RieszChaos.ProofsB.VarSup.ProjectionTest

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace RieszChaos.ProofsB

/-- Joint process convergence transfers the clipped overlap of the initial
likelihood and a cylinder-weighted final likelihood to the Gaussian model. -/
theorem zst_cylinder_overlap {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}
    {hf : FlatProfile α T f} {HF : ZsbFamily α T f F (rieszField α f)}
    (P : ZstExperiment hf HF) (h : P.Joint) {d : ℕ} (a : Fin d → VarSupTest (vlasovMeasure f 0))
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (s t : ℕ → processTimeInterval T) (u v : processTimeInterval T)
    (hs : Tendsto s atTop (𝓝 u)) (ht : Tendsto t atTop (𝓝 v))
    (H : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ)
    (hH : ∀ x, 0 ≤ H x) {K : ℝ} (hK : 0 < K) :
    letI := P.W.mΩ
    Tendsto (fun n => ∫ z : Config (N n),
      min (min (Real.exp (-pathLogRatio (P.S (N n)) (F (N n)) (F (N n) 0) (s n) z))
        (Real.exp (-pathLogRatio (P.S (N n)) (F (N n)) (F (N n) 0) (t n) z) * H (P.sample a (t n) z))) K
        ∂initialProductLaw (F (N n) 0) (N n)) atTop
      (𝓝 (∫ z, min (min (Real.exp (-P.logL u z))
        (Real.exp (-P.logL v z) * H (P.field a v z))) K ∂P.W.μ)) := by
  let _ := P.W.mΩ
  let _ := P.W.prob
  let : ∀ n, IsProbabilityMeasure (initialProductLaw (F n 0) n) :=
    fun n => zz_init_prob (HF.prob n 0 (zov_zero_mem HF.hT)) n
  let : ∀ n, IsProbabilityMeasure (initialProductLaw (F (N n) 0) (N n)) :=
    fun n => inferInstance
  let : CompactSpace (processTimeInterval T) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨X, Y, hXY, hX, hY⟩ := h a
  have hsub : TendstoInDistribution (fun n => X (N n)) atTop Y
      (fun n => initialProductLaw (F (N n) 0) (N n)) P.W.μ :=
    ⟨fun n => hXY.forall_aemeasurable (N n), hXY.aemeasurable_limit, hXY.tendsto.comp hN⟩
  have hconv := varSup_projection_test hsub s t u v hs ht H hH hK
  have heq (n : ℕ) :
      (∫ z : Config (N n), min (min (Real.exp (-((X (N n) z) (s n)).2))
        (Real.exp (-((X (N n) z) (t n)).2) * H (WithLp.toLp 2 ((X (N n) z) (t n)).1))) K
        ∂initialProductLaw (F (N n) 0) (N n)) =
      ∫ z : Config (N n), min (min (Real.exp (-pathLogRatio (P.S (N n)) (F (N n)) (F (N n) 0) (s n) z))
        (Real.exp (-pathLogRatio (P.S (N n)) (F (N n)) (F (N n) 0) (t n) z) * H (P.sample a (t n) z))) K
        ∂initialProductLaw (F (N n) 0) (N n) := by
    apply integral_congr_ae
    filter_upwards [hX (N n) (s n), hX (N n) (t n)] with z hsz htz
    rw [hsz.2, htz.2, htz.1]
  have heq₀ :
      (∫ z, min (min (Real.exp (-((Y z) u).2))
        (Real.exp (-((Y z) v).2) * H (WithLp.toLp 2 ((Y z) v).1))) K ∂P.W.μ) =
      ∫ z, min (min (Real.exp (-P.logL u z))
        (Real.exp (-P.logL v z) * H (P.field a v z))) K ∂P.W.μ := by
    apply integral_congr_ae
    filter_upwards [hY u, hY v] with z huz hvz
    rw [huz.2, hvz.2, hvz.1]
  simpa only [heq, heq₀] using hconv

/-- A clipped Gaussian likelihood overlap with a fixed cylinder test
converges along converging deterministic endpoints. -/
theorem zst_cylinder_moving_limit {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}
    {hf : FlatProfile α T f} {HF : ZsbFamily α T f F (rieszField α f)}
    (P : ZstExperiment hf HF) (h : P.Joint) {d : ℕ} (a : Fin d → VarSupTest (vlasovMeasure f 0))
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
  let : ∀ n, IsProbabilityMeasure (initialProductLaw (F n 0) n) :=
    fun n => zz_init_prob (HF.prob n 0 (zov_zero_mem HF.hT)) n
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

#print axioms zst_cylinder_overlap
#print axioms zst_cylinder_moving_limit

end RieszChaos.ProofsB
