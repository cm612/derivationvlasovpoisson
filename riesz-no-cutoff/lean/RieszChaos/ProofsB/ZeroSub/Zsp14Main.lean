module

public import RieszChaos.ProofsB.ZeroSub.ZstStopped
public import RieszChaos.ProofsB.ZeroSub.ZscPath
public import RieszChaos.ProofsB.RieszFlowAux
public import RieszChaos.ProofsB.VarSup.ProcessData
public import RieszChaos.Setting.Measures

/-! # L14 `zsp_14_maximal`: maximal inequality for the stopped path (reduction to `zst_process_maximal`) -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology InnerProductSpace

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}

/-- L14. Model: `zst_process_maximal` (same statement with the path channel `zsc_log_path`). -/
theorem zsp_14_maximal (H : ZsbFamily α T f F (rieszField α f)) {N : ℕ} (hN : 1 ≤ N)
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow α S) (A : VarSupSweep T N)
    (hc : ∀ z, IsCollisionFree z →
      Continuous fun t : processTimeInterval T => A.F t t z - A.F t 0 z)
    (M : ℝ) {ε : ℝ} (he : 0 < ε) {K : ℝ≥0∞}
    (hb : ∀ s ∈ Ioo (0 : ℝ) T, ∃ e : Config N → ℝ≥0∞,
      (∫⁻ y, e y ∂productLaw (F N) s N) ≤ K ∧
      ∀ z, IsCollisionFree z → ∀ t : processTimeInterval T, s < (t : ℝ) →
        ENNReal.ofReal |A.G t s z| ≤ e (S s z)) :
    initialProductLaw (F N 0) N {z | ∃ t : processTimeInterval T,
        (∀ u ∈ Ico (0 : ℝ) t, pathLogRatio S (F N) (F N 0) u z < M) ∧
        ε < |A.F t t z - A.F t 0 z|} ≤
      ENNReal.ofReal T * (ENNReal.ofReal (Real.exp M) * K) / ENNReal.ofReal ε := by
  have hrow : ZsbRow T (F N) N :=
    { hT := H.hT
      meas := fun t ht => H.meas N t ht
      pos := fun _ t ht z => (H.trans N hN).positive t ht z
      prob := fun t ht => H.prob N t ht }
  let X : Config N → C(processTimeInterval T, (Fin 0 → ℝ) × ℝ) := fun z =>
    (ContinuousMap.const (processTimeInterval T) (0 : Fin 0 → ℝ)).prodMk (zsc_log_path H hS z)
  have hx : Measurable X := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact Measurable.prodMk measurable_const
      ((ContinuousMap.measurable_eval t).comp (zsc_log_path_measurable H hS))
  have hlog : ∀ z, IsCollisionFree z → ∀ t : processTimeInterval T,
      (X z t).2 = pathLogRatio S (F N) (F N 0) t z := by
    intro z hz t
    show zsc_log_path H hS z t = _
    exact zsc_log_path_eval H hS hz t
  have hmax := zst_process_maximal hrow hS hx hlog A M he hc hb
  have hnull : initialProductLaw (F N 0) N (collisionSet N) = 0 := by
    show productLaw (F N) 0 N (collisionSet N) = 0
    rw [productLaw_eq_withDensity (H.meas N 0 (zov_zero_mem H.hT))]
    exact (withDensity_absolutelyContinuous _ _) (volume_collisionSet_eq_zero N)
  have hsub : {z : Config N | ∃ t : processTimeInterval T,
        (∀ u ∈ Ico (0 : ℝ) t, pathLogRatio S (F N) (F N 0) u z < M) ∧
        ε < |A.F t t z - A.F t 0 z|} ⊆
      {z | ∃ t : processTimeInterval T, VarSupPrefix Prod.snd M (X z) t ∧
        ε < |A.F t t z - A.F t 0 z|} ∪ collisionSet N := by
    rintro z ⟨t, hP, hε⟩
    by_cases hz : IsCollisionFree z
    · left
      refine ⟨t, ?_, hε⟩
      intro u hu
      show (X z u).2 < M
      rw [hlog z hz u]
      exact hP u ⟨u.2.1, show (u : ℝ) < (t : ℝ) from hu⟩
    · right
      by_contra hz'
      exact hz ((isCollisionFree_iff_not_mem_collisionSet z).mpr hz')
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [hnull, add_zero]
  exact hmax

end RieszChaos.ProofsB
