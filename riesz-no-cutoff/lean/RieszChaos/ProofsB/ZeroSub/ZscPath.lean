module

public import RieszChaos.ProofsB.ZeroSub.ZsbSkeleton

/-! # Continuous particle paths for the mixture likelihood -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}

/-- On collision-free configurations the mixture log ratio is continuous in time. -/
theorem zsc_log_continuous (H : ZsbFamily α T f F (rieszField α f))
    {n : ℕ} {S : ℝ → Config n → Config n} (hS : IsRieszParticleFlow α S)
    {z : Config n} (hz : IsCollisionFree z) :
    Continuous (fun t : processTimeInterval T => pathLogRatio S (F n) (F n 0) t z) := by
  by_cases hn : 1 ≤ n
  · have hs (i : Fin n) : Continuous (fun t : ℝ => S t z i) :=
      (continuous_apply i).comp (continuous_iff_continuousAt.mpr
        fun r => (hS.deriv r z hz).continuousAt)
    have hl (i : Fin n) : ContinuousOn (fun t : ℝ => Real.log (F n t (S t z i)))
        (Icc 0 T) := by
      apply ContinuousOn.log
      · exact (H.trans n hn).contDiffOn.continuousOn.comp
          (continuous_id.prodMk (hs i)).continuousOn
          (fun r hr => ⟨mem_profileTimeInterval_of_mem_processTimeInterval hr, mem_univ _⟩)
      · exact fun r hr => ((H.trans n hn).positive r
          (mem_profileTimeInterval_of_mem_processTimeInterval hr) _).ne'
    exact continuousOn_iff_continuous_domRestrict.mp
      (show ContinuousOn (fun t : ℝ => pathLogRatio S (F n) (F n 0) t z) (Icc 0 T) from
        continuousOn_finsetSum _ fun i _ => continuousOn_const.sub (hl i))
  · have hzN : n = 0 := by omega
    subst n
    simpa [pathLogRatio] using (continuous_const (y := (0 : ℝ)))

noncomputable def zsc_log_path (H : ZsbFamily α T f F (rieszField α f))
    {n : ℕ} {S : ℝ → Config n → Config n} (hS : IsRieszParticleFlow α S)
    (z : Config n) : C(processTimeInterval T, ℝ) :=
  open Classical in
  if hz : IsCollisionFree z then ⟨_, zsc_log_continuous H hS hz⟩ else 0

theorem zsc_log_path_eval (H : ZsbFamily α T f F (rieszField α f))
    {n : ℕ} {S : ℝ → Config n → Config n} (hS : IsRieszParticleFlow α S)
    {z : Config n} (hz : IsCollisionFree z) (t : processTimeInterval T) :
    zsc_log_path H hS z t = pathLogRatio S (F n) (F n 0) t z := by
  simp [zsc_log_path, hz]

theorem zsc_log_path_measurable (H : ZsbFamily α T f F (rieszField α f))
    {n : ℕ} {S : ℝ → Config n → Config n} (hS : IsRieszParticleFlow α S) :
    Measurable (zsc_log_path H hS) := by
  classical
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  have heq : (fun z => zsc_log_path H hS z t) =
      (collisionSet n)ᶜ.indicator (pathLogRatio S (F n) (F n 0) t) := by
    funext z
    by_cases hz : IsCollisionFree z
    · have h := (isCollisionFree_iff_not_mem_collisionSet z).mp hz
      simp [zsc_log_path, hz, h]
    · have h : z ∈ collisionSet n := by
        by_contra hz'
        exact hz ((isCollisionFree_iff_not_mem_collisionSet z).mpr hz')
      simp [zsc_log_path, hz, h]
  rw [heq]
  apply Measurable.indicator _ (measurableSet_collisionSet n).compl
  unfold pathLogRatio
  exact Finset.measurable_sum _ fun i _ =>
    (Real.measurable_log.comp ((H.meas n 0 (zov_zero_mem H.hT)).comp (measurable_pi_apply i))).sub
      (Real.measurable_log.comp ((H.meas n t
        (mem_profileTimeInterval_of_mem_processTimeInterval t.2)).comp
        ((measurable_pi_apply i).comp (hS.measurable t))))

#print axioms zsc_log_continuous
#print axioms zsc_log_path
#print axioms zsc_log_path_eval
#print axioms zsc_log_path_measurable

end RieszChaos.ProofsB
