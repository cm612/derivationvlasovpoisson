module

public import RieszChaos.ProofsB.Dense.FromAffinityInputs
public import Mathlib.Topology.Sequences

/-! # Ordinary profile continuity implies continuity of the clipped time test -/

@[expose] public section
namespace RieszChaos
open Filter MeasureTheory Set
open scoped Topology

/-- Dominated convergence on the actual profile topology; there is no
extra time-integrated continuity premise in the category argument. -/
theorem dense_clipped_time_continuity_ae (A T B : ℝ) (hB : 0≤B)
    (a : CbSmoothProfile→ℝ→ℝ)
    (ha : ∀ u∈profileOA A, ∀ t, 0≤a u t)
    (hm : ∀ u∈profileOA A, AEMeasurable (a u)
      (volume.restrict (Ioc (0:ℝ) T)))
    (hc : ∀ t ∈ Ioc (0:ℝ) T, ContinuousOn (fun u=>a u t) (profileOA A)) :
    ContinuousOn (fun u=>∫ t in Ioc (0:ℝ) T,min 1 (B*a u t)) (profileOA A) := by
  letI : FirstCountableTopology CbSmoothProfile := dense_profile_jets_embedding.firstCountableTopology
  rw [continuousOn_iff_continuous_restrict,continuous_iff_seqContinuous]
  intro path u hp
  let μ := volume.restrict (Ioc (0:ℝ) T)
  let F (u : profileOA A) (t : ℝ) := min 1 (B*a u t)
  change Tendsto (fun n => ∫ t,F (path n) t ∂μ) atTop (𝓝 (∫ t,F u t ∂μ))
  refine tendsto_integral_of_dominated_convergence (fun _=>1)
    (fun n=>(aemeasurable_const.min ((hm _ (path n).2).const_mul B)).aestronglyMeasurable)
    (integrable_const _) ?_ ?_
  · intro n
    exact ae_of_all _ fun t=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min zero_le_one (mul_nonneg hB (ha _ (path n).2 t)))]
      exact min_le_left _ _
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have H : Tendsto (fun n => a (path n) t) atTop (𝓝 (a u t)) :=
      ((continuousOn_iff_continuous_restrict.mp (hc t ht)).tendsto u).comp hp
    exact tendsto_const_nhds.min (tendsto_const_nhds.mul H)

theorem dense_clipped_time_continuity (A T B : ℝ) (hB : 0≤B)
    (a : CbSmoothProfile→ℝ→ℝ)
    (ha : ∀ u∈profileOA A, ∀ t, 0≤a u t)
    (hm : ∀ u∈profileOA A, Measurable (a u))
    (hc : ∀ t ∈ Ioc (0:ℝ) T, ContinuousOn (fun u=>a u t) (profileOA A)) :
    ContinuousOn (fun u=>∫ t in Ioc (0:ℝ) T,min 1 (B*a u t)) (profileOA A) :=
  dense_clipped_time_continuity_ae A T B hB a ha (fun u hu=>(hm u hu).aemeasurable) hc

end RieszChaos
