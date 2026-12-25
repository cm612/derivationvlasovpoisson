module

public import RieszChaos.ProofsB.Dense.AffinityLogModulus
public import RieszChaos.ProofsB.Dense.InitialLogModulus
public import RieszChaos.ProofsB.Dense.ClipAffinity

/-! # Actual marginal likelihood affinity is continuous under log stability -/

@[expose] public section
namespace RieszChaos.ProofsB
open Filter Set
open scoped Topology

/-- For genuine marginals the scalar affinity at time t is continuous in
the Fréchet profile topology whenever the two one-particle log profiles
obey an order-zero stability bound at 0 and t. The Newton flow may be
canonicalized independently of the profile. -/
theorem dense_canonical_affinity_continuous_from_logs {A T t : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (ht : t∈fixedTimeInterval T)
    (k : ℕ→ℕ) (hk : k N ≤ N) (X : CbSmoothProfile→FixedDatumRaw)
    (hD : ∀ u∈profileOA A, IsSmoothFixedDatum T (X u))
    (hInit : ∀ u∈profileOA A, fixedDatumInitial (X u)=normalizedExpDensity u)
    (K : ℝ) (hK : 2 ≤ K)
    (hStable : ∀ u∈profileOA A, ∀ v∈profileOA A, ∀ z,
      |Real.log (fixedDatumProfile (X u) t z)-Real.log (fixedDatumProfile (X v) t z)|
         ≤  K*cbSmoothSeminorm 0 (u-v))
    (choice : FixedQChoice) :
    ContinuousOn (fun u=>denseProfileAffinity k (denseCanonicalDatum ∘ X) u N choice t)
      (profileOA A) := by
  let a := fun u=>denseProfileAffinity k (denseCanonicalDatum ∘ X) u N choice t
  intro u hu
  have hcmp (v : CbSmoothProfile) (hv : v∈profileOA A) :
      |a v-a u|  ≤  Real.exp ((N:ℝ)*(K*cbSmoothSeminorm 0 (v-u)))-1 := by
    have hv' := dense_canonical_datum_smooth (hD v hv)
    have hu' := dense_canonical_datum_smooth (hD u hu)
    apply dense_marginal_affinity_log_modulus (hv'.toFinite 6) (hu'.toFinite 6) rfl hN hk ht
      (mul_nonneg (by linarith) (cbSmoothSeminorm_nonneg _ _)) ?_ choice
    intro s hs z
    change |Real.log (fixedDatumProfile (X v) s z)-Real.log (fixedDatumProfile (X u) s z)|  ≤  _
    simp only [mem_insert_iff,mem_singleton_iff] at hs
    rcases hs with rfl|rfl
    · rw [(hD v hv).initial_eq,hInit v hv,(hD u hu).initial_eq,hInit u hu]
      exact (dense_initial_log_modulus v u z).trans
        (mul_le_mul_of_nonneg_right hK (cbSmoothSeminorm_nonneg 0 (v-u)))
    · exact hStable v hv u hu z
  have hcont : Continuous (fun v : CbSmoothProfile=>cbSmoothSeminorm 0 (v-u)) :=
    (cbSmooth_withSeminorms.continuous_seminorm 0).comp (continuous_id.sub continuous_const)
  have hzero : cbSmoothSeminorm 0 (u-u) = 0 := by simp
  have hM : Tendsto (fun v=>Real.exp ((N:ℝ)*(K*cbSmoothSeminorm 0 (v-u)))-1)
      (𝓝[profileOA A] u) (𝓝 0) := by
    have hinner : Continuous (fun v : CbSmoothProfile => (N:ℝ)*(K*cbSmoothSeminorm 0 (v-u))) :=
      continuous_const.mul (continuous_const.mul hcont)
    have hh : Continuous (fun v : CbSmoothProfile =>
        Real.exp ((N:ℝ)*(K*cbSmoothSeminorm 0 (v-u)))-1) :=
      (Real.continuous_exp.comp hinner).sub continuous_const
    simpa [ContinuousWithinAt,hzero] using hh.continuousWithinAt (s := profileOA A) (x := u)
  rw [ContinuousWithinAt,Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hM.eventually (gt_mem_nhds hε),self_mem_nhdsWithin] with v hV hv
  rw [Real.dist_eq]
  exact (hcmp v hv).trans_lt hV

end RieszChaos.ProofsB
