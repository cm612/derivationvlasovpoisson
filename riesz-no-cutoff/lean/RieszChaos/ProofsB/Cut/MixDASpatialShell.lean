module
public import RieszChaos.ProofsB.Mid.MidWeightedDerivativeShell
public import RieszChaos.ProofsB.Cut.MixShiftVisit
public import RieszChaos.ProofsB.Mid.MidWeightedDerivativeBall
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
open scoped Interval ENNReal
set_option backward.isDefEq.respectTransparency true

set_option maxHeartbeats 680000 in
/-- The spatial derivative shell majorant includes the u from
velocity variation and a^(-1−V.α) from the true force derivative.
Its force-weighted row is C a^(2−V.α−ε), with an arbitrary loss
ε to cover the Coulomb endpoint logarithm. -/
theorem cut_DA_spatial_shell (V : CutTrial)
    (hm : CutMixture V.α V.T V.g V.flow.Φ V.F) (hα2 : V.α ≤ 2) {ε : ℝ} (hε : 0<ε) (hε1 : ε<1) :
    ∃ C : ℝ,0≤C ∧ ∃ u₀ : ℝ,0<u₀ ∧ u₀≤1 ∧
      ∀ N : ℕ, 1 ≤ N → ∀ s∈Icc 0 V.T,∀ L : ℝ,0<L→L≤u₀→∀ a : ℝ,0<a→a≤1→a≤2*L→∀ ζ : Pos,∀ p : Phase,
        let G (z : Phase) := ‖rieszKernel V.α (ζ-position z)‖
        let Q (z : Phase) := midSpatialDerivativeBallImpulse V.α V.flow.Φ s L a p z
        Integrable (fun z => G z*Q z) (vlasovMeasure (V.F N) s) ∧
        (∫ z,G z*Q z ∂vlasovMeasure (V.F N) s) ≤ C*a^(2-V.α-ε) := by
  obtain ⟨C,hC,u₀,hu₀,hu₁,hW⟩ := cut_mix_shift_visit V hm hα2
  obtain ⟨Ck,hCk,hk⟩ := cut_swc_mix_kernel_row V hm
  have hα1 : 1<V.α := V.hα.1
  let D := ε⁻¹
  have hD : 0≤D := by unfold D; positivity
  refine ⟨C*D,by positivity,u₀,hu₀,hu₁,?_⟩
  intro N hN s hs L hL hL0 a ha ha1 haL ζ p
  have hs' : s∈profileTimeInterval V.T := ⟨hs.1,by linarith [hs.2]⟩
  have hL1 : L≤1 := hL0.trans hu₁
  let μ := vlasovMeasure (V.F N) s
  haveI : IsProbabilityMeasure μ := V.prob N hN s hs'
  let ν := volume.restrict (Ioc (0:ℝ) L)
  let K (z : Phase) := ‖rieszKernel V.α (ζ-position z)‖
  let E : ℝ→Set Phase := fun u=>{z : Phase | ‖relPos V.flow.Φ (s+clamp01 L u) s z p‖≤a}
  let J (u : ℝ) (z : Phase) := (E u).indicator (fun _=>clamp01 L u*a^(-1-V.α)) z
  have hEm : MeasurableSet {q : ℝ×Phase | q.2∈E q.1} :=
    measurableSet_visit_clamped_joint V.frame hs hL.le hL1 p a
  have hEmeas (u : ℝ) : MeasurableSet (E u) := by
    have hm : Measurable (fun z : Phase => (u,z)) := measurable_const.prodMk measurable_id
    have Hm := hEm.preimage hm
    convert Hm using 1
    ext z
    rfl
  have hJm : Measurable (Function.uncurry J) := by
    change Measurable ({q : ℝ×Phase | q.2∈E q.1}.indicator (fun q=>clamp01 L q.1*a^(-1-V.α)))
    have hC : Measurable (fun q : ℝ×Phase=>clamp01 L q.1*a^(-1-V.α)) := ((continuous_clamp01 L).measurable.comp measurable_fst).mul measurable_const
    exact hC.indicator hEm
  have hmK : Measurable K :=
    ((RieszChaos.Proofs.pr_rieszKernel_measurable V.α).comp (measurable_const.sub measurable_fst)).norm
  have hKi : Integrable K μ := by
    refine ⟨hmK.aestronglyMeasurable,?_⟩
    unfold HasFiniteIntegral
    simp only [K,Real.eNorm_eq_ofReal_abs,abs_of_nonneg (norm_nonneg _)]
    exact (hk N hN s hs ζ).trans_lt ENNReal.ofReal_lt_top
  have hJ0 (u : ℝ) (z : Phase) : 0≤J u z := by
    unfold J
    exact indicator_nonneg (fun _ _=>mul_nonneg (clamp01_mem hL.le u).1 (Real.rpow_nonneg ha.le _)) _
  have hJb (u : ℝ) (z : Phase) : J u z≤L*a^(-1-V.α) := by
    unfold J
    by_cases hz : z∈E u
    · rw [indicator_of_mem hz]
      exact mul_le_mul_of_nonneg_right (clamp01_mem hL.le u).2 (Real.rpow_nonneg ha.le _)
    · rw [indicator_of_notMem hz]; positivity
  have hν : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  let H (q : ℝ×Phase) := J q.1 q.2*K q.2
  have hHi : Integrable H (ν.prod μ) := by
    have hb := (integrable_const (L*a^(-1-V.α)) : Integrable (fun _ : ℝ=>L*a^(-1-V.α)) ν).mul_prod hKi
    refine hb.mono' (hJm.mul (hmK.comp measurable_snd)).aestronglyMeasurable (ae_of_all _ fun q=>?_ )
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hJ0 _ _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hJb _ _) (norm_nonneg _)
  have hEq (z : Phase) :
      (∫ u in (0:ℝ)..L,({z : Phase | ‖relPos V.flow.Φ (s+u) s z p‖≤a}).indicator (fun _=>u*a^(-1-V.α)) z)=∫ u,J u z ∂ν := by
    rw [intervalIntegral.integral_of_le hL.le]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    simp [J,E,Set.indicator,clamp01_eq_of_mem_Ioc hu]
  dsimp only
  unfold midSpatialDerivativeBallImpulse
  simp_rw [hEq]
  have hi : Integrable (fun z => K z*(∫ u,J u z ∂ν)) μ := by
    have he : (fun z => K z*(∫ u,J u z ∂ν)) = (fun z => ∫ u,H (u,z) ∂ν) := by
      funext z
      change _ = ∫ u,J u z*K z ∂ν
      rw [integral_mul_const,mul_comm]
    rw [he]
    exact hHi.integral_prod_right
  refine ⟨hi,?_⟩
  have he : (∫ z,K z*(∫ u,J u z ∂ν) ∂μ)=∫ q,H q ∂(ν.prod μ) := by
    rw [integral_prod_symm _ hHi]
    simp_rw [H,integral_mul_const,mul_comm]
  change (∫ z,K z*(∫ u,J u z ∂ν) ∂μ)≤_
  rw [he,integral_prod _ hHi]
  have hrow (u : ℝ) (hu : u∈Ioc 0 L) : ∫ z,H (u,z) ∂μ≤C*a^3*a^(-1-V.α)*(u*(max a u)^(-V.α)) := by
    have hc := clamp01_eq_of_mem_Ioc hu
    have H' := hW N hN s hs L hL hL0 a u ha haL ⟨hu.1.le,hu.2⟩ ζ p
    have hEeq : E u={z : Phase | ‖relPos V.flow.Φ (s+u) s z p‖≤a} := by simp [E,hc]
    have hfun : (fun z=>H (u,z))=(E u).indicator (fun z=>u*a^(-1-V.α)*K z) := by
      funext z; by_cases h : z∈E u <;> simp [H,J,h,hc]
    rw [hfun,integral_indicator (hEmeas u),integral_const_mul,hEeq]
    rw [integral_indicator (hEeq ▸ hEmeas u)] at H'
    exact (mul_le_mul_of_nonneg_left H' (show 0≤u*a^(-1-V.α) from mul_nonneg hu.1.le (Real.rpow_nonneg ha.le _))).trans_eq (by ring)
  have hcont : Continuous (fun u : ℝ=> u*(max a u)^(-V.α)) :=
    continuous_id.mul ((continuous_const.max continuous_id).rpow_const (fun u=>Or.inl (ne_of_gt (ha.trans_le (le_max_left _ _)))))
  have hbound : Integrable (fun u=>C*a^3*a^(-1-V.α)*(u*(max a u)^(-V.α))) ν :=
    (hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul _
  have HH := integral_mono_ae hHi.integral_prod_left hbound (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact hrow u hu)
  rw [integral_const_mul] at HH
  refine HH.trans ?_
  have Ht := mid_weighted_derivative_time hα1 hα2 ha ha1 hL.le hL1 hε hε1
  rw [intervalIntegral.integral_of_le hL.le] at Ht
  refine (mul_le_mul_of_nonneg_left Ht (by positivity : 0≤C*a^3*a^(-1-V.α))).trans_eq ?_
  change (C*a^3*a^(-1-V.α))*(a^(-ε)/ε)=C*D*a^(2-V.α-ε)
  rw [←Real.rpow_natCast a 3,mul_assoc C,←Real.rpow_add ha]
  calc C*a^((3:ℝ)+(-1-V.α))*(a^(-ε)/ε)
      = C*D*(a^(2-V.α)*a^(-ε)) := by unfold D; ring_nf
    _ = C*D*a^(2-V.α-ε) := by rw [←Real.rpow_add ha]; congr 1

end RieszChaos.ProofsB
