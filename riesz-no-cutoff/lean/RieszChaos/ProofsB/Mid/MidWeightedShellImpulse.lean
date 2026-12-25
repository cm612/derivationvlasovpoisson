module

public import RieszChaos.ProofsB.Mid.MidWeightedVisitTime
public import RieszChaos.ProofsB.N2.N2TimePair

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
open scoped Interval ENNReal
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 250000

/-- Actual absolute (enlarged-ball) shell impulse weighted by an
arbitrarily centered initial Riesz force. The shell weight a^-α
and the time integration give exactly a^(4−2α), including α=2. -/
theorem mid_force_weighted_shell_impulse {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hα2 : α≤2) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ C : ℝ,0≤C ∧ ∃ u₀ : ℝ,0<u₀ ∧ u₀≤1 ∧
      ∀ s∈Icc 0 T,∀ L : ℝ,0<L→L≤u₀→∀ a : ℝ,0<a→a≤1→∀ ζ : Pos,∀ p : Phase,
        ∫ z,‖rieszKernel α (ζ-position z)‖*
          (∫ u in (0:ℝ)..L,({z : Phase | ‖relPos Φ (s+u) s z p‖≤a}).indicator (fun _=>a^(-α)) z)
          ∂(vlasovMeasure f s) ≤ C*a^(4-2*α) := by
  obtain ⟨C,hC,u₀,hu₀,hu₁,hW⟩ := mid_force_weighted_visit hα hα2 hbase hframe
  obtain ⟨Ck,hCk,hk⟩ := inddb_mu_kernel_unif hα hbase hframe
  have hα1 : 1<α := hα.1
  let D := 1+(α-1)⁻¹
  have hD : 0≤D := by unfold D; positivity
  refine ⟨C*D,by positivity,u₀,hu₀,hu₁,?_⟩
  intro s hs L hL hL0 a ha ha1 ζ p
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  have hL1 : L≤1 := hL0.trans hu₁
  let μ := vlasovMeasure f s
  haveI : IsProbabilityMeasure μ := hbase.isProbabilityMeasure_vlasovMeasure hframe hs'
  let ν := volume.restrict (Ioc (0:ℝ) L)
  let K (z : Phase) := ‖rieszKernel α (ζ-position z)‖
  let E : ℝ→Set Phase := fun u=>{z : Phase | ‖relPos Φ (s+clamp01 L u) s z p‖≤a}
  let J (u : ℝ) (z : Phase) := (E u).indicator (fun _=>a^(-α)) z
  have hEm : MeasurableSet {q : ℝ×Phase | q.2∈E q.1} :=
    measurableSet_visit_clamped_joint hframe hs hL.le hL1 p a
  have hEmeas (u : ℝ) : MeasurableSet (E u) := by
    have hm : Measurable (fun z : Phase => (u,z)) := measurable_const.prodMk measurable_id
    have Hm := hEm.preimage hm
    convert Hm using 1
    ext z
    rfl
  have hJm : Measurable (Function.uncurry J) := by
    change Measurable ({q : ℝ×Phase | q.2∈E q.1}.indicator (fun _=>a^(-α)))
    exact measurable_const.indicator hEm
  have hmK : Measurable K :=
    ((RieszChaos.Proofs.pr_rieszKernel_measurable α).comp (measurable_const.sub measurable_fst)).norm
  have hKi : Integrable K μ := by
    refine ⟨hmK.aestronglyMeasurable,?_⟩
    unfold HasFiniteIntegral
    simp only [K,Real.eNorm_eq_ofReal_abs,abs_of_nonneg (norm_nonneg _)]
    exact (hk s hs' ζ).trans_lt ENNReal.ofReal_lt_top
  have hJ0 (u : ℝ) (z : Phase) : 0≤J u z := by unfold J; exact indicator_nonneg (fun _ _=>Real.rpow_nonneg ha.le _) _
  have hJb (u : ℝ) (z : Phase) : J u z≤a^(-α) := by
    unfold J
    by_cases hz : z∈E u
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz]; positivity
  have hν : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  let H (q : ℝ×Phase) := J q.1 q.2*K q.2
  have hHi : Integrable H (ν.prod μ) := by
    have hb := (integrable_const (a^(-α)) : Integrable (fun _ : ℝ=>a^(-α)) ν).mul_prod hKi
    refine hb.mono' (hJm.mul (hmK.comp measurable_snd)).aestronglyMeasurable (ae_of_all _ fun q=>?_ )
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hJ0 _ _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hJb _ _) (norm_nonneg _)
  have hEq (z : Phase) :
      (∫ u in (0:ℝ)..L,({z : Phase | ‖relPos Φ (s+u) s z p‖≤a}).indicator (fun _=>a^(-α)) z)=∫ u,J u z ∂ν := by
    rw [intervalIntegral.integral_of_le hL.le]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    simp [J,E,clamp01_eq_of_mem_Ioc hu]
  simp_rw [hEq]
  have he : (∫ z,K z*(∫ u,J u z ∂ν) ∂μ)=∫ q,H q ∂(ν.prod μ) := by
    rw [integral_prod_symm _ hHi]
    simp_rw [H,integral_mul_const,mul_comm]
  change (∫ z,K z*(∫ u,J u z ∂ν) ∂μ)≤_
  rw [he,integral_prod _ hHi]
  have hrow (u : ℝ) (hu : u∈Ioc 0 L) : ∫ z,H (u,z) ∂μ≤C*a^3*a^(-α)*(max a u)^(-α) := by
    have hc := clamp01_eq_of_mem_Ioc hu
    have hr : s+u∈profileTimeInterval T := ⟨by linarith [hs.1,hu.1],by linarith [hs.2,hu.2]⟩
    have hshort : |s+u-s|≤u₀ := by rw [add_sub_cancel_left,abs_of_pos hu.1]; exact hu.2.trans hL0
    have H' := hW s hs' (s+u) hr hshort a ha ha1 ζ p
    have hEeq : E u={z : Phase | ‖position (Φ (s+u) s z)-position (Φ (s+u) s p)‖≤a} := by simp [E,hc,relPos]
    have hfun : (fun z=>H (u,z))=(E u).indicator (fun z=>a^(-α)*K z) := by
      funext z; by_cases h : z∈E u <;> simp [H,J,h]
    rw [hfun,integral_indicator (hEmeas u),integral_const_mul,hEeq]
    rw [add_sub_cancel_left,abs_of_pos hu.1] at H'
    exact (mul_le_mul_of_nonneg_left H' (Real.rpow_nonneg ha.le _)).trans_eq (by ring)
  have hcont : Continuous (fun u : ℝ=> (max a u)^(-α)) :=
    (continuous_const.max continuous_id).rpow_const (fun u=>Or.inl (ne_of_gt (ha.trans_le (le_max_left _ _))))
  have hbound : Integrable (fun u=>C*a^3*a^(-α)*(max a u)^(-α)) ν :=
    (hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul _
  have HH := integral_mono_ae hHi.integral_prod_left hbound (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact hrow u hu)
  rw [integral_const_mul] at HH
  refine HH.trans ?_
  have Ht := mid_weighted_visit_time hα1 ha hL.le
  rw [intervalIntegral.integral_of_le hL.le] at Ht
  refine (mul_le_mul_of_nonneg_left Ht (by positivity : 0≤C*a^3*a^(-α))).trans_eq ?_
  change (C*a^3*a^(-α))*(D*a^(1-α))=C*D*a^(4-2*α)
  rw [←Real.rpow_natCast a 3, mul_assoc C,←Real.rpow_add ha]
  -- collect the three powers of the same radius
  calc C * a ^ ((3:ℝ) + -α) * (D*a^(1-α))
      = C*D*(a^(3-α)*a^(1-α)) := by ring
    _ = C*D*a^(4-2*α) := by rw [←Real.rpow_add ha]; congr 1; ring

end RieszChaos.ProofsB
