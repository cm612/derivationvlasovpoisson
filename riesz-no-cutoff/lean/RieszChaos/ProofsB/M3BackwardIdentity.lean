module

public import RieszChaos.ProofsB.M3BackwardD
public import RieszChaos.ProofsB.M3L2Bounds
public import RieszChaos.Proofs.TbMeas
public import RieszChaos.Loss.PathLossFieldDefs

set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

variable {T : ℝ} {f : ℝ → Phase → ℝ}

lemma m3_mem_profile_zero (hbase : PathLossProfile T f) :
    (0 : ℝ) ∈ profileTimeInterval T :=
  ⟨le_rfl, by linarith [hbase.hT]⟩

lemma m3_probabilityMeasure_vlasov_zero (hbase : PathLossProfile T f) :
    IsProbabilityMeasure (vlasovMeasure f 0) :=
  isProbabilityMeasure_oneParticleMeasure_of_pathLossProfile hbase (m3_mem_profile_zero hbase)

lemma m3_uIoc_subset_profileTimeInterval {s t : ℝ}
    (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T) :
    Set.uIoc s t ⊆ profileTimeInterval T := by
  intro r hr
  have hr' : r ∈ Set.uIcc s t := Set.uIoc_subset_uIcc hr
  exact Set.uIcc_subset_Icc hs ht hr'

lemma m3_uIoc_subset_Icc_of_le {s t : ℝ} (hst : s ≤ t) :
    Set.uIoc s t ⊆ Set.Icc s t := by
  intro r hr
  rw [Set.uIoc_of_le hst] at hr
  exact ⟨le_of_lt hr.1, hr.2⟩

lemma m3_backwardLp_norm_le {μ : Measure Phase} [IsFiniteMeasure μ]
    [IsProbabilityMeasure μ]
    {a : ℝ → Phase → ℝ} {A : ℝ}
    (hA : ∀ t ∈ profileTimeInterval T, IsCbOneBound (a t) A)
    {r : ℝ} (hr : r ∈ profileTimeInterval T) :
    ‖m3_backwardLp (μ := μ) hA r‖ ≤ A := by
  have hA0 : 0 ≤ A := (hA r hr).1
  set x := m3_backwardLp (μ := μ) hA r
  have hsq := m3_norm_sq_eq_integral_sq x
  have hint_lhs : Integrable (fun z : Phase => ((x : Phase → ℝ) z) ^ 2) μ :=
    (Lp.memLp x).integrable_sq
  have hint_rhs : Integrable (fun _ : Phase => A ^ 2) μ := integrable_const _
  have hle : ∀ᵐ z ∂μ, ((x : Phase → ℝ) z) ^ 2 ≤ A ^ 2 := by
    filter_upwards [m3_backwardLp_coeFn (μ := μ) hA hr] with z hz
    have h := m3_isCbOneBound_abs_le (hA r hr) z
    rw [hz]
    nlinarith [sq_abs (a r z), abs_nonneg (a r z)]
  have hbound : ∫ z : Phase, ((x : Phase → ℝ) z) ^ 2 ∂μ ≤ A ^ 2 := by
    have hmono := integral_mono_ae hint_lhs hint_rhs hle
    simpa [integral_const, measure_univ, mul_one] using hmono
  have hnsq : ‖x‖ ^ 2 ≤ A ^ 2 := by
    rw [hsq]
    exact hbound
  have h := sq_le_sq.mp hnsq
  simpa [abs_of_nonneg (norm_nonneg x), abs_of_nonneg hA0] using h

lemma m3_Tfam_adjoint_bound (D : LinearisedPropagatorData 2 T f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ profileTimeInterval T, ∀ x : Lp ℝ 2 (vlasovMeasure f 0),
      ‖((D.Tfam r)†) x‖ ≤ M * ‖x‖ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T + 1)).exists_bound_of_continuousOn
    (by simpa [profileTimeInterval] using D.T_continuous)
  refine ⟨max C 0, le_max_right _ _, fun r hr x => ?_⟩
  have hTr : ‖D.Tfam r‖ ≤ max C 0 :=
    (hC r (by simpa [profileTimeInterval] using hr)).trans (le_max_left _ _)
  calc ‖((D.Tfam r)†) x‖ ≤ ‖(D.Tfam r)†‖ * ‖x‖ := ((D.Tfam r)†).le_opNorm x
    _ = ‖D.Tfam r‖ * ‖x‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
    _ ≤ max C 0 * ‖x‖ := mul_le_mul_of_nonneg_right hTr (norm_nonneg x)

/-- Joint a.e.-measurability of `(r,z) ↦ m3_backwardD D a r z` on a bounded
time interval times the fixed initial measure. -/
lemma m3_backwardD_joint_aesm [IsFiniteMeasure (vlasovMeasure f 0)]
    (hbase : PathLossProfile T f) (D : LinearisedPropagatorData 2 T f)
    {a : ℝ → Phase → ℝ}
    (ha_cont : ContinuousOn (fun p : ℝ × Phase => a p.1 p.2)
      ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)))
    {s t : ℝ} (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T) :
    AEStronglyMeasurable (fun p : ℝ × Phase => m3_backwardD D a p.1 p.2)
      ((volume.restrict (Set.uIoc s t)).prod (vlasovMeasure f 0)) := by
  let μ : Measure Phase := vlasovMeasure f 0
  let ν : Measure ℝ := volume.restrict (Set.uIoc s t)
  have hK0 := tb_pulled_aesm hbase D.frame hs ht
  have hswap : MeasurePreserving
      (Prod.map id (Prod.swap : Phase × Phase → Phase × Phase))
      (ν.prod (μ.prod μ)) (ν.prod (μ.prod μ)) :=
    (MeasurePreserving.id ν).prod (Measure.measurePreserving_swap (μ := μ) (ν := μ))
  have hK' := hK0.comp_measurePreserving hswap
  have hK : AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) =>
        transposedKernel (pulledBackKernel 2 f D.Φ q.1) q.2.1 q.2.2)
      (ν.prod (μ.prod μ)) := by
    simpa [Function.comp_def, Prod.map, transposedKernel] using hK'
  have hφcont : Continuous (fun q : ℝ × (Phase × Phase) => (q.1, q.2.2)) :=
    continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have hφmap : MapsTo (fun q : ℝ × (Phase × Phase) => (q.1, q.2.2))
      ((Set.uIoc s t) ×ˢ (Set.univ : Set (Phase × Phase)))
      ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) := by
    intro q hq
    exact ⟨m3_uIoc_subset_profileTimeInterval hs ht hq.1, Set.mem_univ _⟩
  have ha_cont3 : ContinuousOn (fun q : ℝ × (Phase × Phase) => a q.1 q.2.2)
      ((Set.uIoc s t) ×ˢ (Set.univ : Set (Phase × Phase))) :=
    ha_cont.comp hφcont.continuousOn hφmap
  have hprodEq : ν.prod (μ.prod μ) =
      (volume.prod (μ.prod μ)).restrict
        ((Set.uIoc s t) ×ˢ (Set.univ : Set (Phase × Phase))) := by
    simpa [ν] using Measure.restrict_prod_eq_prod_univ
      (μ := (volume : Measure ℝ)) (ν := μ.prod μ) (s := Set.uIoc s t)
  have ha_ae : AEStronglyMeasurable (fun q : ℝ × (Phase × Phase) => a q.1 q.2.2)
      (ν.prod (μ.prod μ)) := by
    rw [hprodEq]
    exact ha_cont3.aestronglyMeasurable
      (MeasurableSet.prod measurableSet_uIoc MeasurableSet.univ)
  have hg : AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) =>
        transposedKernel (pulledBackKernel 2 f D.Φ q.1) q.2.1 q.2.2 *
          a q.1 q.2.2)
      (ν.prod (μ.prod μ)) := hK.mul ha_ae
  have hmp := measurePreserving_prodAssoc ν μ μ
  have hg' := hg.comp_measurePreserving hmp
  have h := hg'.integral_prod_right' (ν := μ)
  rcases h with ⟨g, hg_sm, hg_eq⟩
  refine ⟨g, hg_sm, ?_⟩
  filter_upwards [hg_eq] with p hp
  rw [← hp]
  simp only [Function.comp_def, MeasurableEquiv.prodAssoc, Equiv.prodAssoc,
    m3_backwardD, transposedKernel]
  rfl

/-- Product integrability of `ψ(z) d(r,z)` on a bounded time interval times `μ`. -/
lemma m3_backwardD_prod_integrable [IsFiniteMeasure (vlasovMeasure f 0)]
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    (hbase : PathLossProfile T f) (D : LinearisedPropagatorData 2 T f)
    {a : ℝ → Phase → ℝ} {A : ℝ}
    (ha_cont : ContinuousOn (fun p : ℝ × Phase => a p.1 p.2)
      ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)))
    (hA : ∀ t ∈ profileTimeInterval T, IsCbOneBound (a t) A)
    {s t : ℝ} (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T)
    (ψ : Lp ℝ 2 (vlasovMeasure f 0)) :
    Integrable
      (fun p : ℝ × Phase => (ψ : Phase → ℝ) p.2 * m3_backwardD D a p.1 p.2)
      ((volume.restrict (Set.uIoc s t)).prod (vlasovMeasure f 0)) := by
  let μ : Measure Phase := vlasovMeasure f 0
  let ν : Measure ℝ := volume.restrict (Set.uIoc s t)
  have hd_ae : AEStronglyMeasurable (fun p : ℝ × Phase => m3_backwardD D a p.1 p.2)
      (ν.prod μ) := m3_backwardD_joint_aesm hbase D ha_cont hs ht
  have hψ_ae : AEStronglyMeasurable
      (fun p : ℝ × Phase => (ψ : Phase → ℝ) p.2) (ν.prod μ) :=
    (Lp.aestronglyMeasurable ψ).comp_snd
  have h1f : AEStronglyMeasurable
      (fun p : ℝ × Phase => (ψ : Phase → ℝ) p.2 * m3_backwardD D a p.1 p.2)
      (ν.prod μ) := hψ_ae.mul hd_ae
  obtain ⟨M, hM0, hM⟩ := m3_Tfam_adjoint_bound D
  have hA0 : 0 ≤ A := (hA s hs).1
  have hpoint_bound : ∀ r ∈ profileTimeInterval T,
      ∫ z : Phase, ‖(ψ : Phase → ℝ) z * m3_backwardD D a r z‖ ∂μ ≤ ‖ψ‖ * (M * A) := by
    intro r hr
    set b : Lp ℝ 2 μ := ((D.Tfam r)†) (m3_backwardLp (μ := μ) hA r) with hb_def
    have hb_mem : MemLp ((b : Phase → ℝ)) 2 μ := Lp.memLp b
    have hnormb : ‖b‖ ≤ M * A := by
      calc ‖b‖ = ‖((D.Tfam r)†) (m3_backwardLp (μ := μ) hA r)‖ := rfl
        _ ≤ M * ‖m3_backwardLp (μ := μ) hA r‖ := hM r hr _
        _ ≤ M * A := mul_le_mul_of_nonneg_left (m3_backwardLp_norm_le hA hr) hM0
    have hEq : (fun z : Phase => ‖(ψ : Phase → ℝ) z * m3_backwardD D a r z‖) =ᵐ[μ]
        fun z : Phase => ‖(ψ : Phase → ℝ) z * (b : Phase → ℝ) z‖ := by
      filter_upwards [m3_backwardD_ae_eq_adjoint D hA hr] with z hz
      rw [hz]
    calc ∫ z : Phase, ‖(ψ : Phase → ℝ) z * m3_backwardD D a r z‖ ∂μ
        = ∫ z : Phase, ‖(ψ : Phase → ℝ) z * (b : Phase → ℝ) z‖ ∂μ :=
          integral_congr_ae hEq
      _ ≤ ‖ψ‖ * ‖b‖ := m3_L2_prod_bound ψ b
      _ ≤ ‖ψ‖ * (M * A) := mul_le_mul_of_nonneg_left hnormb (norm_nonneg ψ)
  have hsingle : ∀ r ∈ profileTimeInterval T,
      Integrable (fun z : Phase => (ψ : Phase → ℝ) z * m3_backwardD D a r z) μ := by
    intro r hr
    set b : Lp ℝ 2 μ := ((D.Tfam r)†) (m3_backwardLp (μ := μ) hA r) with hb_def
    have hb_mem : MemLp ((b : Phase → ℝ)) 2 μ := Lp.memLp b
    have hprod : Integrable (fun z : Phase => (ψ : Phase → ℝ) z * (b : Phase → ℝ) z) μ :=
      (Lp.memLp ψ).integrable_mul hb_mem
    have hEq : (fun z : Phase => (ψ : Phase → ℝ) z * (b : Phase → ℝ) z) =ᵐ[μ]
        fun z : Phase => (ψ : Phase → ℝ) z * m3_backwardD D a r z := by
      filter_upwards [m3_backwardD_ae_eq_adjoint D hA hr] with z hz
      rw [hz]
    exact hprod.congr hEq
  haveI hνfin : IsFiniteMeasure ν := by
    have hsub : Set.uIoc s t ⊆ Set.Icc (min s t) (max s t) := by
      have hsI : s ∈ Set.Icc (min s t) (max s t) :=
        ⟨min_le_left s t, le_max_left s t⟩
      have htI : t ∈ Set.Icc (min s t) (max s t) :=
        ⟨min_le_right s t, le_max_right s t⟩
      exact Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc hsI htI)
    have hfin : (volume : Measure ℝ) (Set.uIoc s t) < ⊤ := by
      refine lt_of_le_of_lt (measure_mono hsub) ?_
      exact measure_Icc_lt_top (μ := (volume : Measure ℝ))
    constructor
    rw [Measure.restrict_apply_univ]
    exact hfin
  refine (integrable_prod_iff h1f).2 ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
    exact hsingle r (m3_uIoc_subset_profileTimeInterval hs ht hr)
  · have hmeas_int : AEStronglyMeasurable
        (fun r : ℝ => ∫ z : Phase,
          ‖(ψ : Phase → ℝ) z * m3_backwardD D a r z‖ ∂μ) ν :=
      h1f.norm.integral_prod_right'
    refine Integrable.mono' (integrable_const (‖ψ‖ * (M * A))) hmeas_int ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun z => norm_nonneg _)]
    exact hpoint_bound r (m3_uIoc_subset_profileTimeInterval hs ht hr)

end RieszChaos.ProofsB
