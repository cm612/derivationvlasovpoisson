module

public import RieszChaos.ProofsB.M3BackwardIdentity
public import RieszChaos.Proofs.RegBackward2

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

variable {T : ℝ} {f : ℝ → Phase → ℝ}

noncomputable def m3_backwardB [IsFiniteMeasure (vlasovMeasure f 0)]
    (D : LinearisedPropagatorData 2 T f) {a : ℝ → Phase → ℝ} {A : ℝ}
    (hA : ∀ t ∈ profileTimeInterval T, IsCbOneBound (a t) A) (r : ℝ) :
    Lp ℝ 2 (vlasovMeasure f 0) :=
  ((D.Tfam r)†) (m3_backwardLp (μ := vlasovMeasure f 0) hA r)

lemma m3_backwardB_continuousOn [IsFiniteMeasure (vlasovMeasure f 0)]
    (D : LinearisedPropagatorData 2 T f) {a : ℝ → Phase → ℝ} {A : ℝ}
    (hA : ∀ t ∈ profileTimeInterval T, IsCbOneBound (a t) A)
    (ha_cont : ContinuousOn (fun p : ℝ × Phase => a p.1 p.2)
      ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase))) :
    ContinuousOn (fun r : ℝ => m3_backwardB D hA r)
      (profileTimeInterval T) := by
  have hlp : ContinuousOn (fun r : ℝ => m3_backwardLp (μ := vlasovMeasure f 0) hA r)
      (profileTimeInterval T) :=
    m3_backwardLp_continuousOn (μ := vlasovMeasure f 0) hA ha_cont
  have hTadj : ContinuousOn (fun r : ℝ => (D.Tfam r)†)
      (profileTimeInterval T) := by
    exact ContinuousLinearMap.adjoint.continuous.comp_continuousOn D.T_continuous
  have h := hTadj.clm_apply hlp
  simpa [m3_backwardB] using h

lemma m3_inner_eq_integral_right {μ : Measure Phase} (x ψ : Lp ℝ 2 μ) :
    ⟪x, ψ⟫_ℝ = ∫ z : Phase, (x : Phase → ℝ) z * (ψ : Phase → ℝ) z ∂μ := by
  rw [real_inner_comm, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp

lemma m3_pointwise_fundamental {D : LinearisedPropagatorData 2 T f}
    {a : ℝ → Phase → ℝ} (ha : IsBackwardTest 2 T f D.Φ a)
    {s t : ℝ} (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T)
    (hst : s ≤ t) (z : Phase)
    (hint : IntervalIntegrable (fun r : ℝ => m3_backwardD D a r z) volume s t) :
    a t z - a s z = ∫ r in s..t, m3_backwardD D a r z := by
  have hcontSub : ContinuousOn (fun p : ℝ × Phase => a p.1 p.2)
      ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) :=
    ha.contDiffOn.continuousOn
  have hcurve : ContinuousOn (fun r : ℝ => (r, z)) (Set.Icc s t) :=
    (continuous_id.prodMk continuous_const).continuousOn
  have hmap : MapsTo (fun r : ℝ => (r, z)) (Set.Icc s t)
      ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) := by
    intro r hr
    exact ⟨⟨le_trans hs.1 hr.1, le_trans hr.2 ht.2⟩, Set.mem_univ _⟩
  have hcont : ContinuousOn (fun r : ℝ => a r z) (Set.Icc s t) :=
    hcontSub.comp hcurve hmap
  have hderiv : ∀ x ∈ Set.Ioo s t, HasDerivWithinAt (fun r : ℝ => a r z)
      (m3_backwardD D a x z) (Set.Ioi x) x := by
    intro x hx
    have hxUI : x ∈ profileTimeInterval T :=
      ⟨le_trans hs.1 hx.1.le, le_trans hx.2.le ht.2⟩
    have hx0 : (0 : ℝ) < x := lt_of_le_of_lt hs.1 hx.1
    have hxT : x < T + 1 := lt_of_lt_of_le hx.2 ht.2
    have hmem : profileTimeInterval T ∈ 𝓝 x := by
      simpa [profileTimeInterval] using Icc_mem_nhds hx0 hxT
    have hAt : HasDerivAt (fun r : ℝ => a r z) (m3_backwardD D a x z) x :=
      (ha.equation x hxUI z).hasDerivAt hmem
    exact hAt.hasDerivWithinAt.mono (Set.subset_univ _)
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hst hcont hderiv hint
  exact h.symm

lemma m3_backwardLp_integral_eq
    [IsFiniteMeasure (vlasovMeasure f 0)] [IsProbabilityMeasure (vlasovMeasure f 0)]
    (hbase : PathLossProfile T f) (D : LinearisedPropagatorData 2 T f)
    {a : ℝ → Phase → ℝ} {A : ℝ}
    (ha : IsBackwardTest 2 T f D.Φ a)
    (hA : ∀ r ∈ profileTimeInterval T, IsCbOneBound (a r) A)
    {s t : ℝ} (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T)
    (hst : s ≤ t) :
    m3_backwardLp (μ := vlasovMeasure f 0) hA t -
        m3_backwardLp (μ := vlasovMeasure f 0) hA s =
      ∫ r in s..t, m3_backwardB D hA r := by
  let μ : Measure Phase := vlasovMeasure f 0
  let ν : Measure ℝ := volume.restrict (Set.uIoc s t)
  let νI : Measure ℝ := volume.restrict (Set.Ioc s t)
  have ha_cont : ContinuousOn (fun p : ℝ × Phase => a p.1 p.2)
      ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) :=
    ha.contDiffOn.continuousOn
  -- product integrability of `d` itself
  let ψ1 : Lp ℝ 2 μ := Lp.const 2 μ (1 : ℝ)
  have hInt1u := m3_backwardD_prod_integrable hbase D ha_cont hA hs ht ψ1
  have hψ1_prod : (fun p : ℝ × Phase => (ψ1 : Phase → ℝ) p.2) =ᵐ[ν.prod μ]
      fun _ => (1 : ℝ) := by
    have hq := Measure.quasiMeasurePreserving_snd (μ := ν) (ν := μ)
    exact hq.ae_eq_comp (Lp.coeFn_const (p := 2) (μ := μ) (c := (1 : ℝ)))
  have hIntD : Integrable (fun p : ℝ × Phase => m3_backwardD D a p.1 p.2)
      (ν.prod μ) := by
    refine hInt1u.congr ?_
    filter_upwards [hψ1_prod] with p hp
    simp [hp]
  have h_ae_z : ∀ᵐ z ∂μ, Integrable (fun r : ℝ => m3_backwardD D a r z) ν :=
    hIntD.swap.prod_right_ae
  have h_ae_zI : ∀ᵐ z ∂μ,
      IntegrableOn (fun r : ℝ => m3_backwardD D a r z) (Set.Ioc s t) volume := by
    filter_upwards [h_ae_z] with z hz
    simpa [ν, Set.uIoc_of_le hst, IntegrableOn] using hz
  have hFT : ∀ᵐ z ∂μ,
      (∫ r in Set.Ioc s t, m3_backwardD D a r z ∂(volume : Measure ℝ)) =
        a t z - a s z := by
    filter_upwards [h_ae_zI] with z hz
    have hintI : IntervalIntegrable (fun r : ℝ => m3_backwardD D a r z)
        volume s t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).2 hz
    have hfund := m3_pointwise_fundamental ha hs ht hst z hintI
    rw [← intervalIntegral.integral_of_le hst]
    exact hfund.symm
  apply ext_inner_right ℝ
  intro ψ
  have hLeft : ⟪m3_backwardLp (μ := μ) hA t -
        m3_backwardLp (μ := μ) hA s, ψ⟫_ℝ =
      ∫ z : Phase, (a t z - a s z) * (ψ : Phase → ℝ) z ∂μ := by
    rw [m3_inner_eq_integral_right]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (m3_backwardLp (μ := μ) hA t)
        (m3_backwardLp (μ := μ) hA s),
      m3_backwardLp_coeFn (μ := μ) hA ht,
      m3_backwardLp_coeFn (μ := μ) hA hs] with z hzsub hzt hzs
    rw [hzsub]
    simp [hzt, hzs]
  have hStep1 : ∫ z : Phase, (a t z - a s z) * (ψ : Phase → ℝ) z ∂μ =
      ∫ z : Phase, (ψ : Phase → ℝ) z *
        (∫ r in Set.Ioc s t, m3_backwardD D a r z ∂(volume : Measure ℝ)) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hFT] with z hz
    rw [← hz]
    ring
  have hIntψu := m3_backwardD_prod_integrable hbase D ha_cont hA hs ht ψ
  have hIntψIoc : Integrable
      (fun p : ℝ × Phase => (ψ : Phase → ℝ) p.2 * m3_backwardD D a p.1 p.2)
      (νI.prod μ) := by
    simpa [νI, Set.uIoc_of_le hst] using hIntψu
  let F : ℝ × Phase → ℝ := fun p =>
    (ψ : Phase → ℝ) p.2 * m3_backwardD D a p.1 p.2
  have hSwap : ∫ z : Phase, (ψ : Phase → ℝ) z *
        (∫ r in Set.Ioc s t, m3_backwardD D a r z ∂(volume : Measure ℝ)) ∂μ =
      ∫ r in Set.Ioc s t,
        (∫ z : Phase, (ψ : Phase → ℝ) z * m3_backwardD D a r z ∂μ)
        ∂(volume : Measure ℝ) := by
    have h1 := integral_prod_symm F hIntψIoc
    have h2 := integral_prod F hIntψIoc
    calc ∫ z : Phase, (ψ : Phase → ℝ) z *
          (∫ r in Set.Ioc s t, m3_backwardD D a r z ∂(volume : Measure ℝ)) ∂μ
        = ∫ z : Phase, (∫ r in Set.Ioc s t,
            (ψ : Phase → ℝ) z * m3_backwardD D a r z ∂(volume : Measure ℝ)) ∂μ := by
          refine integral_congr_ae (ae_of_all _ fun z => ?_)
          exact (integral_const_mul ((ψ : Phase → ℝ) z)
            (fun r : ℝ => m3_backwardD D a r z)).symm
      _ = ∫ p : ℝ × Phase, F p ∂(νI.prod μ) := by
          simpa [F, νI] using h1.symm
      _ = ∫ r in Set.Ioc s t,
            (∫ z : Phase, (ψ : Phase → ℝ) z * m3_backwardD D a r z ∂μ)
            ∂(volume : Measure ℝ) := by
          simpa [F, νI] using h2
  have hsubIoc : Set.Ioc s t ⊆ profileTimeInterval T := by
    intro r hr
    exact ⟨le_trans hs.1 (le_of_lt hr.1), le_trans hr.2 ht.2⟩
  have hInner_r : ∀ r ∈ profileTimeInterval T,
      (∫ z : Phase, (ψ : Phase → ℝ) z * m3_backwardD D a r z ∂μ) =
        ⟪m3_backwardB D hA r, ψ⟫_ℝ := by
    intro r hr
    rw [m3_inner_eq_integral_right]
    refine integral_congr_ae ?_
    filter_upwards [m3_backwardD_ae_eq_adjoint D hA hr] with z hz
    rw [hz]
    simp only [m3_backwardB]
    ring
  have hStep3 : ∫ r in Set.Ioc s t,
        (∫ z : Phase, (ψ : Phase → ℝ) z * m3_backwardD D a r z ∂μ)
        ∂(volume : Measure ℝ) =
      ∫ r in Set.Ioc s t, ⟪m3_backwardB D hA r, ψ⟫_ℝ ∂(volume : Measure ℝ) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact hInner_r r (hsubIoc hr)
  have hBcont : ContinuousOn (fun r : ℝ => m3_backwardB D hA r)
      (Set.Icc s t) :=
    (m3_backwardB_continuousOn D hA ha_cont).mono (fun r hr =>
      ⟨le_trans hs.1 hr.1, le_trans hr.2 ht.2⟩)
  have hBint : IntervalIntegrable (fun r : ℝ => m3_backwardB D hA r) volume s t :=
    hBcont.intervalIntegrable_of_Icc hst
  have hStep5 : ∫ r in s..t, ⟪m3_backwardB D hA r, ψ⟫_ℝ =
      ⟪∫ r in s..t, m3_backwardB D hA r, ψ⟫_ℝ := by
    have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm (innerSL ℝ ψ) hBint
    have h1 : ∀ r : ℝ, ⟪m3_backwardB D hA r, ψ⟫_ℝ =
        ⟪ψ, m3_backwardB D hA r⟫_ℝ := fun r => real_inner_comm _ _
    simp_rw [h1]
    have h2 : (fun r : ℝ => ⟪ψ, m3_backwardB D hA r⟫_ℝ) =
        fun r : ℝ => innerSL ℝ ψ (m3_backwardB D hA r) := by
      funext r
      rfl
    rw [h2, hcomm]
    change ⟪ψ, ∫ r in s..t, m3_backwardB D hA r⟫_ℝ =
      ⟪∫ r in s..t, m3_backwardB D hA r, ψ⟫_ℝ
    exact real_inner_comm _ _
  calc ⟪m3_backwardLp (μ := μ) hA t - m3_backwardLp (μ := μ) hA s, ψ⟫_ℝ
      = ∫ z : Phase, (a t z - a s z) * (ψ : Phase → ℝ) z ∂μ := hLeft
    _ = ∫ z : Phase, (ψ : Phase → ℝ) z *
          (∫ r in Set.Ioc s t, m3_backwardD D a r z ∂(volume : Measure ℝ)) ∂μ := hStep1
    _ = ∫ r in Set.Ioc s t,
          (∫ z : Phase, (ψ : Phase → ℝ) z * m3_backwardD D a r z ∂μ)
          ∂(volume : Measure ℝ) := hSwap
    _ = ∫ r in Set.Ioc s t, ⟪m3_backwardB D hA r, ψ⟫_ℝ
          ∂(volume : Measure ℝ) := hStep3
    _ = ∫ r in s..t, ⟪m3_backwardB D hA r, ψ⟫_ℝ := by
          rw [← intervalIntegral.integral_of_le hst]
    _ = ⟪∫ r in s..t, m3_backwardB D hA r, ψ⟫_ℝ := hStep5

end RieszChaos.ProofsB
