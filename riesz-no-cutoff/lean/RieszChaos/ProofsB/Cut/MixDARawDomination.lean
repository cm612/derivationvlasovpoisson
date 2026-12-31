module
public import RieszChaos.ProofsB.Mid.MidWeightedImpulseDomination
public import RieszChaos.ProofsB.Cut.MixJetAnnulusDerivative
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set Finset
open scoped Interval
set_option backward.isDefEq.respectTransparency true

set_option maxHeartbeats 650000 in
theorem cut_DA_physical_derivative_domination (V : CutTrial)
    (hm : CutMixture V.α V.T V.g V.flow.Φ V.F) :
    ∃ D : ℝ,0≤D ∧ ∀ s∈Icc 0 V.T,∀ u : ℝ,0≤u→u≤1→
      ∀ c B ν : ℝ,0<c→c≤B→0<ν→∀ p z : Phase,
      let R1 := midPhysicalSpatialWeight V.α V.flow.Φ (s+u) s c B p z
      let R2 := midPhysicalVelocityWeight V.α V.flow.Φ (s+u) s c B ν p z
      midRawDerivNorm V.α V.χ B c ν V.flow.Φ (s+u) s z p≤D*u*R1+D/ν*R2 ∧
      midRawDerivNorm V.α V.χ B c ν V.flow.Φ (s+u) s p z≤D*u*R1+D/ν*R2 := by
  obtain ⟨D,hD,H⟩ := cut_mix_raw_velocity_derivative_left V hm
  refine ⟨D,hD,?_⟩
  intro s hs u hu hu1 c B ν hc hcB hν p z R1 R2
  let Y := ‖relPos V.flow.Φ (s+u) s z p‖
  let W := ‖relVel V.flow.Φ (s+u) s z p‖
  have hY : ‖relPos V.flow.Φ (s+u) s p z‖=Y := by unfold Y relPos; exact norm_sub_rev _ _
  have hW : ‖relVel V.flow.Φ (s+u) s p z‖=W := by unfold W relVel; exact norm_sub_rev _ _
  have h1 := H s hs u hu hu1 c B ν hc hcB hν z.1 z.2 p
  have h2 := H s hs u hu hu1 c B ν hc hcB hν p.1 p.2 z
  change midRawDerivNorm V.α V.χ B c ν V.flow.Φ (s+u) s z p ≤
      (if c≤Y ∧ Y≤2*B then D*u*Y^(-(1+V.α)) else 0)+
      (if c≤Y ∧ Y≤2*B ∧ ν≤W ∧ W≤2*ν then D/ν*Y^(-V.α) else 0) at h1
  change midRawDerivNorm V.α V.χ B c ν V.flow.Φ (s+u) s p z ≤
      (if c≤‖relPos V.flow.Φ (s+u) s p z‖ ∧ ‖relPos V.flow.Φ (s+u) s p z‖≤2*B then
        D*u*‖relPos V.flow.Φ (s+u) s p z‖^(-(1+V.α)) else 0)+
      (if c≤‖relPos V.flow.Φ (s+u) s p z‖ ∧ ‖relPos V.flow.Φ (s+u) s p z‖≤2*B ∧ ν≤‖relVel V.flow.Φ (s+u) s p z‖ ∧ ‖relVel V.flow.Φ (s+u) s p z‖≤2*ν then
        D/ν*‖relPos V.flow.Φ (s+u) s p z‖^(-V.α) else 0) at h2
  rw [hY,hW] at h2
  have he : D*u*R1+D/ν*R2=
    (if c≤Y ∧ Y≤2*B then D*u*Y^(-(1+V.α)) else 0)+
    (if c≤Y ∧ Y≤2*B ∧ ν≤W ∧ W≤2*ν then D/ν*Y^(-V.α) else 0) := by
    change D*u*(if c≤Y ∧ Y≤2*B then Y^(-(1+V.α)) else 0)+D/ν*(if c≤Y ∧ Y≤2*B ∧ ν≤W ∧ W≤2*ν then Y^(-V.α) else 0)=_
    split_ifs <;> ring
  rw [he]
  exact ⟨h1,h2⟩

set_option maxHeartbeats 730000 in
theorem cut_DA_weighted_derivative_domination (V : CutTrial)
    (hm : CutMixture V.α V.T V.g V.flow.Φ V.F) :
    ∃ C : ℝ,0≤C ∧ ∀ s∈Icc 0 V.T,∀ u : ℝ,0≤u→u≤1→
      ∀ c B ν : ℝ,0<c→c≤B→0<ν→∀ p z : Phase,
      let S1 := ∑ j∈Finset.range (shellJ B (c/2)),
        ({w : Phase | ‖relPos V.flow.Φ (s+u) s w p‖≤ shellA B j}).indicator
          (fun _=>u*(shellA B j)^(-1-V.α)) z
      let S2 := ∑ j∈Finset.range (shellJ B (c/2)),
        ({w : Phase | ‖relPos V.flow.Φ (s+u) s w p‖≤ shellA B j}).indicator
          (fun _=>(shellA B j)^(-V.α)) z
      midRawDerivNorm V.α V.χ B c ν V.flow.Φ (s+u) s z p≤C*(S1+ν⁻¹*S2) ∧
      midRawDerivNorm V.α V.χ B c ν V.flow.Φ (s+u) s p z≤C*(S1+ν⁻¹*S2) := by
  obtain ⟨D,hD,H⟩ := cut_DA_physical_derivative_domination V hm
  let C := D*max ((2:ℝ)^(1+V.α)) ((2:ℝ)^V.α)
  have hC : 0≤C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro s hs u hu hu1 c B ν hc hcB hν p z S1 S2
  have hB : 0<B := hc.trans_le hcB
  let Y := ‖relPos V.flow.Φ (s+u) s z p‖
  let W := ‖relVel V.flow.Φ (s+u) s z p‖
  let J := Finset.range (shellJ B (c/2))
  let A (j : ℕ) := shellA B j
  have hA (j : ℕ) : 0<A j := shellA_pos hB j
  have hpow (q : ℝ) (j : ℕ) : (A j/2)^(-q)=(2:ℝ)^q*(A j)^(-q) := by
    rw [Real.div_rpow (hA j).le (by norm_num : 0≤(2:ℝ)),Real.rpow_neg (by norm_num : 0≤(2:ℝ)),div_inv_eq_mul,mul_comm]
  have h1 := mid_closed_annulus_power_le_shell hc hcB (p:=1+V.α) (by linarith [V.hα.1]) (r:=Y)
  have h2 := mid_closed_annulus_power_le_shell hc hcB (p:=V.α) (by linarith [V.hα.1]) (r:=Y)
  have h1' : D*u*midPhysicalSpatialWeight V.α V.flow.Φ (s+u) s c B p z≤
      D*(2:ℝ)^(1+V.α)*S1 := by
    change D*u*(if c≤Y ∧ Y≤2*B then Y^(-(1+V.α)) else 0)≤_
    refine (mul_le_mul_of_nonneg_left h1 (by positivity : 0≤D*u)).trans_eq ?_
    unfold S1
    rw [Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _=>?_ )
    change D*u*((A j/2)^(-(1+V.α))*(if Y≤A j then 1 else 0))=
      D*(2:ℝ)^(1+V.α)*({w : Phase | ‖relPos V.flow.Φ (s+u) s w p‖≤A j}).indicator (fun _=>u*(A j)^(-1-V.α)) z
    rw [hpow]
    have he : -(1+V.α)= -1-V.α := by ring
    rw [he]
    by_cases hj : Y≤A j
    · rw [if_pos hj,indicator_of_mem (show z∈{w : Phase | ‖relPos V.flow.Φ (s+u) s w p‖≤A j} from hj)]
      ring
    · rw [if_neg hj,indicator_of_notMem (show z∉{w : Phase | ‖relPos V.flow.Φ (s+u) s w p‖≤A j} from hj)]
      ring
  have h2' : D/ν*midPhysicalVelocityWeight V.α V.flow.Φ (s+u) s c B ν p z≤
      D*(2:ℝ)^V.α*ν⁻¹*S2 := by
    have h : midPhysicalVelocityWeight V.α V.flow.Φ (s+u) s c B ν p z≤(if c≤Y ∧ Y≤2*B then Y^(-V.α) else 0) := by
      change (if c≤Y ∧ Y≤2*B ∧ ν≤W ∧ W≤2*ν then Y^(-V.α) else 0)≤_
      by_cases hy : c≤Y ∧ Y≤2*B
      · rw [if_pos hy]; split_ifs <;> first | exact le_rfl | positivity
      · have hn : ¬(c≤Y ∧ Y≤2*B ∧ ν≤W ∧ W≤2*ν) := fun H=>hy ⟨H.1,H.2.1⟩
        rw [if_neg hy,if_neg hn]
    refine (mul_le_mul_of_nonneg_left (h.trans h2) (by positivity : 0≤D/ν)).trans_eq ?_
    unfold S2
    rw [Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _=>?_ )
    change D/ν*((A j/2)^(-V.α)*(if Y≤A j then 1 else 0))=
      D*(2:ℝ)^V.α*ν⁻¹*({w : Phase | ‖relPos V.flow.Φ (s+u) s w p‖≤A j}).indicator (fun _=>(A j)^(-V.α)) z
    rw [hpow]
    by_cases hj : Y≤A j
    · rw [if_pos hj,indicator_of_mem (show z∈{w : Phase | ‖relPos V.flow.Φ (s+u) s w p‖≤A j} from hj)]
      ring
    · rw [if_neg hj,indicator_of_notMem (show z∉{w : Phase | ‖relPos V.flow.Φ (s+u) s w p‖≤A j} from hj)]
      ring
  have hS10 : 0≤S1 := Finset.sum_nonneg (fun j _=>indicator_nonneg (fun _ _=>by positivity [hA j]) _)
  have hS20 : 0≤S2 := Finset.sum_nonneg (fun j _=>indicator_nonneg (fun _ _=>by positivity [hA j]) _)
  have hC1 : D*(2:ℝ)^(1+V.α)≤C := mul_le_mul_of_nonneg_left (le_max_left _ _) hD
  have hC2 : D*(2:ℝ)^V.α≤C := mul_le_mul_of_nonneg_left (le_max_right _ _) hD
  have HH : D*u*midPhysicalSpatialWeight V.α V.flow.Φ (s+u) s c B p z+D/ν*midPhysicalVelocityWeight V.α V.flow.Φ (s+u) s c B ν p z≤C*(S1+ν⁻¹*S2) := (add_le_add h1' h2').trans
    ((add_le_add (mul_le_mul_of_nonneg_right hC1 hS10)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2 (inv_nonneg.mpr hν.le)) hS20)).trans_eq (by ring))
  exact ⟨(H s hs u hu hu1 c B ν hc hcB hν p z).1.trans HH,(H s hs u hu hu1 c B ν hc hcB hν p z).2.trans HH⟩

set_option maxHeartbeats 730000 in
theorem cut_DA_weighted_impulse_domination (V : CutTrial)
    (hm : CutMixture V.α V.T V.g V.flow.Φ V.F) :
    ∃ C : ℝ,0≤C ∧ ∀ s∈Icc 0 V.T,∀ L : ℝ,0<L→L≤1→
      ∀ c B ν : ℝ,0<c→c≤B→0<ν→∀ p z : Phase,
      let F (u : ℝ) (p z : Phase) := midRawDerivNorm V.α V.χ B c ν V.flow.Φ (s+u) s p z
      let S1 := midSpatialDerivativeSum V.α V.flow.Φ s L B c p z
      let S2 := midDerivativeVelocitySum V.α V.flow.Φ s L B c p z
      (∫ u in (0:ℝ)..L,F u p z)≤C*(S1+ν⁻¹*S2) ∧
      (∫ u in (0:ℝ)..L,F u z p)≤C*(S1+ν⁻¹*S2) := by
  obtain ⟨C,hC,H⟩ := cut_DA_weighted_derivative_domination V hm
  refine ⟨C,hC,?_⟩
  intro s hs L hL hL1 c B ν hc hcB hν p z F S1 S2
  have hB : 0<B := hc.trans_le hcB
  have hs' : s∈profileTimeInterval V.T := ⟨hs.1,by linarith [hs.2]⟩
  let J := Finset.range (shellJ B (c/2))
  let a (j : ℕ) := shellA B j
  let E (j : ℕ) (u : ℝ) := {q : Phase | ‖relPos V.flow.Φ (s+u) s q p‖≤a j}
  let b1 (j : ℕ) (u : ℝ) := (E j u).indicator (fun _=>u*(a j)^(-1-V.α)) z
  let b2 (j : ℕ) (u : ℝ) := (E j u).indicator (fun _=>(a j)^(-V.α)) z
  let τ := volume.restrict (Ioc (0:ℝ) L)
  haveI : IsFiniteMeasure τ := ⟨by simp [τ]⟩
  have ha (j : ℕ) : 0<a j := shellA_pos hB j
  have hb2 (j : ℕ) : Integrable (b2 j) τ := by
    let E' := {q : ℝ×Phase | ‖relPos V.flow.Φ (s+clamp01 L q.1) s q.2 p‖≤a j}
    have hE' : MeasurableSet E' := measurableSet_visit_clamped_joint V.frame hs hL.le hL1 p (a j)
    have hm : Measurable (fun u : ℝ=>(u,z)) := measurable_id.prodMk measurable_const
    let G (u : ℝ) := (E'.indicator (fun _=>(a j)^(-V.α))) (u,z)
    have hGm : Measurable G := (measurable_const.indicator hE').comp hm
    have hGI : Integrable G τ := (integrable_const ((a j)^(-V.α))).mono' hGm.aestronglyMeasurable
      (ae_of_all _ fun u=>by
        by_cases hu : (u,z)∈E'
        · simp [G,hu,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (ha j).le _)]
        · simp [G,hu,Real.rpow_nonneg (ha j).le])
    refine hGI.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    simp [G,E',b2,E,Set.indicator,clamp01_eq_of_mem_Ioc hu]
  have hb1 (j : ℕ) : Integrable (b1 j) τ := by
    let E' := {q : ℝ×Phase | ‖relPos V.flow.Φ (s+clamp01 L q.1) s q.2 p‖≤a j}
    have hE' : MeasurableSet E' := measurableSet_visit_clamped_joint V.frame hs hL.le hL1 p (a j)
    have hm : Measurable (fun u : ℝ=>(u,z)) := measurable_id.prodMk measurable_const
    let G (u : ℝ) := (E'.indicator (fun q=>clamp01 L q.1*(a j)^(-1-V.α))) (u,z)
    have hGm : Measurable G := (((continuous_clamp01 L).measurable.comp measurable_fst).mul measurable_const |>.indicator hE').comp hm
    have hGI : Integrable G τ := (integrable_const (L*(a j)^(-1-V.α))).mono' hGm.aestronglyMeasurable (ae_of_all _ fun u=>by
        by_cases hu : (u,z)∈E'
        · have ht := clamp01_mem hL.le u
          simp only [G,indicator_of_mem hu,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg ht.1 (Real.rpow_nonneg (ha j).le _))]
          exact mul_le_mul_of_nonneg_right ht.2 (Real.rpow_nonneg (ha j).le _)
        · simp [G,hu]; positivity [ha j])
    refine hGI.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    simp [G,E',b1,E,Set.indicator,clamp01_eq_of_mem_Ioc hu]
  let G (u : ℝ) := C*((∑ j∈J,b1 j u)+ν⁻¹*(∑ j∈J,b2 j u))
  have hGI : Integrable G τ := ((integrable_finsetSum J (fun j _=>hb1 j)).add ((integrable_finsetSum J (fun j _=>hb2 j)).const_mul _)).const_mul _
  have hgEq : (∫ u,G u ∂τ)=C*(S1+ν⁻¹*S2) := by
    unfold G
    rw [integral_const_mul,integral_add (integrable_finsetSum J (fun j _=>hb1 j)) ((integrable_finsetSum J (fun j _=>hb2 j)).const_mul _),
      integral_const_mul,integral_finsetSum _ (fun j _=>hb1 j),integral_finsetSum _ (fun j _=>hb2 j)]
    have he1 (j : ℕ) : (∫ u,b1 j u ∂τ)=midSpatialDerivativeBallImpulse V.α V.flow.Φ s L (a j) p z := by
      rw [midSpatialDerivativeBallImpulse,intervalIntegral.integral_of_le hL.le]
    have he2 (j : ℕ) : (∫ u,b2 j u ∂τ)=midBallImpulse V.α V.flow.Φ s L (a j) p z := by
      rw [midBallImpulse,intervalIntegral.integral_of_le hL.le]
    simp_rw [he1,he2]
    rfl
  have hpoint : ∀ u∈Ioc 0 L,F u z p≤G u ∧ F u p z≤G u := by
    intro u hu
    exact H s hs u hu.1.le (hu.2.trans hL1) c B ν hc hcB hν p z
  rw [intervalIntegral.integral_of_le hL.le,intervalIntegral.integral_of_le hL.le,←hgEq]
  exact ⟨integral_mono_of_nonneg (ae_of_all _ fun _=>norm_nonneg _) hGI (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu; exact (hpoint u hu).2),
    integral_mono_of_nonneg (ae_of_all _ fun _=>norm_nonneg _) hGI (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu; exact (hpoint u hu).1)⟩

end RieszChaos.ProofsB
