module

public import RieszChaos.ProofsB.Cut.MixJetAnnulusVisit
public import RieszChaos.ProofsB.Mid.MidActualDerivativeRows
public import RieszChaos.ProofsB.Cut.MixJetFlow

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set

set_option maxHeartbeats 650000 in
theorem cut_mix_raw_velocity_derivative_left (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) :
    ∃ C : ℝ,0≤C ∧ ∀ s∈Icc 0 D.T,∀ u : ℝ,0≤u→u≤1→
      ∀ c B ν : ℝ,0<c→c≤B→0<ν→∀ x v : Pos,∀ p : Phase,
      let Y := relPos D.flow.Φ (s+u) s (x,v) p
      let W := relVel D.flow.Φ (s+u) s (x,v) p
      ‖fderiv ℝ (fun w : Pos=>rawKernel D.α D.χ B c ν D.flow.Φ (s+u) s (x,w) p) v‖≤
        (if c≤‖Y‖ ∧ ‖Y‖≤2*B then C*u*‖Y‖^(-(1+D.α)) else 0)+
        (if c≤‖Y‖ ∧ ‖Y‖≤2*B ∧ ν≤‖W‖ ∧ ‖W‖≤2*ν then C/ν*‖Y‖^(-D.α) else 0) := by
  obtain ⟨C,hC,H⟩ := mid_annulus_chain_bound D.hα.one_lt D.hχ
  have hJ := cut_mix_canonical_field_jet D hm (m := 4) (by omega)
  obtain ⟨L,hL,HL⟩ := cut_mix_flow_position_of_field D (by omega) hJ
  obtain ⟨_,⟨M,hM,HM⟩,_⟩ := cut_mix_flow_slice_of_field D (by omega) hJ
    (ContinuousLinearMap.snd ℝ Pos Pos)
  let K := max L M
  have hK := hL.trans (le_max_left L M)
  refine ⟨C*K,by positivity,?_⟩
  intro s hs u hu hu1 c B ν hc hcB hν x v p Y W
  have ht : s+u∈profileTimeInterval D.T := ⟨add_nonneg hs.1 hu,add_le_add hs.2 hu1⟩
  have hs' := profileTimeInterval_subset hs
  let F (w : Pos) := D.flow.Φ (s+u) s (x,w)
  have hF : ContDiff ℝ 1 F := (msh_Phi_contDiff D.frame ht hs').comp (contDiff_const.prodMk contDiff_id)
  let Y' (w : Pos) := relPos D.flow.Φ (s+u) s (x,w) p
  let W' (w : Pos) := relVel D.flow.Φ (s+u) s (x,w) p
  have hY : DifferentiableAt ℝ Y' v := (hF.differentiable one_ne_zero v).fst.sub (differentiableAt_const _)
  have hW : DifferentiableAt ℝ W' v := (hF.differentiable one_ne_zero v).snd.sub (differentiableAt_const _)
  have h1 : fderiv ℝ Y' v=fderiv ℝ (fun w : Pos=>(D.flow.Φ (s+u) s (x,w)).1) v := by
    have hd := ((hF.differentiable one_ne_zero v).fst.hasFDerivAt.sub_const (D.flow.Φ (s+u) s p).1).fderiv
    exact hd
  have h2 : fderiv ℝ W' v=fderiv ℝ (fun w : Pos=>(D.flow.Φ (s+u) s (x,w)).2) v := by
    have hd := ((hF.differentiable one_ne_zero v).snd.hasFDerivAt.sub_const (D.flow.Φ (s+u) s p).2).fderiv
    exact hd
  have hraw : (fun w : Pos=>rawKernel D.α D.χ B c ν D.flow.Φ (s+u) s (x,w) p)=
      (fun w=>(1-D.χ (‖W' w‖/ν)) • midAnnulusSpace D.α D.χ c B (Y' w)) := by
    funext w
    rw [rawKernel,cutFactor,mid_annulus_space_eq hc hcB,smul_smul,mul_comm]
  rw [hraw]
  have HH := H c B ν hc hcB hν Y' W' v hY hW
  rw [h1,h2] at HH
  have hpos : ‖fderiv ℝ (fun w : Pos => (D.flow.Φ (s+u) s (x,w)).1) v‖ ≤ K*u := by
    have H := HL s hs u ⟨hu,hu1⟩ 1 (by omega) (by omega) x v
    rw [norm_iteratedFDeriv_one] at H
    exact H.trans (mul_le_mul_of_nonneg_right (le_max_left L M) hu)
  have hvel : ‖fderiv ℝ (fun w : Pos => (D.flow.Φ (s+u) s (x,w)).2) v‖ ≤ K := by
    have H := HM (s+u) ht s hs' 1 (by omega) (by omega) x v
    rw [norm_iteratedFDeriv_one] at H
    exact H.trans (le_max_right L M)
  refine HH.trans (add_le_add ?_ ?_)
  · change (if c≤‖Y‖ ∧ ‖Y‖≤2*B then C*‖Y‖^(-(1+D.α))*‖fderiv ℝ (fun w : Pos=>(D.flow.Φ (s+u) s (x,w)).1) v‖ else 0)≤_
    split_ifs
    · exact (mul_le_mul_of_nonneg_left hpos (by positivity)).trans_eq (by ring)
    · rfl
  · change (if c≤‖Y‖ ∧ ‖Y‖≤2*B ∧ ν≤‖W‖ ∧ ‖W‖≤2*ν then C/ν*‖Y‖^(-D.α)*‖fderiv ℝ (fun w : Pos=>(D.flow.Φ (s+u) s (x,w)).2) v‖ else 0)≤_
    split_ifs
    · exact (mul_le_mul_of_nonneg_left hvel (by positivity)).trans_eq (by ring)
    · rfl

set_option maxHeartbeats 650000 in
private theorem cut_mix_physical_derivative_domination (V : CutTrial)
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

set_option maxHeartbeats 650000 in
theorem cut_mix_raw_derivative_rows (V : CutTrial)
    (hm : CutMixture V.α V.T V.g V.flow.Φ V.F) (hα2 : V.α≤2) :
    ∃ C : ℝ,0≤C ∧ ∀ N : ℕ,1≤N → ∀ s∈Icc 0 V.T,∀ u : ℝ,0≤u→u≤1→
      ∀ c B ν d : ℝ,0<c→c≤B→B≤1→0<ν→0≤d→d≤2-V.α→∀ p : Phase,
      let F := midRawDerivNorm V.α V.χ B c ν V.flow.Φ (s+u) s
      let μ := vlasovMeasure (V.F N) s
      Integrable (F p) μ ∧ Integrable (fun z=>F z p) μ ∧
      (∫ z,F p z ∂μ)≤C*(shellJ B c+1 : ℕ)*(u*B^d+ν^2*B^(1+d)) ∧
      (∫ z,F z p ∂μ)≤C*(shellJ B c+1 : ℕ)*(u*B^d+ν^2*B^(1+d)) := by
  obtain ⟨C1,C2,hC1,hC2,HR⟩ := cut_mix_physical_shell_rows V hm hα2
  obtain ⟨D,hD,HD⟩ := cut_mix_physical_derivative_domination V hm
  let C := D*max C1 C2
  have hC : 0≤C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro N hN s hs u hu hu1 c B ν d hc hcB hB1 hν hd hdα p F μ
  have hB : 0<B := hc.trans_le hcB
  have hs' : s∈profileTimeInterval V.T := ⟨hs.1,by linarith [hs.2]⟩
  have ht : s+u∈profileTimeInterval V.T := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  haveI : IsProbabilityMeasure μ := V.prob N hN s hs'
  let R1 := midPhysicalSpatialWeight V.α V.flow.Φ (s+u) s c B p
  let R2 := midPhysicalVelocityWeight V.α V.flow.Φ (s+u) s c B ν p
  let J : ℝ := shellJ B (c/2)
  have hJ0 : 0≤J := by unfold J; positivity
  have hJ : J≤((shellJ B c+1 : ℕ):ℝ) := by unfold J; exact_mod_cast mid_shell_count_half hB hc
  obtain ⟨h1I,h2I,h1,h2⟩ := HR N hN s hs' (s+u) ht c B ν d hc hcB hB1 hν hd hdα p
  have hF : Measurable (Function.uncurry F) :=
    mid_raw_derivative_fixed_measurable V.hα.one_lt V.frame V.hχ hs hu hu1 hc hcB hν
  have hdom (z : Phase) : F z p≤D*u*R1 z+D/ν*R2 z ∧ F p z≤D*u*R1 z+D/ν*R2 z :=
    HD s hs u hu hu1 c B ν hc hcB hν p z
  have hrow (G : Phase→ℝ) (hm : Measurable G) (h0 : ∀ z,0≤G z)
      (hG : ∀ z,G z≤D*u*R1 z+D/ν*R2 z) :
      Integrable G μ ∧ ∫ z,G z ∂μ≤C*(shellJ B c+1 : ℕ)*(u*B^d+ν^2*B^(1+d)) := by
    obtain ⟨hI,hR⟩ := mid_derivative_row_assembly G R1 R2 hm h0 h1I h2I hD hC1 hC2 hJ0 hB hu hν hG h1 h2
    exact ⟨hI,hR.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ hC) (by positivity))⟩
  have hm_pair1 : Measurable (fun z : Phase=>(p,z)) := (measurable_const : Measurable (fun _ : Phase=>p)).prodMk measurable_id
  have hm_pair2 : Measurable (fun z : Phase=>(z,p)) := measurable_id.prodMk (measurable_const : Measurable (fun _ : Phase=>p))
  have hF0 : Measurable (fun q : Phase×Phase=>F q.1 q.2) := hF
  have hm1 : Measurable (F p) := by
    have hm : Measurable ((fun q : Phase×Phase=>F q.1 q.2) ∘ (fun z : Phase=>(p,z))) :=
      hF0.comp hm_pair1
    exact hm
  have hm2 : Measurable (fun z=>F z p) := by
    have hm : Measurable ((fun q : Phase×Phase=>F q.1 q.2) ∘ (fun z : Phase=>(z,p))) :=
      hF0.comp hm_pair2
    exact hm
  have hnonneg (p z : Phase) : 0≤F p z := by change 0≤‖fderiv ℝ (fun w : Pos=>rawKernel V.α V.χ B c ν V.flow.Φ (s+u) s (p.1,w) z) p.2‖; exact norm_nonneg _
  obtain ⟨hI1,hR1⟩ := hrow (F p) hm1 (hnonneg p) (fun z=>(hdom z).2)
  obtain ⟨hI2,hR2⟩ := hrow (fun z=>F z p) hm2 (fun z=>hnonneg z p) (fun z=>(hdom z).1)
  exact ⟨hI1,hI2,hR1,hR2⟩

set_option maxHeartbeats 550000 in
theorem cut_mix_raw_derivative_uniform (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) :
    ∃ C : ℝ,0≤C ∧ ∀ s∈Icc 0 D.T,∀ u : ℝ,0≤u→u≤1→
      ∀ c B ν : ℝ,0<c→c≤B→0<ν→∀ x v : Pos,∀ p : Phase,
      ‖fderiv ℝ (fun w : Pos=>rawKernel D.α D.χ B c ν D.flow.Φ (s+u) s (x,w) p) v‖≤
        C*(c^(-(1+D.α))+ν⁻¹*c^(-D.α)) := by
  obtain ⟨C,hC,H⟩ := cut_mix_raw_velocity_derivative_left D hm
  refine ⟨C,hC,?_⟩
  intro s hs u hu hu1 c B ν hc hcB hν x v p
  have H' := H s hs u hu hu1 c B ν hc hcB hν x v p
  dsimp only at H'
  refine H'.trans ?_
  let Y := ‖relPos D.flow.Φ (s+u) s (x,v) p‖
  let W := ‖relVel D.flow.Φ (s+u) s (x,v) p‖
  change (if c≤Y ∧ Y≤2*B then C*u*Y^(-(1+D.α)) else 0)+
      (if c≤Y ∧ Y≤2*B ∧ ν≤W ∧ W≤2*ν then C/ν*Y^(-D.α) else 0)≤_
  rw [mul_add]
  apply add_le_add
  · split_ifs with h
    · have hC' : C*u≤C := mul_le_of_le_one_right hC hu1
      exact mul_le_mul hC' (Real.rpow_le_rpow_of_nonpos hc h.1 (by linarith [D.hα.one_lt])) (by positivity) hC
    · positivity
  · split_ifs with h
    · refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hc h.1 (by linarith [D.hα.one_lt])) (by positivity : 0≤C/ν)).trans_eq ?_
      ring
    · positivity

end RieszChaos.ProofsB
