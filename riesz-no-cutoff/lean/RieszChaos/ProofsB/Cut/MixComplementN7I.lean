module
public import RieszChaos.ProofsB.Mid.MidN7IVector
public import RieszChaos.ProofsB.Cut.MixComplementN7ILinear
public import RieszChaos.ProofsB.Mid.MidOuterForceUniform
public import RieszChaos.ProofsB.Cut.MixComplementImpulse
public import RieszChaos.ProofsB.Mid.MidImpulseCenterExact
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set Finset
open scoped ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 755000 in
theorem cut_mix_complement_N7_i (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (hα2 : D.α ≤ 2) {d : ℝ} (hd : 0 ≤ d) (hdhalf : d < 1/2) (hdα : d ≤ 2-D.α) :
    ∃ L₀ C₁ C₂ : ℝ, 0 < L₀ ∧ L₀ ≤ 1 ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
    ∀ {N : ℕ}, 1 ≤ N → ∀ {s : ℝ}, s ∈ Icc 0 D.T →
      ∀ {K₀ : ℝ}, cut_nine_slice (D.F N) s K₀ →
      ∀ L : ℝ, 0 < L → L ≤ L₀ →
      ∀ c B ν e : ℝ, 0 < c → c ≤ B → B ≤ L → 4*B ≤ 1 → 0 < ν → ν ≤ 1 → 0 < e → e ≤ 1 →
      ∀ sourceJ : Bool,
    let A := n2A D.α (D.F N) D.χ B c ν L s D.flow.Φ
    let μ := vlasovMeasure (D.F N) s
    ∀ k : Phase,
    let F (i j : Phase) := midOuterForce D.α e μ (if sourceJ then j else i)
    ∀ g : Phase→Phase→Pos,Measurable (Function.uncurry g)→
    (∀ x : Pos,∀ j,ContDiff ℝ 2 (fun v : Pos=>g (x,v) j))→
    Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>g (q.1.1,v) q.2) q.1.2)→
    Measurable (fun q : Phase×Phase=>fderiv ℝ (fderiv ℝ (fun v : Pos=>g (q.1.1,v) q.2)) q.1.2)→
    ∀ K Q G M : ℝ,0≤K→0≤Q→0≤G→0≤M→
    (∀ i j,‖g i j‖≤Q)→
    (∀ i j : Phase,‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2‖≤Q)→
    (∀ i,∫ j,‖g i j‖^2 ∂μ≤G^2)→
    (∀ i j : Phase,‖fderiv ℝ (fderiv ℝ (fun v : Pos=>g (i.1,v) j)) i.2‖≤K)→
    (∀ i : Phase,∫ j,‖fderiv ℝ (fderiv ℝ (fun v : Pos=>g (i.1,v) j)) i.2‖^2 ∂μ≤M^2)→
    (∫ q : Phase×Phase,(∫ i,⟪g (i.1,i.2+(N:ℝ)⁻¹•A i k) q.1-g i q.1,F i q.1 q.2⟫_ℝ ∂μ)^2 ∂(μ.prod μ))≤
      2*(C₁*(K₀+1)*e^(-(1:ℝ)/2+d)*(shellJ B c+1:ℕ)*L^2*B^d*G/(N:ℝ)+C₂*e^(-(1:ℝ)/2+d)*L*(shellJ B c:ℝ)^2*B^(2*d)*M/(N:ℝ)^2)^2 := by
  obtain ⟨CR,hCR,L₀,hL₀,hL₀1,HR⟩ := cut_mix_complement_impulse_rows D hm hα2
  obtain ⟨CE,hCE,HE⟩ := cut_mix_complement_outer_force D hm hd hdhalf hdα
  obtain ⟨L₁,CL,hL₁,hL₁1,hCL,HL⟩ := cut_mix_complement_N7_i_linear D hm hα2 hd hdhalf hdα
  refine ⟨min L₀ L₁,CL,CR^2*CE,lt_min hL₀ hL₁,(min_le_left _ _).trans hL₀1,hCL,by positivity,?_⟩
  intro N hN₁ s hs K₀ S L hL hLL c B ν e hc hcB hBL hB4 hν hν1 he he1 sourceJ A μ k F g hgm hgd hDgm hD2gm K Q G M hK hQ hG hM hgb hDgb hgr hDb hDr
  let α := D.α
  have hα := D.hα
  have hN : 0 < N := by omega
  let _ : IsProbabilityMeasure μ := S.prob
  obtain ⟨hAm,hAb,_,hAr⟩ := HR N hN₁ s hs L hL (hLL.trans (min_le_left _ _)) c B ν d hc hcB hB4 hν hd hdhalf hdα
  have hFr := (HE N hN₁ s hs e he he1).2
  let R := CR*Real.sqrt L*(shellJ B c:ℝ)*B^d
  have hR : 0≤R := by unfold R; positivity [hc.trans_le hcB]
  have hA : ∫ i,‖A i k‖^2 ∂μ≤R^2 :=
    (hAr k).2.2.2
  have hA'm : Measurable (fun i=>A i k) := by
    have hm : Measurable (fun i : Phase=>(i,k)) := measurable_id.prodMk measurable_const
    change Measurable (Function.uncurry A ∘ (fun i : Phase=>(i,k)))
    exact hAm.comp hm
  have hFm : Measurable (fun q : Phase×Phase×Phase=>F q.1 q.2.1 q.2.2) := by
    have hF' : Measurable (Function.uncurry (midOuterForce α e μ)) := (mid_force_split_measurable α e μ).2
    have hm : Measurable (fun q : Phase×Phase×Phase=>(if sourceJ then q.2.1 else q.1,q.2.2)) := by
      cases sourceJ
      · exact measurable_fst.prodMk measurable_snd.snd
      · exact measurable_snd.fst.prodMk measurable_snd.snd
    change Measurable ((Function.uncurry (midOuterForce α e μ)) ∘ (fun q : Phase×Phase×Phase=>(if sourceJ then q.2.1 else q.1,q.2.2)))
    exact hF'.comp hm
  let P := CL*(K₀+1)*e^(-(1:ℝ)/2+d)*(shellJ B c+1:ℕ)*L^2*B^d*G
  have hP : 0≤P := by unfold P; positivity [hc.trans_le hcB,S.nonneg]
  have Hlin := HL hN₁ hs S L hL (hLL.trans (min_le_right _ _)) c B ν e hc hcB hBL hB4 hν hν1 he he1 sourceJ k
    g hgm (fun x j=>(hgd x j).differentiable (by norm_num)) hDgm Q G hQ hG hgb hDgb hgr
  have HX := mid_N7_i_vector (μ:=μ) hN (fun i=>A i k) g F hA'm hgm hFm hgd hDgm hD2gm
    (by positivity : 0≤2*L*c^(-α)) hK (by positivity : 0≤2*Real.sqrt (e^(-(2*α))))
    hR hM (by positivity : 0≤CE*e^(-(1:ℝ)/2+d)) hQ hP
    (fun i => hAb i k)
    hA hDgb hDb hDr
    (fun i j m=>mid_outer_force_uniform (by linarith [hα.1]) he _ _)
    (fun i j => hFr (if sourceJ then j else i)) Hlin
  refine HX.trans_eq ?_
  unfold P R
  have hbpow : (B^d)^2=B^(2*d) := by rw [←Real.rpow_natCast,←Real.rpow_mul (hc.trans_le hcB).le]; congr 1; ring
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hL.le,hbpow]
  ring
end RieszChaos.ProofsB
