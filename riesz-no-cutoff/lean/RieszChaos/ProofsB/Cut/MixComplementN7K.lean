module
public import RieszChaos.ProofsB.Mid.MidN7KVector
public import RieszChaos.ProofsB.Mid.MidOuterForceUniform
public import RieszChaos.ProofsB.Cut.MixComplementImpulse
public import RieszChaos.ProofsB.Cut.MixComplementOuterForce
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set Finset
open scoped ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 725000 in
theorem cut_mix_complement_N7_k (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (hα2 : D.α ≤ 2) {d : ℝ} (hd : 0 ≤ d) (hdhalf : d < 1/2) (hdα : d ≤ 2-D.α) :
    ∃ L₀ C : ℝ,0<L₀ ∧ L₀≤1 ∧ 0≤C ∧
    ∀ N : ℕ,1≤N→∀ s∈Icc 0 D.T,∀ L : ℝ,0<L→L≤L₀→∀ c B ν e : ℝ,0<c→c≤B→4*B≤1→0<ν→0<e→e≤1→
    ∀ sourceJ : Bool,
    let A := n2A D.α (D.F N) D.χ B c ν L s D.flow.Φ
    let μ := vlasovMeasure (D.F N) s
    ∀ i : Phase,
    let F (j : Phase) := midOuterForce D.α e μ (if sourceJ then j else i)
    ∀ g : Phase→Phase→Pos,Measurable (Function.uncurry g)→
    (∀ x : Pos,∀ j,ContDiff ℝ 2 (fun v : Pos=>g (x,v) j))→
    Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>g (q.1.1,v) q.2) q.1.2)→
    Measurable (fun q : Phase×Phase=>fderiv ℝ (fderiv ℝ (fun v : Pos=>g (q.1.1,v) q.2)) q.1.2)→
    ∀ K M : ℝ,0≤K→0≤M→
    (∀ i j : Phase,‖fderiv ℝ (fderiv ℝ (fun v : Pos=>g (i.1,v) j)) i.2‖≤K)→
    (∀ i : Phase,∫ j,‖fderiv ℝ (fderiv ℝ (fun v : Pos=>g (i.1,v) j)) i.2‖^2 ∂μ≤M^2)→
    (∫ q : Phase×Phase,(∫ k,⟪g (i.1,i.2+(N:ℝ)⁻¹•A i k) q.1-g i q.1,F q.1 q.2⟫_ℝ ∂μ)^2 ∂(μ.prod μ))≤
      (C*e^(-(1:ℝ)/2+d)*L*(shellJ B c:ℝ)^2*B^(2*d)*M/(N:ℝ)^2)^2 := by
  obtain ⟨CR,hCR,L₀,hL₀,hL₀1,HR⟩ := cut_mix_complement_impulse_rows D hm hα2
  obtain ⟨CE,hCE,HE⟩ := cut_mix_complement_outer_force D hm hd hdhalf hdα
  refine ⟨L₀,CR^2*CE,hL₀,hL₀1,by positivity,?_⟩
  intro N hN₁ s hs L hL hLL c B ν e hc hcB hB4 hν he he1 sourceJ A μ i F g hgm hgd hDgm hD2gm K M hK hM hDb hDr
  let α := D.α
  have hα := D.hα
  have hN : 0 < N := by omega
  let _ : IsProbabilityMeasure μ := D.prob N hN₁ s (profileTimeInterval_subset hs)
  obtain ⟨hAm,hAb,hAc,hAr⟩ := HR N hN₁ s hs L hL hLL c B ν d hc hcB hB4 hν hd hdhalf hdα
  have hFr := (HE N hN₁ s hs e he he1).2
  let R := CR*Real.sqrt L*(shellJ B c:ℝ)*B^d
  have hR : 0≤R := by unfold R; positivity [hc.trans_le hcB]
  have hA : ∫ k,‖A i k‖^2 ∂μ≤R^2 :=
    (hAr i).2.2.1
  have hA'm : Measurable (A i) := by
    have hm : Measurable (fun k : Phase=>(i,k)) := measurable_const.prodMk measurable_id
    change Measurable (Function.uncurry A ∘ (fun k : Phase=>(i,k)))
    exact hAm.comp hm
  have hFm : Measurable (Function.uncurry F) := by
    have hF' : Measurable (Function.uncurry (midOuterForce α e μ)) := (mid_force_split_measurable α e μ).2
    have hm : Measurable (fun q : Phase×Phase=>(if sourceJ then q.1 else i,q.2)) := by
      cases sourceJ
      · exact measurable_const.prodMk measurable_snd
      · exact measurable_fst.prodMk measurable_snd
    change Measurable ((Function.uncurry (midOuterForce α e μ)) ∘ (fun q : Phase×Phase=>(if sourceJ then q.1 else i,q.2)))
    exact hF'.comp hm
  have hmap : Measurable (fun q : Pos×Phase=>((i.1,q.1),q.2)) := (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have hgm' : Measurable (Function.uncurry (fun v j=>g (i.1,v) j)) := by
    change Measurable (Function.uncurry g ∘ (fun q : Pos×Phase=>((i.1,q.1),q.2)))
    exact hgm.comp hmap
  have hDm' : Measurable (fun q : Pos×Phase=>fderiv ℝ (fun v : Pos=>g (i.1,v) q.2) q.1) := hDgm.comp hmap
  have hD2m' : Measurable (fun q : Pos×Phase=>fderiv ℝ (fderiv ℝ (fun v : Pos=>g (i.1,v) q.2)) q.1) := hD2gm.comp hmap
  have HX := mid_N7_k_vector (μ:=μ) hN i.1 i.2 (A i) (fun v j=>g (i.1,v) j) F hA'm hgm' hFm (hgd i.1) hDm' hD2m'
    (by positivity : 0≤2*L*c^(-α)) hK (by positivity : 0≤2*Real.sqrt (e^(-(2*α))))
    hR hM (by positivity : 0≤CE*e^(-(1:ℝ)/2+d))
    (hAb i)
    (hAc i) hA (fun w j=>hDb (i.1,w) j) (fun w=>hDr (i.1,w))
    (fun j m=>mid_outer_force_uniform (by linarith [hα.1]) he _ _)
    (fun j=>hFr (if sourceJ then j else i))
  refine HX.trans_eq ?_
  congr 1
  unfold R
  have hbpow : (B^d)^2=B^(2*d) := by rw [←Real.rpow_natCast,←Real.rpow_mul (hc.trans_le hcB).le]; congr 1; ring
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hL.le,hbpow]
  ring
end RieszChaos.ProofsB
