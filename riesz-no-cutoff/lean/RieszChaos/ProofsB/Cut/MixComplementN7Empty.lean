module
public import RieszChaos.ProofsB.Mid.MidN7Empty
public import RieszChaos.ProofsB.Mid.MidOuterForceUniform
public import RieszChaos.ProofsB.Cut.MixComplementImpulse
public import RieszChaos.ProofsB.Cut.MixComplementOuterForce
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set Finset
open scoped ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 725000 in
theorem cut_mix_complement_N7_empty (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (hα2 : D.α ≤ 2) {d : ℝ} (hd : 0 ≤ d) (hdhalf : d < 1/2) (hdα : d ≤ 2-D.α) :
    ∃ L₀ C : ℝ,0<L₀ ∧ L₀≤1 ∧ 0≤C ∧
    ∀ N : ℕ,1≤N→∀ s∈Icc 0 D.T,∀ L : ℝ,0<L→L≤L₀→∀ c B ν e : ℝ,0<c→c≤B→4*B≤1→0<ν→0<e→e≤1→
    ∀ sourceJ : Bool,
    let A := n2A D.α (D.F N) D.χ B c ν L s D.flow.Φ
    let μ := vlasovMeasure (D.F N) s
    let F (q : Phase×Phase×Phase) := midOuterForce D.α e μ (if sourceJ then q.2.2 else q.1)
    ∀ g : Phase→Phase→Pos,Measurable (Function.uncurry g)→
    (∀ x : Pos,∀ j,ContDiff ℝ 1 (fun v : Pos=>g (x,v) j))→
    Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>g (q.1.1,v) q.2) q.1.2)→
    ∀ Q K M : ℝ,0≤Q→0≤K→0≤M→
    (∀ i j,‖g i j‖≤Q)→
    (∀ i j : Phase,‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2‖≤K)→
    (∀ i : Phase,∫ j,‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2‖^2 ∂μ≤M^2)→
    let D (q : Phase×Phase×Phase) := g (q.1.1,q.1.2+(N:ℝ)⁻¹•A q.1 q.2.1) q.2.2-g q.1 q.2.2
    (∫ p : (Phase×Phase×Phase)×Phase,(inner ℝ (D p.1) (F p.1 p.2))^2 ∂((μ.prod (μ.prod μ)).prod μ))≤
      (C*e^(-(1:ℝ)/2+d)*Real.sqrt L*(shellJ B c:ℝ)*B^d*M/(N:ℝ))^2 := by
  obtain ⟨CR,hCR,L₀,hL₀,hL₀1,HR⟩ := cut_mix_complement_impulse_rows D hm hα2
  obtain ⟨CE,hCE,HE⟩ := cut_mix_complement_outer_force D hm hd hdhalf hdα
  refine ⟨L₀,CR*CE,hL₀,hL₀1,mul_nonneg hCR hCE,?_⟩
  intro N hN₁ s hs L hL hLL c B ν e hc hcB hB4 hν he he1 sourceJ A μ F g hgm hgd hDgm Q K M hQ hK hM hgb hDb hDr Δ
  let α := D.α
  have hα := D.hα
  have hN : 0 < N := by omega
  let _ : IsProbabilityMeasure μ := D.prob N hN₁ s (profileTimeInterval_subset hs)
  obtain ⟨hAm,hAb,hAc,hAr⟩ := HR N hN₁ s hs L hL hLL c B ν d hc hcB hB4 hν hd hdhalf hdα
  have hFr := (HE N hN₁ s hs e he he1).2
  let R := CR*Real.sqrt L*(shellJ B c:ℝ)*B^d
  have hR : 0≤R := by unfold R; positivity [hc.trans_le hcB]
  have hA : N2.RowL2Bound μ A R := by
    exact ⟨fun i=>(hAr i).1,fun i=>(hAr i).2.1,fun i=>(Real.sqrt_le_sqrt (hAr i).2.2.1).trans_eq (Real.sqrt_sq hR),
      fun i=>(Real.sqrt_le_sqrt (hAr i).2.2.2).trans_eq (Real.sqrt_sq hR)⟩
  have hFm : Measurable (Function.uncurry F) := by
    have hF' : Measurable (Function.uncurry (midOuterForce α e μ)) := (mid_force_split_measurable α e μ).2
    have hm : Measurable (fun q : (Phase×Phase×Phase)×Phase=>(if sourceJ then q.1.2.2 else q.1.1,q.2)) := by
      cases sourceJ
      · exact measurable_fst.fst.prodMk measurable_snd
      · exact measurable_fst.snd.snd.prodMk measurable_snd
    change Measurable ((Function.uncurry (midOuterForce α e μ)) ∘ (fun q : (Phase×Phase×Phase)×Phase=>(if sourceJ then q.1.2.2 else q.1.1,q.2)))
    exact hF'.comp hm
  have hrow (i : Phase) (t : Pos) : ∫ j,‖g (i.1,i.2+t) j-g i j‖^2 ∂μ≤‖t‖^2*M^2 := by
    have hm : Measurable (fun q : ℝ×Phase=>‖fderiv ℝ (fun w : Pos=>g (i.1,w) q.2) (i.2+q.1•t)‖) := by
      have hmap : Measurable (fun q : ℝ×Phase=>((i.1,i.2+q.1•t),q.2)) :=
        (measurable_const.prodMk (measurable_const.add (measurable_fst.smul measurable_const))).prodMk measurable_snd
      exact (hDgm.comp hmap).norm
    exact mid_translated_difference_row g i.1 i.2 t hgm (hgd i.1) hm hQ hK hM hgb (fun w j=>hDb (i.1,w) j) (fun w=>hDr (i.1,w))
  have HX := mid_N7_empty (μ:=μ) hN A g F hAm hgm hFm
    (by positivity : 0≤2*L*c^(-α)) hQ (by positivity : 0≤2*Real.sqrt (e^(-(2*α))))
    hR hM (by positivity : 0≤CE*e^(-(1:ℝ)/2+d))
    hAb hgb
    (fun q m=>mid_outer_force_uniform (by linarith [hα.1]) he _ _) hA
    (fun q=>hFr (if sourceJ then q.2.2 else q.1)) hrow
  refine HX.trans_eq ?_
  unfold R
  ring
end RieszChaos.ProofsB
