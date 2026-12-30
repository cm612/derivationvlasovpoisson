module
public import RieszChaos.ProofsB.Mid.MidN7Empty
public import RieszChaos.ProofsB.Mid.MidOuterForceUniform
public import RieszChaos.ProofsB.Mid.MidImpulseSecondRow
public import RieszChaos.ProofsB.Mid.MidImpulseCenterExact
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set Finset
open scoped ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
/-- Physical N7 empty projection column, for either force source,
with actual A/N and centered outer force. M3's derivative second
row and fixed-cutoff legitimacy are the only remaining inputs. -/
theorem mid_N7_empty_actual {α T d : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hα2 : α≤2) (hd : 0≤d) (hdhalf : d<1/2) (hdα : d≤2-α)
    (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ L₀ C : ℝ,0<L₀ ∧ L₀≤1 ∧ 0≤C ∧
    ∀ s∈Icc 0 T,∀ L : ℝ,0<L→L≤L₀→∀ c B ν e : ℝ,0<c→c≤B→4*B≤1→0<ν→0<e→e≤1→
    ∀ N : ℕ,0<N→∀ sourceJ : Bool,
    let A := n2A α f χ B c ν L s Φ
    let μ := vlasovMeasure f s
    let F (q : Phase×Phase×Phase) := midOuterForce α e μ (if sourceJ then q.2.2 else q.1)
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
  obtain ⟨CR,hCR,L₀,hL₀,hL₀1,HR⟩ := mid_impulse_second_row hα hα2 hb hframe
  obtain ⟨CE,hCE,HE⟩ := mid_force_split_rows hα.1 hd hdhalf (by linarith) hb hframe
  obtain ⟨CS,hCS,HS⟩ := mid_impulse_uniform hα.1 hb hframe hχ
  refine ⟨L₀,CR*CE,hL₀,hL₀1,mul_nonneg hCR hCE,?_⟩
  intro s hs L hL hLL c B ν e hc hcB hB4 hν he he1 N hN sourceJ A μ F g hgm hgd hDgm Q K M hQ hK hM hgb hDb hDr D
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  haveI : IsProbabilityMeasure μ := hb.isProbabilityMeasure_vlasovMeasure hframe hs'
  have hL1 := hLL.trans hL₀1
  have htri (u : ℝ) (hu : u∈Icc 0 L) : |1-u/L|≤1 := by
    rw [abs_le]; exact ⟨by have := (div_le_one hL).mpr hu.2; linarith,by have := div_nonneg hu.1 hL.le; linarith⟩
  have hmtri : Measurable (fun u : ℝ=>1-u/L) := measurable_const.sub (measurable_id.div_const _)
  obtain ⟨hAm,_⟩ := mid_impulse_joint_measurable hα.1 hb hframe hχ hs hL hL1 hc hcB hν (fun u=>1-u/L) hmtri htri
  change Measurable (Function.uncurry A) at hAm
  let R := CR*Real.sqrt L*(shellJ B c:ℝ)*B^d
  have hR : 0≤R := by unfold R; positivity [hc.trans_le hcB]
  have hA : N2.RowL2Bound μ A R := by
    have H := HR s hs L hL hLL c B ν d hc hcB hB4 hν hd hdhalf hdα χ hχ (fun u=>1-u/L) hmtri htri
    exact ⟨fun i=>(H i).1,fun i=>(H i).2.1,fun i=>(Real.sqrt_le_sqrt (H i).2.2.1).trans_eq (Real.sqrt_sq hR),
      fun i=>(Real.sqrt_le_sqrt (H i).2.2.2).trans_eq (Real.sqrt_sq hR)⟩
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
    (fun i k=>(HS s hs L hL hL1 c B ν hc hcB hν (fun u=>1-u/L) hmtri htri i k).1) hgb
    (fun q m=>mid_outer_force_uniform (by linarith [hα.1]) he _ _) hA
    (fun q=>(HE s hs' e he he1 (if sourceJ then q.2.2 else q.1)).2.2.2.2.2.2) hrow
  refine HX.trans_eq ?_
  unfold R
  ring
end RieszChaos.ProofsB
