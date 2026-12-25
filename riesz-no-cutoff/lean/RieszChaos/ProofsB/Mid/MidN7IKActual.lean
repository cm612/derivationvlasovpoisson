module
public import RieszChaos.ProofsB.Mid.MidN7IKVector
public import RieszChaos.ProofsB.Mid.MidMajorantUniform
public import RieszChaos.ProofsB.Mid.MidOuterForceUniform
public import RieszChaos.ProofsB.Mid.MidImpulseCenterExact
public import RieszChaos.ProofsB.Mid.MidImpulseJointMeas
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set Finset
open scoped ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
/-- Physical ik-column at fixed j: true A, actual common translation,
enlarged majorant and actual centered outer force. Only M3 g-side
regularity and Hessian first row are explicit. -/
theorem mid_N7_ik_actual {α T d : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hα2 : α≤2) (hd : 0≤d) (hdhalf : d<1/2) (hdα : d≤2-α)
    (hb : StrongProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ L₀ C K C' : ℝ,0<L₀ ∧ L₀≤1 ∧ 0≤C ∧ 0≤K ∧ 0≤C' ∧
    ∀ s∈Icc 0 T,∀ L : ℝ,0<L→L≤L₀→∀ c B ν e : ℝ,0<c→c≤B→4*B≤1→0<ν→ν≤1→0<e→e≤1→
    ∀ N : ℕ,0<N→
    (1+C+K*C)*((c^(-1+d)+L^3*c^(-2+d))/((N:ℝ)*ν))≤1/4→C*L/(N:ℝ)≤1/4→
    ∀ sourceJ : Bool,∀ j : Phase,
    let A := n2A α f χ B c ν L s Φ
    let μ := vlasovMeasure f s
    let F (i : Phase) := midOuterForce α e μ (if sourceJ then j else i)
    ∀ g : Phase→Pos,Measurable g→(∀ x : Pos,ContDiff ℝ 2 (fun v : Pos=>g (x,v)))→
    Measurable (fun i : Phase=>fderiv ℝ (fun v : Pos=>g (i.1,v)) i.2)→
    Measurable (fun i : Phase=>fderiv ℝ (fderiv ℝ (fun v : Pos=>g (i.1,v))) i.2)→
    ∀ Q P H R : ℝ,0≤Q→0≤P→0≤H→0≤R→(∀ i,‖g i‖≤Q)→
    (∀ i : Phase,‖fderiv ℝ (fun v : Pos=>g (i.1,v)) i.2‖≤P)→
    (∀ i : Phase,‖fderiv ℝ (fderiv ℝ (fun v : Pos=>g (i.1,v))) i.2‖≤H)→
    (∫ i : Phase,‖fderiv ℝ (fderiv ℝ (fun v : Pos=>g (i.1,v))) i.2‖ ∂μ≤R)→
    (∫ m,(∫ q : Phase×Phase,⟪g (q.1.1,q.1.2+(N:ℝ)⁻¹•A q.1 q.2)-g q.1,F q.1 m⟫_ℝ ∂(μ.prod μ))^2 ∂μ)
      ≤(C'*e^(-(1:ℝ)/2+d)*L*(shellJ B c:ℝ)^2*B^(2*d)*R/(N:ℝ)^2)^2 := by
  obtain ⟨L₀,C,K,E,C₀,C₂,hL₀,hL₀1,hC,hK,hE,hC₀,hC₂,HM⟩ := mid_physical_common_majorant hα hα2 hd hdhalf hdα hb hframe hχ
  obtain ⟨CF,hCF,HF⟩ := mid_force_split_rows hα.1 hd hdhalf (by linarith) hb.toBaseProfile hframe
  obtain ⟨CS,hCS,HS⟩ := mid_impulse_uniform hα.1 hb.toBaseProfile hframe hχ
  refine ⟨L₀,C,K,E*C₂*CF,hL₀,hL₀1,hC,hK,by positivity,?_⟩
  intro s hs L hL hLL c B ν e hc hcB hB4 hν hν1 he he1 N hN hsmall hsmallL sourceJ j A μ F g hgm hgd hDgm hD2gm Q P H R hQ hP hH hR hgb hDgb hD2gb hD2r
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  haveI : IsProbabilityMeasure μ := hb.toBaseProfile.isProbabilityMeasure_vlasovMeasure hframe hs'
  have hL1 := hLL.trans hL₀1
  have htri (u : ℝ) (hu : u∈Icc 0 L) : |1-u/L|≤1 := by
    rw [abs_le]; exact ⟨by have := (div_le_one hL).mpr hu.2; linarith,by have := div_nonneg hu.1 hL.le; linarith⟩
  have hmtri : Measurable (fun u : ℝ=>1-u/L) := measurable_const.sub (measurable_id.div_const _)
  obtain ⟨hAm,_⟩ := mid_impulse_joint_measurable hα.1 hb.toBaseProfile hframe hχ hs hL hL1 hc hcB hν (fun u=>1-u/L) hmtri htri
  change Measurable (Function.uncurry A) at hAm
  obtain ⟨hM',hM0,hMrow,Hshift⟩ := HM s hs L hL hLL c B ν hc hcB hB4 hν hν1 N hN hsmall hsmallL
  let M (q : Phase×Phase) := midCenteredMajorant α Φ s L B c d C₀ q.1 q.2
  let BM := (4:ℝ)^α*∑ k∈Finset.range (shellJ B c),(2*shellA B k)^(-α)*L+C₀*L*(shellJ B c:ℝ)*B^(1+d)
  have hBM : 0≤BM := by
    unfold BM
    apply add_nonneg
    · exact mul_nonneg (Real.rpow_nonneg (by norm_num : (0:ℝ)≤4) _) (Finset.sum_nonneg (fun k _=>mul_nonneg (Real.rpow_nonneg (by positivity [shellA_pos (hc.trans_le hcB) k]) _) hL.le))
    · exact mul_nonneg (mul_nonneg (mul_nonneg hC₀ hL.le) (Nat.cast_nonneg _)) (Real.rpow_nonneg (hc.trans_le hcB).le _)
  let C₂' := Real.sqrt C₂*Real.sqrt L*(shellJ B c:ℝ)*B^d
  have hC₂' : 0≤C₂' := by unfold C₂'; positivity [hc.trans_le hcB]
  have hMr (i : Phase) : ∫ k,M (i,k)^2 ∂μ≤C₂'^2 := by
    refine (hMrow i).2.trans_eq ?_
    unfold C₂'
    have hbpow : (B^d)^2=B^(2*d) := by rw [←Real.rpow_natCast,←Real.rpow_mul (hc.trans_le hcB).le]; congr 1; ring
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hC₂,Real.sq_sqrt hL.le,hbpow]
  have hFm : Measurable (Function.uncurry F) := by
    have hF' : Measurable (Function.uncurry (midOuterForce α e μ)) := (mid_force_split_measurable α e μ).2
    have hm : Measurable (fun q : Phase×Phase=>(if sourceJ then j else q.1,q.2)) := by
      cases sourceJ
      · exact measurable_fst.prodMk measurable_snd
      · exact measurable_const.prodMk measurable_snd
    change Measurable ((Function.uncurry (midOuterForce α e μ)) ∘ (fun q : Phase×Phase=>(if sourceJ then j else q.1,q.2)))
    exact hF'.comp hm
  have hcost (l : ℝ) (hl : l∈Ioc (0:ℝ) 1) (H' : Phase×Phase→ℝ≥0∞) (hHm : Measurable H') :
      (∫⁻ q,H' ((q.1.1,q.1.2+(l/(N:ℝ))•A q.1 q.2),(q.2.1,q.2.2+(l/(N:ℝ))•A q.1 q.2)) ∂(μ.prod μ))≤
        ENNReal.ofReal E*(∫⁻ q,H' q ∂(μ.prod μ)) := (Hshift l hl.1.le hl.2).2.1 H' hHm
  have hmajor (l : ℝ) (hl : l∈Ioc (0:ℝ) 1) (q : Phase×Phase) :
      ‖A q.1 q.2‖^2≤(M ((q.1.1,q.1.2+(l/(N:ℝ))•A q.1 q.2),(q.2.1,q.2.2+(l/(N:ℝ))•A q.1 q.2)))^2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((Hshift l hl.1.le hl.2).2.2 (fun u=>1-u/L) htri q) 2
  have HX := mid_N7_ik_vector (μ:=μ) (N:=N) A M g F hAm hM' hgm hFm hgd hDgm hD2gm
    (by positivity : 0≤2*L*c^(-α)) hBM hQ hP hH (by positivity : 0≤2*Real.sqrt (e^(-(2*α)))) hE.le hC₂' hR (by positivity : 0≤CF*e^(-(1:ℝ)/2+d))
    (fun i k=>(HS s hs L hL hL1 c B ν hc hcB hν (fun u=>1-u/L) hmtri htri i k).1)
    (fun i=>mid_impulse_center_exact hα.1 hb.toBaseProfile hframe hχ hs hL hL1 hc hcB hν (fun u=>1-u/L) hmtri htri i)
    (fun q=>mid_majorant_uniform hL.le (hc.trans_le hcB) hC₀ q.1 q.2) hMr hgb hDgb hD2gb hD2r
    (fun i m=>mid_outer_force_uniform (by linarith [hα.1]) he _ _)
    (fun i=>(HF s hs' e he he1 (if sourceJ then j else i)).2.2.2.2.2.2) (fun x v w m=>by cases sourceJ <;> rfl) hcost hmajor
  refine HX.trans_eq ?_
  congr 1
  unfold C₂'
  have hbpow : (B^d)^2=B^(2*d) := by rw [←Real.rpow_natCast,←Real.rpow_mul (hc.trans_le hcB).le]; congr 1; ring
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hC₂,Real.sq_sqrt hL.le,hbpow]
  ring
end RieszChaos.ProofsB
