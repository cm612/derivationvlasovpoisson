module
public import RieszChaos.ProofsB.Cut.MixJetCommonShift
public import RieszChaos.ProofsB.Cut.MixComplementImpulse
public import RieszChaos.ProofsB.Cut.MixComplementOuterForce
public import RieszChaos.ProofsB.Mid.MidN7IKVector
public import RieszChaos.ProofsB.Mid.MidMajorantUniform
public import RieszChaos.ProofsB.Mid.MidOuterForceUniform
public import RieszChaos.ProofsB.Mid.MidImpulseCenterExact
public import RieszChaos.ProofsB.Mid.MidImpulseJointMeas
@[expose] public section
namespace RieszChaos.ProofsB
open Filter RieszChaos RieszChaos.N2 MeasureTheory Set Finset
open scoped ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 770000 in
theorem cut_mix_complement_N7_ik (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (hα2 : D.α ≤ 2) {d ε δ₀ : ℝ} (hd : 0 ≤ d) (hdhalf : d < 1/2)
    (hdα : d ≤ 2-D.α) (hε : 0 < ε) (hδ : 0 < δ₀) :
    ∃ L₀ C K C' : ℝ,0<L₀ ∧ L₀≤1 ∧ 0≤C ∧ 0≤K ∧ 0≤C' ∧
    ∀ᶠ N : ℕ in Filter.atTop, 1 ≤ N ∧
    ∀ s∈Icc 0 D.T,∀ L : ℝ,0<L→L≤L₀→∀ c B ν e : ℝ,0<c→c≤B→4*B≤1→0<ν→ν≤1→0<e→e≤1→
    (1+C*(N:ℝ)^ε+K*(C*(N:ℝ)^ε))*((c^(-1+d)+L^3*c^(-2+d))/((N:ℝ)*ν))≤1/4 →
    C*(N:ℝ)^ε*L/(N:ℝ)≤1/4 →
    C*c^(-1+d)/((N:ℝ)*ν)≤(N:ℝ)^(-δ₀) →
    ∀ sourceJ : Bool,∀ j : Phase,
    let A := n2A D.α (D.F N) D.χ B c ν L s D.flow.Φ
    let μ := vlasovMeasure (D.F N) s
    let F (i : Phase) := midOuterForce D.α e μ (if sourceJ then j else i)
    ∀ g : Phase→Pos,Measurable g→(∀ x : Pos,ContDiff ℝ 2 (fun v : Pos=>g (x,v)))→
    Measurable (fun i : Phase=>fderiv ℝ (fun v : Pos=>g (i.1,v)) i.2)→
    Measurable (fun i : Phase=>fderiv ℝ (fderiv ℝ (fun v : Pos=>g (i.1,v))) i.2)→
    ∀ Q P H R : ℝ,0≤Q→0≤P→0≤H→0≤R→(∀ i,‖g i‖≤Q)→
    (∀ i : Phase,‖fderiv ℝ (fun v : Pos=>g (i.1,v)) i.2‖≤P)→
    (∀ i : Phase,‖fderiv ℝ (fderiv ℝ (fun v : Pos=>g (i.1,v))) i.2‖≤H)→
    (∫ i : Phase,‖fderiv ℝ (fderiv ℝ (fun v : Pos=>g (i.1,v))) i.2‖ ∂μ≤R)→
    (∫ m,(∫ q : Phase×Phase,⟪g (q.1.1,q.1.2+(N:ℝ)⁻¹•A q.1 q.2)-g q.1,F q.1 m⟫_ℝ ∂(μ.prod μ))^2 ∂μ)
      ≤(C'*e^(-(1:ℝ)/2+d)*L*(shellJ B c:ℝ)^2*B^(2*d)*R/(N:ℝ)^2)^2 := by
  obtain ⟨L₀,C,K,C₀,C₂,hL₀,hL₀1,hC,hK,hC₀,hC₂,HM⟩ :=
    cut_mix_common_shift D hm hα2 hd hdhalf hdα hε hδ
  obtain ⟨CF,hCF,HF⟩ := cut_mix_complement_outer_force D hm hd hdhalf hdα
  refine ⟨L₀,C,K,32*C₂*CF,hL₀,hL₀1,hC,hK,by positivity,?_⟩
  filter_upwards [HM,Filter.eventually_ge_atTop (1:ℕ)] with N HN hN₁
  refine ⟨hN₁,?_⟩
  intro s hs L hL hLL c B ν e hc hcB hB4 hν hν1 he he1 hsmall hsmallL hsize sourceJ j A μ F g hgm hgd hDgm hD2gm Q P H R hQ hP hH hR hgb hDgb hD2gb hD2r
  let α := D.α
  let Φ := D.flow.Φ
  have hα := D.hα
  have hN : 0 < N := by omega
  let _ : IsProbabilityMeasure μ := D.prob N hN₁ s (profileTimeInterval_subset hs)
  have hL1 := hLL.trans hL₀1
  have htri := cut_mix_complement_tri_weight hL
  have hmtri : Measurable (fun u : ℝ=>1-u/L) := measurable_const.sub (measurable_id.div_const _)
  obtain ⟨hAm,hAb,hM',hM0,hMrow,Hshift⟩ :=
    HN s hs L hL hLL c B ν hc hcB hB4 hν hν1 hsmall hsmallL hsize
  have hAc (i : Phase) := cut_mix_impulse_center_exact D hN₁ hs hL hL1 hc hcB hν
    (fun u => 1-u/L) hmtri htri i
  let A₀ := C*c^(-1+d)/ν
  have hA₀ : 0 ≤ A₀ := by dsimp [A₀]; positivity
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
        32*(∫⁻ q,H' q ∂(μ.prod μ)) := (Hshift l (Ioc_subset_Icc_self hl)).1 H' hHm
  have hmajor (l : ℝ) (hl : l∈Ioc (0:ℝ) 1) (q : Phase×Phase) :
      ‖A q.1 q.2‖^2≤(M ((q.1.1,q.1.2+(l/(N:ℝ))•A q.1 q.2),(q.2.1,q.2.2+(l/(N:ℝ))•A q.1 q.2)))^2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((Hshift l (Ioc_subset_Icc_self hl)).2 (fun u=>1-u/L) htri q) 2
  have HX := mid_N7_ik_vector (μ:=μ) (N:=N) A M g F hAm hM' hgm hFm hgd hDgm hD2gm
    hA₀ hBM hQ hP hH (by positivity : 0≤2*Real.sqrt (e^(-(2*α)))) (by norm_num : (0:ℝ) ≤ 32) hC₂' hR (by positivity : 0≤CF*e^(-(1:ℝ)/2+d))
    hAb
    hAc
    (fun q=>mid_majorant_uniform hL.le (hc.trans_le hcB) hC₀ q.1 q.2) hMr hgb hDgb hD2gb hD2r
    (fun i m=>mid_outer_force_uniform (by linarith [hα.1]) he _ _)
    (fun i => (HF N hN₁ s hs e he he1).2 (if sourceJ then j else i)) (fun x v w m=>by cases sourceJ <;> rfl) (by simpa using hcost) hmajor
  refine HX.trans_eq ?_
  congr 1
  unfold C₂'
  have hbpow : (B^d)^2=B^(2*d) := by rw [←Real.rpow_natCast,←Real.rpow_mul (hc.trans_le hcB).le]; congr 1; ring
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hC₂,Real.sq_sqrt hL.le,hbpow]
  ring
end RieszChaos.ProofsB
