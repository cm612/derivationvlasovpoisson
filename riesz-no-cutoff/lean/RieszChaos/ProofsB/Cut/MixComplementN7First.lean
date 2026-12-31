module
public import RieszChaos.ProofsB.Mid.MidN7TotalConditionalRates
public import RieszChaos.ProofsB.Mid.MidOuterKernelJoint
public import RieszChaos.ProofsB.Cut.MixShiftMeas
public import RieszChaos.ProofsB.Cut.MixComplementN7Empty
public import RieszChaos.ProofsB.Cut.MixComplementN7I
public import RieszChaos.ProofsB.Cut.MixComplementN7K
public import RieszChaos.ProofsB.Cut.MixComplementN7IK
public import RieszChaos.ProofsB.Mid.MidN7JCentered
public import RieszChaos.ProofsB.Mid.MidJZeroProjections
public import RieszChaos.ProofsB.Mid.MidQuadAssocIntegral
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 RieszChaos.Proofs MeasureTheory Set Finset Filter
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 790000 in
theorem cut_mix_complement_N7_first (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (hα2 : D.α ≤ 2) {d ε δ₀ : ℝ} (hd : 0 ≤ d) (hdhalf : d < 1/2)
    (hdα : d ≤ 2-D.α) (hε : 0 < ε) (hδ : 0 < δ₀) :
    ∃ L₀ C K C₀ C₁ C₂ C₃ C₄ : ℝ, 0<L₀ ∧ L₀≤1 ∧ 0≤C ∧ 0≤K ∧ 0≤C₀ ∧ 0≤C₁ ∧ 0≤C₂ ∧ 0≤C₃ ∧ 0≤C₄ ∧
    ∀ᶠ N : ℕ in Filter.atTop,
    ∀ s∈Icc 0 D.T, ∀ {K₀ : ℝ}, cut_nine_slice (D.F N) s K₀ →
      ∀ L : ℝ, 0<L → L≤L₀ →
      ∀ c B ν e : ℝ, 0<c → c≤B → B≤L → 4*B≤1 → 0<ν → ν≤1 → 0<e → e≤1 →
      (1+C*(N:ℝ)^ε+K*(C*(N:ℝ)^ε))*((c^(-1+d)+L^3*c^(-2+d))/((N:ℝ)*ν))≤1/4 →
      C*(N:ℝ)^ε*L/(N:ℝ)≤1/4 →
      C*c^(-1+d)/((N:ℝ)*ν)≤(N:ℝ)^(-δ₀) →
    let A := n2A D.α (D.F N) D.χ B c ν L s D.flow.Φ
    let μ := vlasovMeasure (D.F N) s
    let F := midOuterForce D.α e μ
    ∀ g : Phase→Phase→Pos,Measurable (Function.uncurry g)→
    (∀ x : Pos,∀ j,ContDiff ℝ 2 (fun v : Pos=>g (x,v) j))→
    Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>g (q.1.1,v) q.2) q.1.2)→
    Measurable (fun q : Phase×Phase=>fderiv ℝ (fderiv ℝ (fun v : Pos=>g (q.1.1,v) q.2)) q.1.2)→
    ∀ Q P G H M R : ℝ,0≤Q→0≤P→0≤G→0≤H→0≤M→0≤R→
    (∀ i j,‖g i j‖≤Q)→(∀ i,∫ j,g i j ∂μ=0)→
    (∀ i j : Phase,‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2‖≤Q)→
    (∀ i,∫ j,‖g i j‖^2 ∂μ≤G^2)→
    (∀ i : Phase,∫ j,‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2‖^2 ∂μ≤P^2)→
    (∀ i j : Phase,‖fderiv ℝ (fderiv ℝ (fun v : Pos=>g (i.1,v) j)) i.2‖≤H)→
    (∀ i : Phase,∫ j,‖fderiv ℝ (fderiv ℝ (fun v : Pos=>g (i.1,v) j)) i.2‖^2 ∂μ≤M^2)→
    (∀ j : Phase,∫ i,‖fderiv ℝ (fderiv ℝ (fun v : Pos=>g (i.1,v) j)) i.2‖ ∂μ≤R)→
    let V := midOuterKernel N A g F false
    let b₀ := C₀*e^(-(1:ℝ)/2+d)*Real.sqrt L*(shellJ B c:ℝ)*B^d*P/(N:ℝ)
    let bi := Real.sqrt 2*(C₁*(K₀+1)*e^(-(1:ℝ)/2+d)*(shellJ B c+1:ℕ)*L^2*B^d*G/(N:ℝ)+C₂*e^(-(1:ℝ)/2+d)*L*(shellJ B c:ℝ)^2*B^(2*d)*M/(N:ℝ)^2)
    let bk := C₃*e^(-(1:ℝ)/2+d)*L*(shellJ B c:ℝ)^2*B^(2*d)*M/(N:ℝ)^2
    let bik := C₄*e^(-(1:ℝ)/2+d)*L*(shellJ B c:ℝ)^2*B^(2*d)*R/(N:ℝ)^2
    (∫ Z : Config N,((((N:ℝ)^2)⁻¹)*(∑ p : Fin 4→Fin N,beTuple (fun z=>V (z 0) (z 1) (z 2) (z 3)) p Z))^2
      ∂(Measure.pi fun _ : Fin N=>μ))≤192*(b₀^2+(N:ℝ)*(bi^2+bk^2)+(N:ℝ)^2*bik^2) := by
  obtain ⟨L₁,C₀,hL₁,hL₁1,hC₀,H0⟩ := cut_mix_complement_N7_empty D hm hα2 hd hdhalf hdα
  obtain ⟨L₂,C₁,C₂,hL₂,hL₂1,hC₁,hC₂,HI⟩ := cut_mix_complement_N7_i D hm hα2 hd hdhalf hdα
  obtain ⟨L₃,C₃,hL₃,hL₃1,hC₃,HK⟩ := cut_mix_complement_N7_k D hm hα2 hd hdhalf hdα
  obtain ⟨L₄,C,K,C₄,hL₄,hL₄1,hC,hK,hC₄,HIK⟩ := cut_mix_complement_N7_ik D hm hα2 hd hdhalf hdα hε hδ
  obtain ⟨CF,hCF,HF⟩ := cut_mix_complement_outer_force D hm hd hdhalf hdα
  let Lold := min L₁ (min L₂ (min L₃ L₄))
  refine ⟨Lold,C,K,C₀,C₁,C₂,C₃,C₄,by dsimp [Lold]; positivity,
    (min_le_left _ _).trans hL₁1,hC,hK,hC₀,hC₁,hC₂,hC₃,hC₄,?_⟩
  filter_upwards [HIK] with N hIK
  intro s hs K₀ S L hL hLL c B ν e hc hcB hBL hB4 hν hν1 he he1 hsmall hsmallL hsize A μ F g hgm hgd hDgm hD2gm Q P G H M R hQ hP hG hH hM hR hgb hgc hDgb hgr hDr hD2gb hD2r hD2c V b₀ bi bk bik
  have hL₁' : L≤L₁ := hLL.trans (min_le_left _ _)
  have hL₂' : L≤L₂ := hLL.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hL₃' : L≤L₃ := hLL.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hL₄' : L≤L₄ := hLL.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let α := D.α
  have hα := D.hα
  have hN₁ := hIK.1
  have hN : 0 < N := by omega
  have hK₀ := S.nonneg
  let _ : IsProbabilityMeasure μ := S.prob
  have hAm := cut_mix_shift_A_meas D hm hN₁ hc hcB hν hL.le (hL₁'.trans hL₁1) hs
  have hFm := (mid_force_split_measurable α e μ).2
  have hF (i m : Phase) : ‖F i m‖≤2*Real.sqrt (e^(-(2*α))) := mid_outer_force_uniform (by linarith [hα.1]) he _ _
  have hFc (i : Phase) : ∫ m,F i m ∂μ=0 := (HF N hN₁ s hs e he he1).1 i
  obtain ⟨hV,hVc⟩ := mid_outer_kernel_regular N A g F false hAm hgm hFm hQ (by positivity) hgb hF hFc
  have hVm : Measurable (fun q : Phase×Phase×Phase×Phase=>V q.1 q.2.1 q.2.2.1 q.2.2.2) :=
    mid_outer_kernel_joint N A g F false hAm hgm hFm
  have hVb (i j k m : Phase) : |V i j k m|≤2*Q*(2*Real.sqrt (e^(-(2*α)))) :=
    mid_outer_kernel_bound N A g F false hQ (by positivity) hgb hF i j k m
  have hJ (i k m : Phase) : ∫ j,V i j k m ∂μ=0 := mid_N7_j_centered g hgm hQ hgb hgc i ((N:ℝ)⁻¹•A i k) (F i m)
  obtain ⟨hIJ,hJK,hIJK⟩ := mid_j_zero_projections V hVm (by positivity) hVb hJ
  have h0 : (∫ q : Phase×Phase×Phase×Phase,V q.1 q.2.2.1 q.2.1 q.2.2.2^2 ∂(μ.prod (μ.prod (μ.prod μ))))≤b₀^2 := by
    rw [←mid_quad_assoc_integral (μ:=μ) (fun q : Phase×Phase×Phase×Phase=>V q.1 q.2.2.1 q.2.1 q.2.2.2^2)]
    exact H0 N hN₁ s hs L hL hL₁' c B ν e hc hcB hB4 hν he he1 false g hgm (fun x j=>(hgd x j).of_le (by norm_num)) hDgm Q Q P hQ hQ hP hgb hDgb hDr
  have hi (k : Phase) : ∫ q : Phase×Phase,(∫ i,V i q.1 k q.2 ∂μ)^2 ∂(μ.prod μ)≤bi^2 := by
    have H := HI hN₁ hs S L hL hL₂' c B ν e hc hcB hBL hB4 hν hν1 he he1 false k g hgm hgd hDgm hD2gm H Q G M hH hQ hG hM hgb hDgb hgr hD2gb hD2r
    refine H.trans_eq ?_
    unfold bi
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  have hk (i : Phase) : ∫ q : Phase×Phase,(∫ k,V i q.1 k q.2 ∂μ)^2 ∂(μ.prod μ)≤bk^2 :=
    HK N hN₁ s hs L hL hL₃' c B ν e hc hcB hB4 hν he he1 false i g hgm hgd hDgm hD2gm H M hH hM hD2gb hD2r
  have hik (j : Phase) : ∫ m,(∫ i,∫ k,V i j k m ∂μ ∂μ)^2 ∂μ≤bik^2 := by
    have hg' : Measurable (fun i=>g i j) := hgm.comp (measurable_id.prodMk measurable_const)
    have hDg' : Measurable (fun i : Phase=>fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2) := hDgm.comp (measurable_id.prodMk measurable_const)
    have hD2g' : Measurable (fun i : Phase=>fderiv ℝ (fderiv ℝ (fun v : Pos=>g (i.1,v) j)) i.2) := hD2gm.comp (measurable_id.prodMk measurable_const)
    have HH := hIK.2 s hs L hL hL₄' c B ν e hc hcB hB4 hν hν1 he he1 hsmall hsmallL hsize false j
      (fun i=>g i j) hg' (fun x=>hgd x j) hDg' hD2g' Q Q H R hQ hQ hH hR (fun i=>hgb i j) (fun i=>hDgb i j) (fun i=>hD2gb i j) (hD2c j)
    let K (q : Phase×Phase) (m : Phase) := V q.1 j q.2 m
    have hKi (m : Phase) : Integrable (fun q=>K q m) (μ.prod μ) := by
      have hm : Measurable (fun q : Phase×Phase=>(q.1,j,q.2,m)) := measurable_fst.prodMk (measurable_const.prodMk (measurable_snd.prodMk measurable_const))
      have hK : Measurable (fun q=>K q m) := by
        change Measurable ((fun q : Phase×Phase×Phase×Phase=>V q.1 q.2.1 q.2.2.1 q.2.2.2) ∘ (fun q : Phase×Phase=>(q.1,j,q.2,m)))
        exact hVm.comp hm
      exact (integrable_const _).mono' hK.aestronglyMeasurable (ae_of_all _ fun q=>by rw [Real.norm_eq_abs]; exact hVb q.1 j q.2 m)
    have heq (m : Phase) : (∫ i,∫ k,V i j k m ∂μ ∂μ)=∫ q,K q m ∂(μ.prod μ) := (integral_prod _ (hKi m)).symm
    simp_rw [heq]
    exact HH
  have Hfinal := mid_N7_total_conditional_rates (μ:=μ) hN V hV hVc b₀ bi 0 bk 0 bik 0 0 le_rfl
    h0 hi (fun i k=>by simp_rw [hJ,zero_pow (by norm_num : (2:ℕ)≠0),integral_zero]; exact le_rfl) hk
    (fun k=>by simp_rw [hIJ,zero_pow (by norm_num : (2:ℕ)≠0),integral_zero]; exact le_rfl) hik
    (fun i=>by simp_rw [hJK,zero_pow (by norm_num : (2:ℕ)≠0),integral_zero]; exact le_rfl)
    (fun i=>by simp_rw [hJK,zero_pow (by norm_num : (2:ℕ)≠0),integral_zero]; exact le_rfl)
  exact Hfinal.trans_eq (by ring)
end RieszChaos.ProofsB
