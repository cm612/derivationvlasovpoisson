module
public import RieszChaos.ProofsB.Cut.MixComplementN7ILinearFixed
public import RieszChaos.ProofsB.Cut.MixComplementTransfer
public import RieszChaos.ProofsB.Cut.MixComplementOuterForce
public import RieszChaos.ProofsB.Mid.MidN7ILinearRow
public import RieszChaos.ProofsB.Mid.MidActualTransferRows
public import RieszChaos.ProofsB.Mid.MidImpulseUniform
public import RieszChaos.ProofsB.Mid.MidOuterForceUniform
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 790000 in
theorem cut_mix_complement_N7_i_linear (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (hα2 : D.α ≤ 2) {d : ℝ} (hd : 0 ≤ d) (hdhalf : d < 1/2) (hdα : d ≤ 2-D.α) :
    ∃ H C : ℝ, 0 < H ∧ H ≤ 1 ∧ 0 ≤ C ∧
    ∀ {N : ℕ}, 1 ≤ N → ∀ {s : ℝ}, s ∈ Icc 0 D.T →
    ∀ {K : ℝ}, cut_nine_slice (D.F N) s K →
    ∀ L : ℝ, 0 < L → L ≤ H →
    ∀ c B ν e : ℝ, 0 < c → c ≤ B → B ≤ L → 4*B ≤ 1 → 0 < ν → ν ≤ 1 → 0 < e → e ≤ 1 →
    ∀ sourceJ : Bool, ∀ k : Phase,
    let A := n2A D.α (D.F N) D.χ B c ν L s D.flow.Φ
    let μ := vlasovMeasure (D.F N) s
    let F (i j : Phase) := midOuterForce D.α e μ (if sourceJ then j else i)
    ∀ g : Phase→Phase→Pos,Measurable (Function.uncurry g)→
    (∀ x : Pos,∀ j, Differentiable ℝ (fun v : Pos=>g (x,v) j))→
    Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>g (q.1.1,v) q.2) q.1.2)→
    ∀ Q G : ℝ,0≤Q→0≤G→(∀ i j,‖g i j‖≤Q)→
    (∀ i j : Phase,‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2‖≤Q)→
    (∀ i : Phase,∫ j,‖g i j‖^2 ∂μ≤G^2)→
    (∫ q : Phase×Phase,(∫ i,⟪fderiv ℝ (fun v : Pos=>g (i.1,v) q.1) i.2 (A i k),F i q.1 q.2⟫_ℝ ∂μ)^2 ∂(μ.prod μ))≤
      (C*(K+1)*e^(-(1:ℝ)/2+d)*(shellJ B c+1:ℕ)*L^2*B^d*G)^2 := by
  obtain ⟨H,CR,hH,hH1,hCR,HR⟩ := cut_mix_complement_transfer D hm hα2 hd hdhalf hdα
  obtain ⟨CE,hCE,HE⟩ := cut_mix_complement_outer_force D hm hd hdhalf hdα
  obtain ⟨CS,hCS,HS,hS,hS1,HA⟩ := cut_mix_complement_impulse_rows D hm hα2
  refine ⟨min H HS,CR*CE,lt_min hH hS,(min_le_left _ _).trans hH1,mul_nonneg hCR hCE,?_⟩
  intro N hN s hs K S L hL hLH c B ν e hc hcB hBL hB4 hν hν1 he he1 sourceJ k A μ F g hgm hgd hDgm Q G hQ hG hgb hDgb hgr
  let α := D.α
  have hα := D.hα
  let _ : IsProbabilityMeasure μ := S.prob
  have hL1 := hLH.trans ((min_le_left _ _).trans hH1)
  let w : ℝ → ℝ := fun u => 1-u/L
  have hw : Measurable w := measurable_const.sub (measurable_id.div_const L)
  obtain ⟨hAd,hAm,hADm,MA₀,hMA₀,hAder⟩ := cut_mix_impulse_fixed D hm hN hs hL hL1
    hc hcB hν w hw (cut_mix_complement_tri_weight hL)
  change (∀ x : Pos, ∀ k : Phase, Differentiable ℝ (fun v : Pos => A (x,v) k)) at hAd
  change Measurable (Function.uncurry A) at hAm
  change Measurable (fun q : Phase × Phase => fderiv ℝ (fun v : Pos => A (q.1.1,v) q.2) q.1.2) at hADm
  change (∀ i k : Phase, ‖fderiv ℝ (fun v : Pos => A (i.1,v) k) i.2‖ ≤ MA₀) at hAder
  have hAb₀ : ∀ i k, ‖A i k‖ ≤ 2*L*c^(-α) := (HA N hN s hs L hL (hLH.trans (min_le_right _ _)) c B ν d
    hc hcB hB4 hν hd hdhalf hdα).2.1
  let MA := MA₀+2*L*c^(-α)
  have hMA : 0 ≤ MA := by dsimp [MA]; positivity
  have hAb (i : Phase) : ‖A i k‖ ≤ MA :=
    (hAb₀ i k).trans (le_add_of_nonneg_left hMA₀)
  have hADb (i : Phase) : ‖fderiv ℝ (fun v : Pos=>A (i.1,v) k) i.2‖≤MA :=
    (hAder i k).trans (le_add_of_nonneg_right (by positivity))
  let W (i : Phase) := midVelocityTransfer (D.F N) s (fun z=>A z k) i
  have hWr : (∫ i,|W i| ∂μ) ≤ CR*(K+1)*(shellJ B c+1:ℕ)*L^2*B^d := HR (N := N) hN (s := s) hs (K := K) S L hL (hLH.trans (min_le_left _ _)) c B ν hc hcB hBL hB4 hν hν1 k
  have hFm : Measurable (fun q : Phase×Phase×Phase=>F q.1 q.2.1 q.2.2) := by
    have hm : Measurable (fun q : Phase×Phase×Phase=>(if sourceJ then q.2.1 else q.1,q.2.2)) := by
      cases sourceJ
      · exact measurable_fst.prodMk measurable_snd.snd
      · exact measurable_snd.fst.prodMk measurable_snd.snd
    change Measurable (Function.uncurry (midOuterForce α e μ) ∘ (fun q : Phase×Phase×Phase=>(if sourceJ then q.2.1 else q.1,q.2.2)))
    exact (mid_force_split_measurable α e μ).2.comp hm
  have hFb (i j m : Phase) : ‖F i j m‖≤2*Real.sqrt (e^(-(2*α))) := mid_outer_force_uniform (by linarith [hα.1]) he _ _
  have hFr (i j : Phase) : ∫ m,‖F i j m‖^2 ∂μ≤(CE*e^(-(1:ℝ)/2+d))^2 :=
    (HE N hN s hs e he he1).2 (if sourceJ then j else i)
  have H := cut_mix_complement_N7_i_linear_fixed S A g F hAm hgm hFm hAd hgd hADm hDgm
    (fun j m x v w => by cases sourceJ <;> rfl) k hMA hQ
    (by positivity : 0 ≤ 2*Real.sqrt (e^(-(2*α))))
    hG
    (by positivity [S.nonneg,hc.trans_le hcB] : 0 ≤ CR*(K+1)*(shellJ B c+1:ℕ)*L^2*B^d)
    (by positivity : 0 ≤ CE*e^(-(1:ℝ)/2+d)) hAb hADb hgb hDgb hFb hgr hFr hWr
  refine H.trans_eq ?_
  congr 1
  ring
end RieszChaos.ProofsB
