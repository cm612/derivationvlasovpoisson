module
public import RieszChaos.ProofsB.InfoData.PerturbJetHContDiff
public import RieszChaos.ProofsB.InfoData.PerturbSaturationEmbed
public import RieszChaos.ProofsB.InfoData.PerturbOpenJetCompose
public import RieszChaos.ProofsB.InfoData.PerturbHigherFlowJet

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter CoulombCutoff
open scoped ContDiff Topology

/-- Smooth dependence of the actual characteristic on the parameter
and phase point, jointly in both times. The field may be given only
on an open convex parameter domain. Saturation is local and does not
enter the numerical jet estimates on the original domain. -/
theorem w1_joint_flow_regularity (ell k : ℕ) (hk : 1≤k)
    (s : Set (ParameterSpace ell)) (hs : IsOpen s) (hcv : Convex ℝ s)
    (E : ℝ→ParameterSpace ell×Pos→Pos)
    (φ : ParameterSpace ell→ℝ→ℝ→Phase→Phase)
    (hE : ∀ t,ContDiffOn ℝ k (E t) (s×ˢ univ))
    (hEc : ∀ j≤k,ContinuousOn (fun q : ℝ×(ParameterSpace ell×Pos)=>iteratedFDeriv ℝ j (E q.1) q.2)
      (univ×ˢ (s×ˢ univ)))
    (hEb : ∃ K : ℝ,∀ j≤k,∀ t y,y∈s×ˢ univ→‖iteratedFDeriv ℝ j (E t) y‖≤K)
    (hφ : ∀ p∈s,IsTimeDepFlow (vlasovField (fun t x=>E t (p,x))) (φ p))
    (S : Set (ℝ×ℝ)) (hS : Bornology.IsBounded S) :
    let Ψ := fun (u : S) (q : ParameterSpace ell×Phase)=>(q.1,φ q.1 u.1.1 u.1.2 q.2)
    (∀ u,ContDiffOn ℝ k (Ψ u) (s×ˢ univ)) ∧
    ∀ j≤k,ContinuousOn (fun q : S×(ParameterSpace ell×Phase)=>iteratedFDeriv ℝ j (Ψ q.1) q.2)
      (univ×ˢ (s×ˢ univ)) := by
  dsimp only
  let P := ParameterSpace ell
  let V := P×Phase
  let Ψ := fun (u : S) (q : V)=>(q.1,φ q.1 u.1.1 u.1.2 q.2)
  have H (p : P) (hp : p∈s) :
      ∃ ψ : S→V→V,(∀ u,ContDiff ℝ k (ψ u)) ∧
        (∀ j≤k,Continuous (fun q : S×V=>iteratedFDeriv ℝ j (ψ q.1) q.2)) ∧
        ∃ U : Set P,IsOpen U ∧ p∈U ∧ ∀ q∈U,∀ u z,ψ u (q,z)=Ψ u (q,z) := by
    obtain ⟨σ,hσmap,hσc,hσeq,hσb⟩ := w1_parameter_saturation ell k s hs hcv p hp
    let L := fun q : V=>(σ q.1,position q.2)
    have hL := w1_saturation_embed_jets ell k σ hσc hσb
    have hJ := w1_open_jet_precomp_zero k (s×ˢ (univ : Set Pos)) (hs.prod isOpen_univ)
      E L (fun x=>⟨hσmap _,mem_univ _⟩) hL.1 hL.2 hE hEc hEb
    let A : Pos→L[ℝ] V := (ContinuousLinearMap.inr ℝ P Phase).comp (ContinuousLinearMap.inr ℝ Pos Pos)
    let B : V→L[ℝ] V := ((ContinuousLinearMap.inr ℝ P Phase).comp
      (ContinuousLinearMap.inl ℝ Pos Pos)).comp
      ((ContinuousLinearMap.snd ℝ Pos Pos).comp (ContinuousLinearMap.snd ℝ P Phase))
    have hA := jet_postcomp k A hJ
    have hB := jet_linear (ι:=ℝ) (by norm_num : (0:ℝ)≤0) hk B
    let G : ℝ→V→V := fun t x=>B x+A (E t (L x))
    have hG : JetH unitW 0 k V G := jet_add k hB hA
    let Φ : ℝ→ℝ→V→V := fun t r q=>(q.1,φ (σ q.1) t r q.2)
    have hΦ : IsTimeDepFlow G Φ := by
      constructor
      · intro t q
        simp only [Φ,(hφ _ (hσmap _)).self,Prod.eta]
      · intro r q t
        have hh := (hasDerivAt_const t q.1).prodMk ((hφ (σ q.1) (hσmap q.1)).deriv r q.2 t)
        change HasDerivAt (fun u=>(q.1,φ (σ q.1) u r q.2))
          ((0,(φ (σ q.1) t r q.2).2,0)+(0,0,E t (σ q.1,(φ (σ q.1) t r q.2).1))) t
        simpa [vlasovField] using hh
    have hflow := flow_jet (by norm_num : (0:ℝ)≤0) (by norm_num : (0:ℝ)≤1) hk hG hΦ S hS
    obtain ⟨hc,hjc⟩ := w1_jetH_contDiff k _ hflow
    obtain ⟨U,hU,hUopen,hpU⟩ := mem_nhds_iff.mp hσeq
    refine ⟨fun u=>Φ u.1.1 u.1.2,hc,hjc,U,hUopen,hpU,?_⟩
    intro q hq u z
    have he : σ q=q := hU hq
    simp [Φ,Ψ,he]
  constructor
  · intro u x hx
    obtain ⟨ψ,hψ,_,U,hU,hxU,he⟩ := H x.1 hx.1
    have hnear : U×ˢ (univ : Set Phase)∈𝓝 x := (hU.prod isOpen_univ).mem_nhds ⟨hxU,mem_univ _⟩
    have hEq : Ψ u =ᶠ[𝓝 x] ψ u := by
      filter_upwards [hnear] with y hy
      exact (he y.1 hy.1 u y.2).symm
    exact ((hψ u).contDiffAt.congr_of_eventuallyEq hEq).contDiffWithinAt
  · intro j hj x hx
    obtain ⟨ψ,_,hψ,U,hU,hxU,he⟩ := H x.2.1 hx.2.1
    have hnear : (univ : Set S)×ˢ (U×ˢ (univ : Set Phase))∈𝓝 x :=
      (isOpen_univ.prod (hU.prod isOpen_univ)).mem_nhds ⟨mem_univ _,hxU,mem_univ _⟩
    have hEq : (fun q : S×V=>iteratedFDeriv ℝ j (Ψ q.1) q.2) =ᶠ[𝓝 x]
        (fun q : S×V=>iteratedFDeriv ℝ j (ψ q.1) q.2) := by
      filter_upwards [hnear] with y hy
      have hnear' : U×ˢ (univ : Set Phase)∈𝓝 y.2 :=
        (hU.prod isOpen_univ).mem_nhds hy.2
      have hEq' : Ψ y.1 =ᶠ[𝓝 y.2] ψ y.1 := by
        filter_upwards [hnear'] with z hz
        exact (he z.1 hz.1 y.1 z.2).symm
      exact (hEq'.iteratedFDeriv (𝕜:=ℝ) j).eq_of_nhds
    exact ((hψ j hj).continuousAt.congr hEq.symm).continuousWithinAt

end RieszChaos.ProofsB
