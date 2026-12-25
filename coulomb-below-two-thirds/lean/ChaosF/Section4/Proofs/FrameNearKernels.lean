module
public import ChaosF.Section4.Proofs.FrameStopKernels
public import ChaosF.Section4.Proofs.FrameSmoothScale

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical
open scoped RealInnerProductSpace Interval

theorem frame_near_centred_sub {T pad Cf cf : ℝ} {f : ℝ→Phase→ℝ} (hf : ChaosData T pad Cf cf f)
    {K L : Pos→Pos} (hK : Continuous K) (hL : Continuous L)
    (hKo : ∀ x,K (-x)= -K x) (hLo : ∀ x,L (-x)= -L x)
    {M : ℝ} (hM : 0≤M) (hKb : ∀ x,‖K x‖≤M) (hLb : ∀ x,‖L x‖≤M)
    {t : ℝ} (ht : t∈Icc 0 T) (z z' : Phase) :
    centredScore f (fun x=>K x-L x) t z z'=centredScore f K t z z'-centredScore f L t z z' := by
  let R := fun x=>K x-L x
  have hR : Continuous R := hK.sub hL
  have hRo (x : Pos) : R (-x)= -R x := by dsimp [R]; rw [hKo,hLo]; abel
  have hRb (x : Pos) : ‖R x‖≤2*M := (norm_sub_le _ _).trans (by linarith [hKb x,hLb x])
  have ht' := RepulsiveChaos.stop_padded hf.toRepulsive ht
  have h1 := RepulsiveChaos.centredScore_facts_proof hf.toRepulsive K hK.measurable hKo ⟨M,hM,hKb⟩ t ht'
  have h2 := RepulsiveChaos.centredScore_facts_proof hf.toRepulsive L hL.measurable hLo ⟨M,hM,hLb⟩ t ht'
  have h3 := RepulsiveChaos.centredScore_facts_proof hf.toRepulsive R hR.measurable hRo ⟨2*M,by positivity,hRb⟩ t ht'
  have he (z z' : Phase) : pairScore f R t z z'=pairScore f K t z z'-pairScore f L t z z' := by
    unfold pairScore R
    rw [inner_sub_right]
  have hcol (S : Pos→Pos) (hSo : ∀ x,S (-x)= -S x) (z z' : Phase) :
      pairScore f S t z z'=pairScore f S t z' z := by
    unfold pairScore
    rw [show score f t z'-score f t z=-(score f t z-score f t z') by abel,
      show z'.1-z.1=-(z.1-z'.1) by abel,hSo,inner_neg_neg]
  have hc (z z' : Phase) : centredScore f R t z z'=centredScore f K t z z'-centredScore f L t z z' := by
    unfold centredScore RepulsiveChaos.centreKernel
    rw [h1.2.2.1,h2.2.2.1,h3.2.2.1,he]
    have hrow : (∫ a, pairScore f R t z a ∂RepulsiveChaos.markLaw f t)=
        (∫ a,pairScore f K t z a ∂RepulsiveChaos.markLaw f t)-
          (∫ a,pairScore f L t z a ∂RepulsiveChaos.markLaw f t) := by
      simp_rw [he]
      exact integral_sub (h1.2.1 z).1 (h2.2.1 z).1
    have hcolumn : (∫ a,pairScore f R t a z' ∂RepulsiveChaos.markLaw f t)=
        (∫ a,pairScore f K t a z' ∂RepulsiveChaos.markLaw f t)-
          (∫ a,pairScore f L t a z' ∂RepulsiveChaos.markLaw f t) := by
      simp_rw [he]
      have hI1 : Integrable (fun a=>pairScore f K t a z') (RepulsiveChaos.markLaw f t) :=
        (h1.2.1 z').1.congr (ae_of_all _ fun a=>(hcol K hKo a z').symm)
      have hI2 : Integrable (fun a=>pairScore f L t a z') (RepulsiveChaos.markLaw f t) :=
        (h2.2.1 z').1.congr (ae_of_all _ fun a=>(hcol L hLo a z').symm)
      exact integral_sub hI1 hI2
    rw [hrow,hcolumn]
    ring
  exact hc z z'

/-- Exact physical splitting, because the fine difference is supported
inside ρ, which is inside the region where the near radial factor is one. -/
theorem frame_near_kernel_identity {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    {χ : ℝ→ℝ} (hχ : RadialCutoff χ) {N : ℕ} {Bs : ℕ→ℝ}
    {Kt : Pos→Pos} (hsm : IsSmoothed Bs (E.K N) (scRho N) Kt)
    (hε : 0<E.ε N) (hερ : E.ε N≤scRho N) (hρτ : scRho N≤scTau N) (hτ : 0<scTau N) :
    (fun x=>nearK E χ N x-midK χ Kt N x)=fineK E Kt N := by
  funext x
  by_cases hx : ‖x‖≤scRho N
  · have hχ1 := hχ.inner _ ((div_le_one hτ).mpr (hx.trans hρτ))
    simp [nearK,midK,fineK,radialForce,hχ1]
  · have hx' : scRho N≤‖x‖ := le_of_lt (lt_of_not_ge hx)
    have hK : E.K N x=Kt x := by
      rw [hsm.outside _ hx']
      simpa [Env.K,CoulombCutoff.coulombKernel] using xt_coreForce_far hE.cut hε (hερ.trans hx')
    simp [nearK,midK,fineK,radialForce,hK]

/-- The smoothed near kernel is continuous, odd and bounded. Its bound
need not be uniform for this exact integration identity. -/
theorem frame_near_mid_bounds {χ : ℝ→ℝ} (hχ : RadialCutoff χ) {N : ℕ} {Bs : ℕ→ℝ}
    {K Kt : Pos→Pos} (hsm : IsSmoothed Bs K (scRho N) Kt) (hρ : 0<scRho N) :
    Continuous (midK χ Kt N) ∧ (∀ x,midK χ Kt N (-x)= -midK χ Kt N x) ∧
      ∃ M : ℝ,0≤M ∧ ∀ x,‖midK χ Kt N x‖≤M := by
  obtain ⟨g,hg⟩ := hsm.radial
  refine ⟨(hχ.smooth.continuous.comp (continuous_norm.div_const _)).smul hsm.smooth.continuous,?_,
    ⟨max (Bs 0) 0 * (scRho N)^(-2:ℝ),by positivity,?_⟩⟩
  · intro x
    simp [midK,radialForce,hg,norm_neg,smul_neg]
  · intro x
    have hb := hsm.bounds 0 x
    rw [norm_iteratedFDeriv_zero] at hb
    norm_num at hb
    have hB : ‖Kt x‖≤max (Bs 0) 0 * (scRho N)^(-2:ℝ) := by
      calc _ ≤ Bs 0*(scRho N+‖x‖)^(-2:ℝ) := by rw [xt_rpow_neg_two (by positivity)]; exact hb
        _ ≤ max (Bs 0) 0*(scRho N+‖x‖)^(-2:ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hρ (le_add_of_nonneg_right (norm_nonneg _)) (by norm_num))
          (le_max_right _ _)
    rw [midK,radialForce,norm_smul,Real.norm_of_nonneg (hχ.range _).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχ.range _).2).trans hB

set_option maxHeartbeats 650000 in
/-- Joint score continuity restricted to any list and continuous
reference array on a subinterval of the physical time domain. -/
theorem frame_near_list_score_cont {T pad C c : ℝ} {f : ℝ→Phase→ℝ} (hf : ChaosData T pad C c f)
    {K : Pos→Pos} (hK : Continuous K) (hKo : ∀ x,K (-x)= -K x) {M : ℝ} (hM : 0≤M)
    (hKb : ∀ x,‖K x‖≤M) {a b : ℝ} (hsub : Icc a b⊆Icc 0 T)
    {N : ℕ} (S : Finset (Fin N)) (z : ℝ→Config N) (hz : ContinuousOn z (Icc a b)) :
    ContinuousOn (fun u=>charge N*pairSum S (centredScore f K u) (z u)) (Icc a b) := by
  have hc := RepulsiveChaos.tp_centredScore_jointCont hf.toRepulsive hK hKo hKb hM
  have h (i j : Fin N) : ContinuousOn (fun u=>centredScore f K u (z u i) (z u j)) (Icc a b) := by
    let g : ℝ→ℝ×Phase×Phase := fun u=>(u,z u i,z u j)
    have hi : ContinuousOn (fun u=>z u i) (Icc a b) := (continuous_apply i).comp_continuousOn hz
    have hj : ContinuousOn (fun u=>z u j) (Icc a b) := (continuous_apply j).comp_continuousOn hz
    have hg : ContinuousOn g (Icc a b) := continuousOn_id.prodMk (hi.prodMk hj)
    have hmaps : MapsTo g (Icc a b) (paddedWindow T pad ×ˢ (univ ×ˢ univ : Set (Phase×Phase))) :=
      fun u hu=>⟨RepulsiveChaos.stop_padded hf.toRepulsive (hsub hu),mem_univ _,mem_univ _⟩
    change ContinuousOn ((fun q : ℝ×Phase×Phase=>centredScore f K q.1 q.2.1 q.2.2) ∘ g) (Icc a b)
    exact ContinuousOn.comp (g:=fun q : ℝ×Phase×Phase=>centredScore f K q.1 q.2.1 q.2.2) (f:=g) hc hg hmaps
  unfold pairSum
  exact continuousOn_const.mul (continuousOn_finsetSum _ fun i _=>continuousOn_finsetSum _ fun j _=>h i j)

end ChaosF.Proofs
