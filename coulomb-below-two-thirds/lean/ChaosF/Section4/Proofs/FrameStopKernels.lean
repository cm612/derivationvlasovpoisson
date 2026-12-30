module
public import ChaosF.Section4.Proofs.FrameOuterPaths
public import ChaosF.Section4.Proofs.PointwiseContinuity
public import ChaosF.Section2.Proofs.LikSpeedCap

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical
open scoped RealInnerProductSpace

/-- The full and near kernels are continuous, odd and have the same
polynomial cap, including in the transition region and at zero. -/
theorem frame_stop_kernel_bounds (E : Env) {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    {χ : ℝ→ℝ} (hχ : RadialCutoff χ) (N : ℕ) (hN : 2≤N) :
    ∀ K∈({E.K N,nearK E χ N}:Set (Pos→Pos)),
      Continuous K ∧ (∀ x,K (-x)= -K x) ∧ (∀ x,‖K x‖≤8*(N:ℝ)^2) := by
  have hn : 1≤N := by omega
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hε : 0<E.ε N := Real.rpow_pos_of_pos hn0 _
  have hc := pointwise_core_cont hE.cut hε
  have hβ : E.β≤1 := by linarith [hE.beta.2]
  have hb : ∀ x,‖E.K N x‖≤8*(N:ℝ)^2 := sc_core_bound E.ζ hE.cut hβ hn
  intro K hK
  rcases hK with he|he
  · subst K
    exact ⟨hc,coreForce_neg _ _,hb⟩
  · have he' : K=nearK E χ N := by simpa using he
    subst K
    refine ⟨?_,?_,?_⟩
    · unfold nearK radialForce
      exact (hχ.smooth.continuous.comp (continuous_norm.div_const _)).smul hc
    · intro x
      simp [nearK,radialForce,coreForce_neg,norm_neg,smul_neg,Env.K]
    · intro x
      rw [nearK,radialForce,norm_smul,Real.norm_of_nonneg (hχ.range _).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχ.range _).2).trans (hb x)

/-- Continuity and uniform cap for the actual near score, on the whole
physical interval; no good initial configuration is required. The cap uses the bound of the true
score, hence `ChaosData`. -/
theorem frame_stop_near_path {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (hcd : ChaosData E.T pad Cf cf E.f)
    {χ : ℝ→ℝ} (hχ : RadialCutoff χ) (N : ℕ) (hN : 2≤N) (Z : Config N) :
    let Q := fun t=>scoreSum E.f (nearK E χ N) t (General.flow (E.K N) t Z)
    ContinuousOn Q (Icc 0 E.T) ∧ ∀ t∈Icc 0 E.T, |Q t|≤64*Cf*(N:ℝ)^4 := by
  intro Q
  have hn : 1≤N := by omega
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hε : 0<E.ε N := Real.rpow_pos_of_pos hn0 _
  have hK := tested_core_flowKernel E.ζ hE.cut hε
  obtain ⟨hc,ho,hb⟩ := frame_stop_kernel_bounds E hE hχ N hN (nearK E χ N) (by simp)
  obtain ⟨_,hcon,hcap⟩ := frame_score_paths hE.data (VelData.of_chaos hcd) N hn (E.K N) (nearK E χ N) hK hc ho
    (8*(N:ℝ)^2) (by positivity) hb
  exact ⟨hcon Z,fun t ht=>(hcap Z t ht).trans_eq (by ring)⟩

/-- Exact kernel splitting in the symmetrically centred score. -/
theorem frame_score_sub {T pad Cf cf : ℝ} {f : ℝ→Phase→ℝ} (hf : ChaosData T pad Cf cf f)
    {K L : Pos→Pos} (hK : Continuous K) (hL : Continuous L)
    (hKo : ∀ x,K (-x)= -K x) (hLo : ∀ x,L (-x)= -L x)
    {M : ℝ} (hM : 0≤M) (hKb : ∀ x,‖K x‖≤M) (hLb : ∀ x,‖L x‖≤M)
    {t : ℝ} (ht : t∈Icc 0 T) {N : ℕ} (Z : Config N) :
    scoreSum f (fun x=>K x-L x) t Z=scoreSum f K t Z-scoreSum f L t Z := by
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
  change scoreSum f R t Z=_
  unfold scoreSum pairSum
  simp_rw [hc,Finset.sum_sub_distrib]
  ring

end ChaosF.Proofs
