module
public import RieszChaos.ProofsB.InfoData.PerturbJointFlowRegularity
public import CoulombCutoff.Infra.VP.LocalClass

@[expose] public section
namespace RieszChaos.ProofsB
open Set CoulombCutoff
open scoped ContDiff

/-- Reindex the actual two-time joint characteristic on the symmetric
time window. This supplies both fixed-terminal variational paths and
the clamped inverse used in the Picard density update. -/
theorem w1_joint_flow_window (ell k : ℕ) (hk : 1≤k) {T : ℝ} (hT : 0≤T)
    (s : Set (ParameterSpace ell)) (hs : IsOpen s) (hcv : Convex ℝ s)
    (E : ℝ→ParameterSpace ell×Pos→Pos)
    (φ : ParameterSpace ell→ℝ→ℝ→Phase→Phase)
    (hE : ∀ t,ContDiffOn ℝ k (E t) (s×ˢ univ))
    (hEc : ∀ j≤k,ContinuousOn (fun q : ℝ×(ParameterSpace ell×Pos)=>iteratedFDeriv ℝ j (E q.1) q.2)
      (univ×ˢ (s×ˢ univ)))
    (hEb : ∃ K : ℝ,∀ j≤k,∀ t y,y∈s×ˢ univ→‖iteratedFDeriv ℝ j (E t) y‖≤K)
    (hφ : ∀ p∈s,IsTimeDepFlow (vlasovField (fun t x=>E t (p,x))) (φ p)) :
    let Ψ := fun t r (q : ParameterSpace ell×Phase)=>(q.1,φ q.1 t r q.2)
    (∀ t∈Icc (-T) T,∀ r∈Icc (-T) T,ContDiffOn ℝ k (Ψ t r) (s×ˢ univ)) ∧
    (∀ r∈Icc (-T) T,∀ j≤k,ContinuousOn (fun q : ℝ×(ParameterSpace ell×Phase)=>iteratedFDeriv ℝ j (Ψ q.1 r) q.2)
      (Icc (-T) T×ˢ (s×ˢ univ))) ∧
    (∀ t,ContDiffOn ℝ k (Ψ 0 (clampLE T t)) (s×ˢ univ)) ∧
    ∀ j≤k,ContinuousOn (fun q : ℝ×(ParameterSpace ell×Phase)=>iteratedFDeriv ℝ j (Ψ 0 (clampLE T q.1)) q.2)
      (univ×ˢ (s×ˢ univ)) := by
  dsimp only
  let J := Icc (-T) T
  let U := s×ˢ (univ : Set Phase)
  let S := J×ˢ J
  let Ψ := fun t r (q : ParameterSpace ell×Phase)=>(q.1,φ q.1 t r q.2)
  have hS : Bornology.IsBounded S := (isCompact_Icc.prod isCompact_Icc).isBounded
  obtain ⟨hreg,hcont⟩ := w1_joint_flow_regularity ell k hk s hs hcv E φ hE hEc hEb hφ S hS
  have hclamp (t : ℝ) : clampLE T t∈J := ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  have hce : Continuous (clampLE T) := continuous_const.max (continuous_const.min continuous_id)
  have h0 : (0:ℝ)∈J := ⟨by linarith,hT⟩
  refine ⟨fun t ht r hr=>hreg ⟨(t,r),ht,hr⟩,?_,fun t=>hreg ⟨(0,clampLE T t),h0,hclamp t⟩,?_⟩
  · intro r hr j hj
    let L : ℝ→S := fun t=>⟨(clampLE T t,r),hclamp t,hr⟩
    have hL : Continuous L := (hce.prodMk continuous_const).subtype_mk _
    have H : ContinuousOn (fun q : ℝ×(ParameterSpace ell×Phase)=>iteratedFDeriv ℝ j (Ψ (clampLE T q.1) r) q.2)
        (univ×ˢ U) :=
      (hcont j hj).comp (hL.prodMap continuous_id).continuousOn (fun q hq=>⟨mem_univ _,hq.2⟩)
    have H' : ContinuousOn (fun q : ℝ×(ParameterSpace ell×Phase)=>iteratedFDeriv ℝ j (Ψ (clampLE T q.1) r) q.2) (J×ˢ U) := H.mono (fun q hq=>⟨mem_univ _,hq.2⟩)
    refine H'.congr ?_
    intro q hq
    have he : clampLE T q.1=q.1 := by
      unfold clampLE
      rw [min_eq_right hq.1.2,max_eq_right hq.1.1]
    simp only [Ψ,he]
  · intro j hj
    let L : ℝ→S := fun t=>⟨(0,clampLE T t),h0,hclamp t⟩
    have hL : Continuous L := (continuous_const.prodMk hce).subtype_mk _
    exact (hcont j hj).comp (hL.prodMap continuous_id).continuousOn (fun q hq=>⟨mem_univ _,hq.2⟩)

end RieszChaos.ProofsB
