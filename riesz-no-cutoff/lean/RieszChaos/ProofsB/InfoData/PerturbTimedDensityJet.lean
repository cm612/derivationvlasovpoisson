module
public import RieszChaos.ProofsB.InfoData.PerturbJointDensity
public import RieszChaos.ProofsB.InfoData.PerturbTimedIntegralJet

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter Metric
open scoped ContDiff Topology

/-- The joint parameter-position marginal jets are also continuous in
time. Their global uniform weighted bound is precisely the one already
proved for each time slice. -/
theorem w1_timed_density_jet {I P : Type} [TopologicalSpace I] [FirstCountableTopology I]
    [NormedAddCommGroup P] [NormedSpace ℝ P] (r : ℕ) (s : Set P) (hs : IsOpen s)
    (f : I→P×Phase→ℝ) (A : ℕ→ℝ)
    (hf : ∀ t,ContDiffOn ℝ r (f t) (s×ˢ univ))
    (hfc : ∀ j≤r,ContinuousOn (fun q : I×(P×Phase)=>iteratedFDeriv ℝ j (f q.1) q.2) (univ×ˢ (s×ˢ univ)))
    (hA : ∀ j≤r,0≤A j)
    (hb : ∀ j≤r,∀ t (p : P×Phase),p.1∈s→japaneseBracket p.2^10*‖iteratedFDeriv ℝ j (f t) p‖≤A j) :
    ∀ j≤r,ContinuousOn (fun q : I×(P×Pos)=>iteratedFDeriv ℝ j
      (fun p : P×Pos=>∫ v : Pos,f q.1 (p.1,p.2,v)) q.2) (univ×ˢ (s×ˢ univ)) := by
  let U := s×ˢ (univ : Set Pos)
  let S := s×ˢ (univ : Set Phase)
  let F := fun (t : I) (q : P×Pos) (v : Pos)=>f t (q.1,q.2,v)
  have hU : IsOpen U := hs.prod isOpen_univ
  have hS : IsOpen S := hs.prod isOpen_univ
  have hslice (t : I) (v : Pos) : ContDiffOn ℝ r (fun q=>F t q v) U :=
    (hf t).comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
      (fun q hq=>⟨hq.1,mem_univ _⟩)
  have hmeas (j : ℕ) (hj : j≤r) (t : I) (q : P×Pos) (hq : q∈U) :
      AEStronglyMeasurable (fun v : Pos=>iteratedFDeriv ℝ j (fun p=>F t p v) q) volume := by
    have hc' : ContinuousOn (iteratedFDeriv ℝ j (f t)) S :=
      ((hf t).continuousOn_iteratedFDerivWithin (by exact_mod_cast hj) hS.uniqueDiffOn).congr
        (iteratedFDerivWithin_of_isOpen j hS).symm
    have hcont : Continuous (fun v : Pos=>iteratedFDeriv ℝ j (f t) (q.1,q.2,v)) :=
      continuousOn_univ.mp (hc'.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
        (fun _ _=>⟨hq.1,mem_univ _⟩))
    have hcl := (ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin j=>(w1_jointInsert : (P×Pos)→L[ℝ] (P×Phase)))).continuous.comp hcont
    exact (hcl.congr fun v=>(w1_joint_partial_eq hs (hf t) hj v q hq.1).symm).aestronglyMeasurable
  have hcont (j : ℕ) (hj : j≤r) (v : Pos) :
      ContinuousOn (fun q : I×(P×Pos)=>iteratedFDeriv ℝ j (fun p=>F q.1 p v) q.2) (univ×ˢ U) := by
    have hcomp : ContinuousOn (fun q : I×(P×Pos)=>iteratedFDeriv ℝ j (f q.1) (q.2.1,q.2.2,v)) (univ×ˢ U) := (hfc j hj).comp
      (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_snd.comp continuous_snd).prodMk continuous_const))).continuousOn
      (fun q hq=>show (q.1,q.2.1,q.2.2,v)∈(univ : Set I)×ˢ S from ⟨hq.1,hq.2.1,mem_univ _⟩)
    have hcl := (ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin j=>(w1_jointInsert : (P×Pos)→L[ℝ] (P×Phase)))).continuous.comp_continuousOn hcomp
    exact hcl.congr fun q hq=>(w1_joint_partial_eq hs (hf q.1) hj v q.2 hq.2.1)
  have hbound (j : ℕ) (hj : j≤r) (t : I) (q : P×Pos) (hq : q∈U) (v : Pos) :
      ‖iteratedFDeriv ℝ j (fun p=>F t p v) q‖≤256*A j*w1PosWeight v := by
    refine (w1_joint_partial_norm_le hs (hf t) hj v q hq.1).trans ?_
    have hh : ‖iteratedFDeriv ℝ j (f t) (q.1,q.2,v)‖≤A j*(japaneseBracket (q.2,v)^10)⁻¹ := by
      rw [←div_eq_mul_inv,le_div_iff₀ (pow_pos (japaneseBracket_pos _) _),mul_comm]
      exact hb j hj t (q.1,q.2,v) hq.1
    refine hh.trans ((mul_le_mul_of_nonneg_left (w1_phase_weight_product q.2 v) (hA j hj)).trans ?_)
    calc
      _ = 256*A j*w1PosWeight q.2*w1PosWeight v := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (mul_nonneg (by norm_num) (hA j hj)) (w1_pos_weight_le_one q.2))
        (w1_pos_weight_nonneg v)
  exact (w1_timed_integral_jet r U hU F (fun t=>ae_of_all _ (hslice t)) hmeas
    (fun j hj=>ae_of_all _ (hcont j hj))
    (fun p hp j hj=>⟨fun v=>256*A j*w1PosWeight v,w1_pos_weight_integrable.const_mul _,
      ae_of_all _ fun v t q hq=>hbound j hj t q hq.1 v⟩)).2.2

end RieszChaos.ProofsB
