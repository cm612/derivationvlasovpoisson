module
public import RieszChaos.ProofsB.InfoData.PerturbJointDensity

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Finset
open scoped ContDiff

set_option maxHeartbeats 2000000 in
/-- Joint marginal jets inherit a weighted bound at the exact same
order, with a constant independent of the parameter dimension and
of all other jet orders. -/
theorem w1_joint_density_jets_uniform (r : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (s : Set P),IsOpen s→∀ (f : P×Phase→ℝ) (A : ℕ→ℝ),
      ContDiffOn ℝ r f (s×ˢ univ) →
      (∀ j≤r,0≤A j) →
      (∀ j≤r,∀ p : P×Phase,p.1∈s→japaneseBracket p.2^10*‖iteratedFDeriv ℝ j f p‖≤A j) →
      ContDiffOn ℝ r (fun q : P×Pos=>∫ v : Pos,f (q.1,q.2,v)) (s×ˢ univ) ∧
      ∀ j≤r,∀ q : P×Pos,q.1∈s→
        ‖iteratedFDeriv ℝ j (fun q : P×Pos=>∫ v : Pos,f (q.1,q.2,v)) q‖≤C*A j*w1PosWeight q.2 := by
  let I := ∫ v : Pos,w1PosWeight v
  have hI : 0≤I := integral_nonneg w1_pos_weight_nonneg
  refine ⟨256*I,by positivity,?_⟩
  intro P _ _ s hs f A hf hA hb
  let S := s×ˢ (univ : Set Phase)
  let U := s×ˢ (univ : Set Pos)
  have hS : IsOpen S := hs.prod isOpen_univ
  have hU : IsOpen U := hs.prod isOpen_univ
  have hp (j : ℕ) (hj : j≤r) (q : P×Pos) (hq : q∈U) (v : Pos) :
      ‖iteratedFDeriv ℝ j (fun p : P×Pos=>f (p.1,p.2,v)) q‖≤256*A j*w1PosWeight q.2*w1PosWeight v := by
    refine (w1_joint_partial_norm_le hs hf hj v q hq.1).trans ?_
    have h := hb j hj (q.1,q.2,v) hq.1
    have hh : ‖iteratedFDeriv ℝ j f (q.1,q.2,v)‖≤A j*(japaneseBracket (q.2,v)^10)⁻¹ := by
      rw [←div_eq_mul_inv,le_div_iff₀ (pow_pos (japaneseBracket_pos _) _),mul_comm]
      exact h
    exact hh.trans ((mul_le_mul_of_nonneg_left (w1_phase_weight_product q.2 v) (hA j hj)).trans_eq (by ring))
  have hmeas (j : ℕ) (hj : j≤r) (q : P×Pos) (hq : q∈U) :
      AEStronglyMeasurable (fun v : Pos=>iteratedFDeriv ℝ j (fun p : P×Pos=>f (p.1,p.2,v)) q) volume := by
    have hc' : ContinuousOn (iteratedFDeriv ℝ j f) S :=
      (hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast hj) hS.uniqueDiffOn).congr
        (iteratedFDerivWithin_of_isOpen j hS).symm
    have hM : MapsTo (fun v : Pos=>(q.1,q.2,v)) univ S := fun _ _=>⟨hq.1,mem_univ _⟩
    have hcont : Continuous (fun v : Pos=>iteratedFDeriv ℝ j f (q.1,q.2,v)) :=
      continuousOn_univ.mp (hc'.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn hM)
    have hcl := (ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin j=>(w1_jointInsert : (P×Pos)→L[ℝ] (P×Phase)))).continuous.comp hcont
    exact (hcl.congr fun v=>(w1_joint_partial_eq hs hf hj v q hq.1).symm).aestronglyMeasurable
  have hslice (v : Pos) : ContDiffOn ℝ r (fun q : P×Pos=>f (q.1,q.2,v)) U := by
    exact hf.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
      (fun q hq=>⟨hq.1,mem_univ _⟩)
  obtain ⟨hc,hformula⟩ := contDiffOn_integral_of_dom (U:=U) hU (F:=fun q v=>f (q.1,q.2,v))
    (n:=r) (ae_of_all _ hslice) hmeas
    (fun j hj=>⟨fun v=>256*A j*w1PosWeight v,w1_pos_weight_integrable.const_mul _,
      ae_of_all _ fun v q hq=>(hp j hj q hq v).trans
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (mul_nonneg (by norm_num) (hA j hj)) (w1_pos_weight_le_one q.2))
          (w1_pos_weight_nonneg v))⟩)
  refine ⟨hc,?_⟩
  intro j hj q hq
  rw [hformula j hj q ⟨hq,mem_univ _⟩]
  calc
    _ ≤ ∫ v : Pos,‖iteratedFDeriv ℝ j (fun p : P×Pos=>f (p.1,p.2,v)) q‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ v : Pos,256*A j*w1PosWeight q.2*w1PosWeight v :=
      integral_mono_of_nonneg (ae_of_all _ fun _=>norm_nonneg _)
        (w1_pos_weight_integrable.const_mul _) (ae_of_all _ fun v=>hp j hj q ⟨hq,mem_univ _⟩ v)
    _ = _ := by rw [integral_const_mul]; unfold I; ring

end RieszChaos.ProofsB
