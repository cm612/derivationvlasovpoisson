module
public import RieszChaos.ProofsB.InfoData.PerturbJointField

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Finset Filter CoulombCutoff Metric
open scoped ContDiff

set_option maxHeartbeats 1000000 in
/-- Every joint derivative of the Coulomb field is bounded linearly by
the same-order weighted marginal derivative. No loss of even one
phase derivative and no dimension-dependent multiplier. -/
theorem w1_joint_kernel_jets_uniform (r : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (s : Set P) (hs : IsOpen s)
      (g : P×Pos→ℝ) (A : ℕ→ℝ),
      ContDiffOn ℝ r g (s×ˢ univ) → (∀ j≤r,0≤A j) →
      (∀ j≤r,∀ p : P×Pos,p.1∈s→‖iteratedFDeriv ℝ j g p‖≤A j*w1PosWeight p.2) →
      ContDiffOn ℝ r (w1_jointKernelConv g) (s×ˢ univ) ∧
        ∀ j≤r,∀ p : P×Pos,p.1∈s→‖iteratedFDeriv ℝ j (w1_jointKernelConv g) p‖≤C*A j := by
  obtain ⟨C,hC,hint⟩ := w1_weighted_kernel_integral
  refine ⟨C,hC,?_⟩
  intro P _ _ s hs g A hg hA hb
  let S := s×ˢ (univ : Set Pos)
  have hS : IsOpen S := hs.prod isOpen_univ
  let F := fun (p : P×Pos) (y : Pos)=>g (p.1,p.2-y) • CoulombCutoff.coulombKernel 1 y
  have he (j : ℕ) (hj : j≤r) (p : P×Pos) (hp : p∈S) (y : Pos) :
      iteratedFDeriv ℝ j (fun q=>F q y) p =
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (CoulombCutoff.coulombKernel 1 y)).compContinuousMultilinearMap
          (iteratedFDeriv ℝ j g (p.1,p.2-y)) := by
    let b : P×Pos := (0,-y)
    have hmap : MapsTo (fun p : P×Pos=>b+p) S S := by intro q hq; exact ⟨by simpa [b] using hq.1,mem_univ _⟩
    have hc : ContDiffAt ℝ r (fun p : P×Pos=>g (b+p)) p :=
      (hg.comp (contDiff_const.add contDiff_id).contDiffOn hmap).contDiffAt (hS.mem_nhds hp)
    have hf : (fun q=>F q y)=(fun q=>g (b+q) • CoulombCutoff.coulombKernel 1 y) := by
      funext q
      unfold F b
      rw [show ((0,-y):P×Pos)+q=(q.1,q.2-y) by ext <;> simp [sub_eq_add_neg,add_comm]]
    rw [hf,iteratedFDeriv_smul_const_apply (hc.of_le (by exact_mod_cast hj)),iteratedFDeriv_comp_add_left]
    have h : b+p=(p.1,p.2-y) := by ext <;> simp [b,sub_eq_add_neg,add_comm]
    rw [h]
  have hbound (j : ℕ) (hj : j≤r) (p : P×Pos) (hp : p∈S) (y : Pos) :
      ‖iteratedFDeriv ℝ j (fun q=>F q y) p‖≤A j*(‖CoulombCutoff.coulombKernel 1 y‖*w1PosWeight (p.2-y)) := by
    rw [he j hj p hp y]
    refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
    rw [ContinuousLinearMap.norm_smulRight_apply,ContinuousLinearMap.norm_id,one_mul]
    have h := mul_le_mul_of_nonneg_left (hb j hj (p.1,p.2-y) hp.1) (norm_nonneg (CoulombCutoff.coulombKernel 1 y))
    exact h.trans_eq (by ring)
  have hslice (y : Pos) : ContDiffOn ℝ r (fun p=>F p y) S := by
    let b : P×Pos := (0,-y)
    have hmap : MapsTo (fun p : P×Pos=>b+p) S S := fun q hq=>⟨by simpa [b] using hq.1,mem_univ _⟩
    have h : (fun p=>F p y)=fun p=>g (b+p) • CoulombCutoff.coulombKernel 1 y := by
      funext p; unfold b F; rw [show ((0,-y):P×Pos)+p=(p.1,p.2-y) by ext <;> simp [sub_eq_add_neg,add_comm]]
    rw [h]
    exact (hg.comp (contDiff_const.add contDiff_id).contDiffOn hmap).smul contDiffOn_const
  have hmeas (j : ℕ) (hj : j≤r) (p : P×Pos) (hp : p∈S) :
      AEStronglyMeasurable (fun y : Pos=>iteratedFDeriv ℝ j (fun q=>F q y) p) volume := by
    have hgc : ContinuousOn (iteratedFDeriv ℝ j g) S :=
      (hg.continuousOn_iteratedFDerivWithin (by exact_mod_cast hj) hS.uniqueDiffOn).congr
        (iteratedFDerivWithin_of_isOpen j hS).symm
    have hm : MapsTo (fun y : Pos=>(p.1,p.2-y)) univ S := fun _ _=>⟨hp.1,mem_univ _⟩
    have hc' : Continuous (fun y : Pos=>iteratedFDeriv ℝ j g (p.1,p.2-y)) :=
      continuousOn_univ.mp (hgc.comp (continuous_const.prodMk (continuous_const.sub continuous_id)).continuousOn hm)
    have hK : AEStronglyMeasurable (CoulombCutoff.coulombKernel 1) volume := (CoulombCutoff.measurable_coulombKernel 1).aestronglyMeasurable
    have hcl : Continuous (fun y : Pos=>(ContinuousLinearMap.id ℝ ℝ).smulRight y) :=
      (StrongDual.smulRightL ℝ ℝ Pos (ContinuousLinearMap.id ℝ ℝ)).continuous
    -- the coefficient is a measurable continuous-linear-map valued function,
    -- followed by continuous bilinear composition.
    have hL' : AEStronglyMeasurable (fun y : Pos=>(ContinuousLinearMap.id ℝ ℝ).smulRight (CoulombCutoff.coulombKernel 1 y)) volume :=
      hcl.comp_aestronglyMeasurable hK
    have hh := hL'.prodMk hc'.aestronglyMeasurable
    have hcont : Continuous (fun z : (ℝ→L[ℝ] Pos)×ContinuousMultilinearMap ℝ (fun _ : Fin j=>P×Pos) ℝ=>
        z.1.compContinuousMultilinearMap z.2) := (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin j=>P×Pos) ℝ Pos).continuous₂
    exact (hcont.comp_aestronglyMeasurable hh).congr (ae_of_all _ fun y=>(he j hj p hp y).symm)
  have hloc (p : P×Pos) (hp : p∈S) :
      ContDiffOn ℝ r (w1_jointKernelConv g) (S∩Metric.ball p 1) ∧
        ∀ j≤r,iteratedFDeriv ℝ j (w1_jointKernelConv g) p=
          ∫ y : Pos,iteratedFDeriv ℝ j (fun q=>F q y) p := by
    let U := S∩Metric.ball p 1
    have hU : IsOpen U := hS.inter isOpen_ball
    have hdom (j : ℕ) (hj : j≤r) : ∃ H : Pos→ℝ,Integrable H ∧
        ∀ᵐ y : Pos,∀ q∈U,‖iteratedFDeriv ℝ j (fun p=>F p y) q‖≤H y := by
      refine ⟨fun y=>16*A j*(‖CoulombCutoff.coulombKernel 1 y‖*w1PosWeight (p.2-y)),
        (hint p.2).1.const_mul _,?_⟩
      exact ae_of_all _ fun y q hq=>(hbound j hj q hq.1 y).trans (by
        have hdist : ‖q.2-p.2‖≤1 :=
          (show ‖q.2-p.2‖≤‖q-p‖ by change ‖(q-p).2‖≤‖q-p‖; exact norm_snd_le (q-p)).trans
            (by have h' : dist q p < 1 := hq.2; simpa [dist_eq_norm] using h'.le)
        have H := w1_pos_weight_shift q.2 p.2 y hdist
        calc
          _ ≤ A j*(‖CoulombCutoff.coulombKernel 1 y‖*(16*w1PosWeight (p.2-y))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H (norm_nonneg _)) (hA j hj)
          _ = _ := by ring)
    obtain ⟨hc,heq⟩ := contDiffOn_integral_of_dom (U:=U) hU (n:=r) (F:=F)
      (ae_of_all _ fun y=>(hslice y).mono inter_subset_left)
      (fun j hj q hq=>hmeas j hj q (show q∈S from hq.1)) hdom
    exact ⟨hc,fun j hj=>heq j hj p ⟨hp,mem_ball_self one_pos⟩⟩
  refine ⟨?_,?_⟩
  · intro p hp
    exact ((hloc p hp).1.contDiffAt ((hS.inter isOpen_ball).mem_nhds ⟨hp,mem_ball_self one_pos⟩)).contDiffWithinAt
  · intro j hj p hp
    rw [(hloc p ⟨hp,mem_univ _⟩).2 j hj]
    calc
      _ ≤ ∫ y : Pos,‖iteratedFDeriv ℝ j (fun q=>F q y) p‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y : Pos,A j*(‖CoulombCutoff.coulombKernel 1 y‖*w1PosWeight (p.2-y)) :=
        integral_mono_of_nonneg (ae_of_all _ fun _=>norm_nonneg _) ((hint p.2).1.const_mul _) (ae_of_all _ fun y=>hbound j hj p ⟨hp,mem_univ _⟩ y)
      _ ≤ _ := by rw [integral_const_mul,mul_comm (A j)]; exact mul_le_mul_of_nonneg_right (hint p.2).2 (hA j hj)

end RieszChaos.ProofsB
