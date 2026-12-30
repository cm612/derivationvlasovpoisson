module
public import RieszChaos.ProofsB.InfoData.PerturbDensityJets
public import CoulombCutoff.Infra.Potential.SupBound
public import CoulombCutoff.Infra.Potential.Derivative

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Finset Filter CoulombCutoff Metric
open scoped ContDiff

/-- A common integrable spatial majorant for the Coulomb convolution,
with an L¹ bound independent of its center. -/
theorem w1_weighted_kernel_integral :
    ∃ C : ℝ,0≤C ∧ ∀ x : Pos,
      Integrable (fun y : Pos=>‖CoulombCutoff.coulombKernel 1 y‖*w1PosWeight (x-y)) ∧
      ∫ y : Pos,‖CoulombCutoff.coulombKernel 1 y‖*w1PosWeight (x-y)≤C := by
  let I := ∫ y : Pos,w1PosWeight y
  have hI : 0≤I := integral_nonneg w1_pos_weight_nonneg
  refine ⟨4*Real.pi+I,by positivity,?_⟩
  intro x
  have hW (y : Pos) : |w1PosWeight y|≤1 := by rw [abs_of_nonneg (w1_pos_weight_nonneg y)]; exact w1_pos_weight_le_one y
  have hi := (integrable_kernelConv_integrand 1 w1_pos_weight_integrable hW x).norm
  have he (y : Pos) : ‖w1PosWeight y • CoulombCutoff.coulombKernel 1 (x-y)‖=‖CoulombCutoff.coulombKernel 1 (x-y)‖*w1PosWeight y := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (w1_pos_weight_nonneg y),mul_comm]
  simp_rw [he] at hi
  have hi' := hi.comp_sub_left x
  have hfun : ((fun y : Pos=>‖CoulombCutoff.coulombKernel 1 (x-y)‖*w1PosWeight y) ∘ fun y=>x-y)=
      fun y=>‖CoulombCutoff.coulombKernel 1 y‖*w1PosWeight (x-y) := by funext y; simp
  simp only [sub_sub_cancel] at hi'
  refine ⟨hi',?_⟩
  have hb := aux_pointwise 1 (r := 1) hW (by norm_num : (0:ℝ)<1) x
  have H : ∫ y : Pos,‖CoulombCutoff.coulombKernel 1 (x-y)‖*w1PosWeight y ≤
      ∫ y : Pos, 1*(‖CoulombCutoff.coulombKernel 1 (x-y)‖*(Metric.ball x 1).indicator 1 y)+
        |(1:ℝ)| *((1:ℝ)^2)⁻¹ * |w1PosWeight y| := by
    refine integral_mono hi ?_ (fun y=>by rw [←he]; exact hb y)
    exact ((aux_near_int 1 (by norm_num : (0:ℝ)<1) x).const_mul 1).add
      (w1_pos_weight_integrable.abs.const_mul _)
  rw [←integral_sub_left_eq_self (fun y : Pos=>‖CoulombCutoff.coulombKernel 1 (x-y)‖*w1PosWeight y) volume x] at H
  simp_rw [sub_sub_cancel] at H
  rw [integral_add ((aux_near_int 1 (by norm_num : (0:ℝ)<1) x).const_mul 1)
    (w1_pos_weight_integrable.abs.const_mul _),integral_const_mul,aux_near_integral 1 (by norm_num : (0:ℝ)<1) x,
    integral_const_mul] at H
  simp only [one_mul,abs_one,one_pow,inv_one] at H
  simp_rw [abs_of_nonneg (w1_pos_weight_nonneg _)] at H
  simpa [I,mul_one] using H

/-- A bounded shift of the center costs at most a fixed factor in the
decay weight. It is used only for local dominated differentiation. -/
theorem w1_pos_weight_shift (x y z : Pos) (h : ‖x-y‖≤1) :
    w1PosWeight (x-z)≤16*w1PosWeight (y-z) := by
  have hle : 1+‖y-z‖≤2*(1+‖x-z‖) := by
    have he : y-z=(y-x)+(x-z) := by abel
    rw [he]
    have hh := norm_add_le (y-x) (x-z)
    rw [norm_sub_rev] at hh
    linarith [norm_nonneg (x-z)]
  unfold w1PosWeight
  rw [←div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have H := pow_le_pow_left₀ (by positivity : 0≤1+‖y-z‖) hle 4
  simpa only [mul_pow,show (2:ℝ)^4=16 by norm_num,one_mul] using H

section Joint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Joint convolution of a parameter-dependent spatial density, with
derivatives taken on the marginal rather than the singular kernel. -/
noncomputable def w1_jointKernelConv (g : P×Pos→ℝ) (p : P×Pos) : Pos :=
  ∫ y : Pos,g (p.1,p.2-y) • CoulombCutoff.coulombKernel 1 y

set_option maxHeartbeats 1000000 in
/-- Every joint derivative of the Coulomb field is bounded linearly by
the same-order weighted marginal derivative. No loss of even one
phase derivative and no dimension-dependent multiplier. -/
theorem w1_joint_kernel_jets (r : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ (s : Set P) (hs : IsOpen s)
      (g : P×Pos→ℝ) (A : ℕ→ℝ),
      ContDiffOn ℝ r g (s×ˢ univ) → (∀ j≤r,0≤A j) →
      (∀ j≤r,∀ p : P×Pos,p.1∈s→‖iteratedFDeriv ℝ j g p‖≤A j*w1PosWeight p.2) →
      ContDiffOn ℝ r (w1_jointKernelConv g) (s×ˢ univ) ∧
        ∀ j≤r,∀ p : P×Pos,p.1∈s→‖iteratedFDeriv ℝ j (w1_jointKernelConv g) p‖≤C*A j := by
  obtain ⟨C,hC,hint⟩ := w1_weighted_kernel_integral
  refine ⟨C,hC,?_⟩
  intro s hs g A hg hA hb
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

end Joint
end RieszChaos.ProofsB
