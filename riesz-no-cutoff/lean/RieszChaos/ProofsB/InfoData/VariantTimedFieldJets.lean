module
public import RieszChaos.ProofsB.InfoData.VariantJointFieldJets
public import RieszChaos.ProofsB.InfoData.PerturbTimedIntegralJet

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Finset Filter Metric
open scoped ContDiff Topology

/-- Continuity in time of all actual parameter-position derivatives of
the variant field, with no loss of derivatives at the singular kernel. -/
theorem w1_variant_timed_kernel_jet {I P : Type} [TopologicalSpace I] [FirstCountableTopology I]
    [NormedAddCommGroup P] [NormedSpace ℝ P] (α ρ : ℝ) (χ : ℝ→ℝ) (hχ : VariantTailCutoff χ) (hα : 1<α ∧ α≤2) (hρ : 0≤ρ) (r : ℕ) (s : Set P) (hs : IsOpen s)
    (g : I→P×Pos→ℝ) (A : ℕ→ℝ)
    (hg : ∀ t,ContDiffOn ℝ r (g t) (s×ˢ univ))
    (hgc : ∀ j≤r,ContinuousOn (fun q : I×(P×Pos)=>iteratedFDeriv ℝ j (g q.1) q.2) (univ×ˢ (s×ˢ univ)))
    (hA : ∀ j≤r,0≤A j)
    (hb : ∀ j≤r,∀ t (p : P×Pos),p.1∈s→‖iteratedFDeriv ℝ j (g t) p‖≤A j*w1PosWeight p.2) :
    ∀ j≤r,ContinuousOn (fun q : I×(P×Pos)=>iteratedFDeriv ℝ j (w1_variantJointKernelConv α ρ χ (g q.1)) q.2)
      (univ×ˢ (s×ˢ univ)) := by
  obtain ⟨C,hC,hintAll⟩ := w1_variant_weighted_kernel_integral
  have hint := hintAll α ρ χ hχ hα hρ
  let S := s×ˢ (univ : Set Pos)
  have hS : IsOpen S := hs.prod isOpen_univ
  let F := fun (t : I) (p : P×Pos) (y : Pos)=>g t (p.1,p.2-y) • variantKernel α ρ χ y
  have he (j : ℕ) (hj : j≤r) (t : I) (p : P×Pos) (hp : p∈S) (y : Pos) :
      iteratedFDeriv ℝ j (fun q=>F t q y) p =
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (variantKernel α ρ χ y)).compContinuousMultilinearMap
          (iteratedFDeriv ℝ j (g t) (p.1,p.2-y)) := by
    let b : P×Pos := (0,-y)
    have hmap : MapsTo (fun p : P×Pos=>b+p) S S := by intro q hq; exact ⟨by simpa [b] using hq.1,mem_univ _⟩
    have hc : ContDiffAt ℝ r (fun p : P×Pos=>g t (b+p)) p :=
      ((hg t).comp (contDiff_const.add contDiff_id).contDiffOn hmap).contDiffAt (hS.mem_nhds hp)
    have hf : (fun q=>F t q y)=(fun q=>g t (b+q) • variantKernel α ρ χ y) := by
      funext q
      unfold F b
      rw [show ((0,-y):P×Pos)+q=(q.1,q.2-y) by ext <;> simp [sub_eq_add_neg,add_comm]]
    rw [hf,iteratedFDeriv_smul_const_apply (hc.of_le (by exact_mod_cast hj)),iteratedFDeriv_comp_add_left]
    have h : b+p=(p.1,p.2-y) := by ext <;> simp [b,sub_eq_add_neg,add_comm]
    rw [h]
  have hbound (j : ℕ) (hj : j≤r) (t : I) (p : P×Pos) (hp : p∈S) (y : Pos) :
      ‖iteratedFDeriv ℝ j (fun q=>F t q y) p‖≤A j*(‖variantKernel α ρ χ y‖*w1PosWeight (p.2-y)) := by
    rw [he j hj t p hp y]
    refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
    rw [ContinuousLinearMap.norm_smulRight_apply,ContinuousLinearMap.norm_id,one_mul]
    have h := mul_le_mul_of_nonneg_left (hb j hj t (p.1,p.2-y) hp.1) (norm_nonneg (variantKernel α ρ χ y))
    exact h.trans_eq (by ring)
  have hslice (t : I) (y : Pos) : ContDiffOn ℝ r (fun p=>F t p y) S := by
    let b : P×Pos := (0,-y)
    have hmap : MapsTo (fun p : P×Pos=>b+p) S S := fun q hq=>⟨by simpa [b] using hq.1,mem_univ _⟩
    have h : (fun p=>F t p y)=fun p=>g t (b+p) • variantKernel α ρ χ y := by
      funext p; unfold b F; rw [show ((0,-y):P×Pos)+p=(p.1,p.2-y) by ext <;> simp [sub_eq_add_neg,add_comm]]
    rw [h]
    exact ((hg t).comp (contDiff_const.add contDiff_id).contDiffOn hmap).smul contDiffOn_const
  have hmeas (j : ℕ) (hj : j≤r) (t : I) (p : P×Pos) (hp : p∈S) :
      AEStronglyMeasurable (fun y : Pos=>iteratedFDeriv ℝ j (fun q=>F t q y) p) volume := by
    have hgc : ContinuousOn (iteratedFDeriv ℝ j (g t)) S :=
      ((hg t).continuousOn_iteratedFDerivWithin (by exact_mod_cast hj) hS.uniqueDiffOn).congr
        (iteratedFDerivWithin_of_isOpen j hS).symm
    have hm : MapsTo (fun y : Pos=>(p.1,p.2-y)) univ S := fun _ _=>⟨hp.1,mem_univ _⟩
    have hc' : Continuous (fun y : Pos=>iteratedFDeriv ℝ j (g t) (p.1,p.2-y)) :=
      continuousOn_univ.mp (hgc.comp (continuous_const.prodMk (continuous_const.sub continuous_id)).continuousOn hm)
    have hK : AEStronglyMeasurable (variantKernel α ρ χ) volume := (w1_variant_kernel_measurable α ρ χ hχ hα.1 hρ).aestronglyMeasurable
    have hcl : Continuous (fun y : Pos=>(ContinuousLinearMap.id ℝ ℝ).smulRight y) :=
      (StrongDual.smulRightL ℝ ℝ Pos (ContinuousLinearMap.id ℝ ℝ)).continuous
    -- the coefficient is a measurable continuous-linear-map valued function,
    -- followed by continuous bilinear composition.
    have hL' : AEStronglyMeasurable (fun y : Pos=>(ContinuousLinearMap.id ℝ ℝ).smulRight (variantKernel α ρ χ y)) volume :=
      hcl.comp_aestronglyMeasurable hK
    have hh := hL'.prodMk hc'.aestronglyMeasurable
    have hcont : Continuous (fun z : (ℝ→L[ℝ] Pos)×ContinuousMultilinearMap ℝ (fun _ : Fin j=>P×Pos) ℝ=>
        z.1.compContinuousMultilinearMap z.2) := (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin j=>P×Pos) ℝ Pos).continuous₂
    exact (hcont.comp_aestronglyMeasurable hh).congr (ae_of_all _ fun y=>(he j hj t p hp y).symm)
  have hcont (j : ℕ) (hj : j≤r) (y : Pos) :
      ContinuousOn (fun q : I×(P×Pos)=>iteratedFDeriv ℝ j (fun p=>F q.1 p y) q.2) (univ×ˢ S) := by
    have hcomp : ContinuousOn (fun q : I×(P×Pos)=>iteratedFDeriv ℝ j (g q.1) (q.2.1,q.2.2-y)) (univ×ˢ S) := (hgc j hj).comp
      (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_snd.comp continuous_snd).sub continuous_const))).continuousOn
      (fun q hq=>show (q.1,q.2.1,q.2.2-y)∈(univ : Set I)×ˢ S from ⟨hq.1,hq.2.1,mem_univ _⟩)
    have hcomp' := ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin j=>P×Pos) ℝ Pos)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (variantKernel α ρ χ y))).continuous.comp_continuousOn hcomp
    exact hcomp'.congr (fun q hq=>he j hj q.1 q.2 hq.2 y)
  have hdom (p : P×Pos) (hp : p∈S) (j : ℕ) (hj : j≤r) : ∃ H : Pos→ℝ,Integrable H ∧
      ∀ᵐ y : Pos,∀ t q,q∈S∩Metric.ball p 1→‖iteratedFDeriv ℝ j (fun p=>F t p y) q‖≤H y := by
    refine ⟨fun y=>16*A j*(‖variantKernel α ρ χ y‖*w1PosWeight (p.2-y)),
      (hint p.2).1.const_mul _,?_⟩
    exact ae_of_all _ fun y t q hq=>(hbound j hj t q hq.1 y).trans (by
      have hdist : ‖q.2-p.2‖≤1 :=
        (show ‖q.2-p.2‖≤‖q-p‖ by change ‖(q-p).2‖≤‖q-p‖; exact norm_snd_le (q-p)).trans
          (by have h' : dist q p < 1 := hq.2; simpa [dist_eq_norm] using h'.le)
      have H := w1_pos_weight_shift q.2 p.2 y hdist
      calc
        _ ≤ A j*(‖variantKernel α ρ χ y‖*(16*w1PosWeight (p.2-y))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H (norm_nonneg _)) (hA j hj)
        _ = _ := by ring)
  exact (w1_timed_integral_jet r S hS F (fun t=>ae_of_all _ (hslice t)) hmeas
    (fun j hj=>ae_of_all _ (hcont j hj)) hdom).2.2

end RieszChaos.ProofsB
