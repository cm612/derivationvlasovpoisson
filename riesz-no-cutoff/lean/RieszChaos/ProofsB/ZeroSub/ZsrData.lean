module

public import RieszChaos.Proofs.RegBackwardData
public import RieszChaos.ProofsB.ZeroSub.ZsbLayers

/-! # Regularised backward data in a prescribed frame -/
@[expose] public section

open MeasureTheory Filter Set
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos.Proofs

/-- A smooth bounded kernel has a norm-continuous representing generator. -/
theorem zsr_generator {μ : Measure Phase} [IsProbabilityMeasure μ]
    {S : Set ℝ} {K : ℝ → Phase → Phase → ℝ} (hK : SmoothKernelFamily μ S K) :
    ∃ G : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ,
      ContinuousOn G S ∧ ∀ t ∈ S, RepresentsIntegralOperator (K t) (G t) := by
  classical
  obtain ⟨M, hM0, hM⟩ := hK.bdd
  have hm : ∀ t ∈ S, Measurable (Function.uncurry (K t)) := by
    intro t ht
    have hc : Continuous (fun z : Phase × Phase => (t, z)) :=
      continuous_const.prodMk continuous_id
    exact (hK.cont.comp_continuous hc (fun z => ⟨ht, mem_univ z⟩)).measurable
  have hcont : ∀ x y, ContinuousOn (fun t => K t x y) S := by
    intro x y
    exact hK.cont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => ⟨ht, mem_univ (x, y)⟩)
  have hex (t : ℝ) : ∃ G : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ,
      t ∈ S → RepresentsIntegralOperator (K t) G := by
    by_cases ht : t ∈ S
    · have hMn : ∀ x y, ‖K t x y‖ ≤ M := fun x y => by
        simpa only [Real.norm_eq_abs] using hM t ht x y
      obtain ⟨G, hG⟩ := pr_schur_exists_operator (μ := μ) (hm t ht)
        (Cr := Real.toNNReal M) (Cc := Real.toNNReal M)
        (Eventually.of_forall fun x => pr_bounded_row hMn x)
        (Eventually.of_forall fun y => pr_bounded_col hMn y)
      exact ⟨G, fun _ => hG⟩
    · exact ⟨0, fun h => (ht h).elim⟩
  choose G hG using hex
  exact ⟨G, rb_norm_continuousOn_of_kernel hM0 hG hm hM hcont, hG⟩

/-- Construct a backward representative from the regularised kernel in
the prescribed common frame. -/
theorem zsr_backwardData {α T R : ℝ} {f g : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    (D : LinearisedData α T f) [IsProbabilityMeasure (vlasovMeasure g 0)]
    (hT : 0 ≤ T + 1)
    (hK : SmoothKernelFamily (vlasovMeasure g 0) (profileTimeInterval T)
      (regularisedPulledBackKernel α χ R g D.Φ)) :
    ∃ P : ZsbBackwardData D g χ R,
      ContinuousOn P.TR (profileTimeInterval T) ∧
      P.P = kp10P (kp_global_of_smooth hT hK) (kpExt P.TR 0 (T + 1)) := by
  obtain ⟨G, hGc, hG⟩ := zsr_generator hK
  have hprop := kp_isProp hG hGc hT
  let Kx := kp_global_of_smooth hT hK
  let Gx := kpExt G 0 (T + 1)
  have hx : Continuous Gx :=
    hGc.comp_continuous (kpProj_continuous 0 (T + 1)) (fun t => kpProj_mem hT t)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T + 1)).exists_bound_of_continuousOn hGc
  have hMx : ∀ t, ‖Gx t‖ ≤ M := fun t => hM _ (kpProj_mem hT t)
  have hrep : ∀ t, RepresentsIntegralOperator
      (regularisedPulledBackKernel α χ R g D.Φ (kpProj 0 (T + 1) t)) (Gx t) :=
    fun t => hG _ (kpProj_mem hT t)
  have hs0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, hT⟩
  obtain ⟨C, _, hC⟩ := kp10_bdd_R Kx hx hMx hT
  have hneg : ∀ t ∈ profileTimeInterval T,
      IsHilbertSchmidt (A_t_R (fun x y => pr_U Gx x y) t) := by
    intro t ht
    have hsq : IsHilbertSchmidtKernel (vlasovMeasure g 0) (kp10P Kx Gx 0 t) := by
      unfold IsHilbertSchmidtKernel
      have hc := (kp11_kp10P_contDiff Kx hx hMx 0 t).continuous
      refine MemLp.of_bound hc.aestronglyMeasurable C (ae_of_all _ fun z => ?_)
      rw [Real.norm_eq_abs]
      exact hC 0 ⟨by linarith, hT⟩ t ⟨by linarith [ht.1], ht.2⟩ z.1 z.2
    obtain ⟨w, b, hs⟩ := isHilbertSchmidt_of_representsIntegralOperator_proof hsq
      (kp10_represents Kx hx hMx hrep 0 t)
    exact ⟨w, b, by simpa [A_t_R, norm_neg] using hs⟩
  refine ⟨{
    TR := G
    UR := fun t s => pr_U Gx t s
    prop := hprop
    P := kp10P Kx Gx
    represents := fun s _ t _ => kp10_represents Kx hx hMx hrep s t
    symmetric := fun s _ t _ => kp10_symm Kx s t
    centred := fun s _ t _ => kp12_kp10P_centred Kx hx hMx s t
    spectral := fun t ht => (bd_spectral_of_prop hprop hs0 ht (hneg t ht)).some
  }, hGc, rfl⟩

#print axioms zsr_generator
#print axioms zsr_backwardData

end RieszChaos.ProofsB
