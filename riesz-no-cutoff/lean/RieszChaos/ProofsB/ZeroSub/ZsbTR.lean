module

public import RieszChaos.ProofsB.ZeroSub.ZsbArray
public import RieszChaos.ProofsB.VarSup.ProcessPropDeriv

/-! # Uniform generator bounds for any choice of the backward array -/
@[expose] public section

namespace RieszChaos.ProofsB

attribute [local instance] zsb_pair_smul

open MeasureTheory Set Filter RieszChaos.Proofs

variable {α T R : ℝ} {f : ℝ → Phase → ℝ} {g : Phase → ℝ} {χ : ℝ → ℝ}

theorem zsb_tr_cont {μ : Measure Phase} [IsProbabilityMeasure μ]
    {I : Set ℝ} {K : ℝ → Phase → Phase → ℝ} {G : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hk : SmoothKernelFamily μ I K)
    (hr : ∀ t ∈ I, RepresentsIntegralOperator (K t) (G t)) : ContinuousOn G I := by
  obtain ⟨L,hL,hb⟩ := hk.bdd
  have hm : ∀ t ∈ I, Measurable (Function.uncurry (K t)) := by
    intro t ht
    have hc : Continuous (fun z : Phase × Phase => (t, z)) :=
      continuous_const.prodMk continuous_id
    exact (hk.cont.comp_continuous hc (fun z => ⟨ht, mem_univ z⟩)).measurable
  have hcont : ∀ x y, ContinuousOn (fun t => K t x y) (I) := by
    intro x y
    exact hk.cont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => ⟨ht, mem_univ (x, y)⟩)
  exact rb_norm_continuousOn_of_kernel hL hr hm hb hcont

theorem zsb_tr_bound (hα : IsRieszExponent α) (hf : FlatProfile α T f)
    (hg : ZlgEnvelope f g) (D : LinearisedData α T f) (hχ : SmoothCutoff χ)
    (P : ZsbArray D (zsbF hα hf g) χ) (hR : 0 < R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n (hn : 1 ≤ n),
      ContinuousOn (P R hR n hn).TR (profileTimeInterval T) ∧
      ∀ t ∈ profileTimeInterval T, ‖(P R hR n hn).TR t‖ ≤ M := by
  have H := zsb_family hα hf hg
  have hT : 0 ≤ T+1 := by linarith [hf.hT]
  have h0 := FlatM4.pr_zero_mem_interval hf
  let l : ℝ := 1/16
  have hl : 0 < l := by unfold l; norm_num
  have hl' : l < 1/8 := by unfold l; norm_num
  obtain ⟨A,hA,ha⟩ := zsb_gen_jets hα hf hg D.frame.characteristics hχ hR hl hl'
  obtain ⟨W,hW,hw⟩ := zsb_weight_norm H hl hl'
  refine ⟨A * W^2, by positivity, fun n hn => ?_⟩
  haveI : IsProbabilityMeasure (vlasovMeasure (zsbF hα hf g n) 0) :=
    zer_oneParticle_isProb _ (H.prob n 0 h0)
  have hk := zsb_rk_smoothFamily hα (zsb_slice hα hf hg hn)
    (zsb_row_frame hα hf hg D.frame.characteristics n) hχ hR
  have hr := (P R hR n hn).prop.represents
  let K := regularisedPulledBackKernel α χ R (zsbF hα hf g n) D.Φ
  refine ⟨zsb_tr_cont hk hr, ?_⟩
  intro t ht
  obtain ⟨hi,hw'⟩ := hw n hn 0 h0
  let hx := kp_global_of_smooth hT hk
  have hr' : RepresentsIntegralOperator (K (kpProj 0 (T+1) t)) ((P R hR n hn).TR t) := by
    rw [kpProj_of_mem ht]
    exact hr t ht
  exact zsr_generator_norm_le hx (r := t) hr' hi
    (fun z => Real.rpow_nonneg ((H.trans n hn).positive 0 h0 z).le _) hA hW hw'
    (fun r z y => (le_add_of_nonneg_right (norm_nonneg _)).trans
      (ha n hn _ (kpProj_mem hT r) (z,y)))

#print axioms zsb_tr_cont
#print axioms zsb_tr_bound

end RieszChaos.ProofsB

