module

public import RieszChaos.ProofsB.Cut.SubMixtureHintRows
public import RieszChaos.ProofsB.Cut.SubMixtureHintCenter
public import RieszChaos.ProofsB.Cut.SubMixtureHintAverage

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory

set_option maxHeartbeats 680000 in
theorem cut_sub_mix_hint_continuous (D : CutTrial) {N : ℕ} {r s : ℝ}
    (hβ : CutParam (fun t (q : Phase × Phase) =>
      shellSymmetrisedKernel D.α D.χ r (D.F N) (micClamp D.T t) q.1 q.2)) :
    Continuous (fun p : (Phase × Phase) × ℝ =>
      mthree_advected D.T D.α D.χ r (D.F N) D.flow.Φ s p.2 p.1.1 p.1.2) := by
  let τ (p : (Phase × Phase) × ℝ) := micClamp D.T (s+p.2)
  let a (p : (Phase × Phase) × ℝ) := D.flow.Φ (τ p) s p.1.1
  let b (p : (Phase × Phase) × ℝ) := D.flow.Φ (τ p) s p.1.2
  have hτ : Continuous τ := (micClamp_continuous D.T).comp (continuous_const.add continuous_snd)
  have hΦ := (cut_path_flow_all D).continuous
  have h₁ : Continuous a := hΦ.comp (hτ.prodMk (continuous_const.prodMk continuous_fst.fst))
  have h₂ : Continuous b := hΦ.comp (hτ.prodMk (continuous_const.prodMk continuous_fst.snd))
  have h := hβ.cont.comp ((continuous_const.add continuous_snd).prodMk (h₁.prodMk h₂) :
    Continuous (fun p : (Phase × Phase) × ℝ => (s+p.2,a p,b p)))
  exact h

set_option maxHeartbeats 725000 in
theorem cut_sub_mix_hint_actual (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N))
    {η : ℝ} (hη : 0 < η) :
    ∃ H : ℝ, 0 < H ∧ H ≤ 1 ∧ ∃ C ≥ 0,
      ∀ N ≥ 2, ∀ d : ℝ, 0 ≤ d → d ≤ 2-D.α →
      ∀ r h s : ℝ, 0 < r → r ≤ h → h ≤ H → s ∈ Icc 0 D.T →
      let V := pairKernelAverage (N := N) (fun z w => h⁻¹*shlHint D.T h D.α D.χ r (D.F N) D.flow.Φ s z w)
      Integrable V (productLaw (D.F N) s N) ∧
      (∫ X, |V X| ∂productLaw (D.F N) s N) ≤ C*(N:ℝ)^η*h^(-(1/2:ℝ))*r^d := by
  obtain ⟨H,hH,hH₁,C,hC,HC⟩ := cut_sub_mix_hint_rows D hm ha hη
  obtain ⟨B,hB,HB⟩ := cut_mix_flow_shell_jets D hm ha
    (cut_mix_canonical_field_jet D hm (m := 4) (by omega))
    (cut_mix_canonical_score_jet D hm ha 3 hη)
  refine ⟨H,hH,hH₁,C,hC,?_⟩
  intro N hN d hd had r h s hr hrh hh hs V
  have hN' : 1 ≤ N := by omega
  have hh' := hr.trans_le hrh
  have hs' := profileTimeInterval_subset hs
  let μ := vlasovMeasure (D.F N) s
  let _ : IsProbabilityMeasure μ := D.prob N hN' s hs'
  let J := shlHint D.T h D.α D.χ r (D.F N) D.flow.Φ s
  let F := mthree_advected D.T D.α D.χ r (D.F N) D.flow.Φ s
  let ν := (volume : Measure ℝ).restrict (Ioc 0 h)
  let _ : IsFiniteMeasure ν := ⟨by dsimp [ν]; rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hβ := cut_sub_mix_shell_param D hm ha hN' hr
  have hF : Continuous (fun p : (Phase × Phase) × ℝ => F p.2 p.1.1 p.1.2) :=
    cut_sub_mix_hint_continuous D hβ
  have hJ : Continuous (Function.uncurry J) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (f := fun (p : Phase × Phase) u => F u p.1 p.2) hF 0 h
  have hbound (u : ℝ) (hu : u ∈ Ioc (0:ℝ) h) (i j : Phase) :
      ‖F u i j‖ ≤ mthree_cap D.α (B*(N:ℝ)^η) r h 0 := by
    have hu₁ : u ∈ Icc (0:ℝ) 1 := ⟨hu.1.le,hu.2.trans (hh.trans hH₁)⟩
    have ht : s+u ∈ profileTimeInterval D.T := ⟨add_nonneg hs.1 hu₁.1,add_le_add hs.2 hu₁.2⟩
    have h := (HB N hN r hr s hs u hu₁ i.1 j.1).2 0 (by omega) (i.2,j.2)
    have hm' : ‖F u i j‖ ≤ mthree_major D.α (B*(N:ℝ)^η) r D.flow.Φ s i j 0 u := by
      simpa only [F,mthree_advected,micClamp_of_mem ht,norm_iteratedFDeriv_zero,Prod.mk.eta,mthree_major] using h
    exact hm'.trans (mthree_major_le (by positivity) hr (Ioc_subset_Icc_self hu) D.α D.flow.Φ s i j 0)
  have hfub (i : Phase) : Integrable (fun p : Phase × ℝ => F p.2 i p.1) (μ.prod ν) := by
    have hm := (hF.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd :
      Continuous (fun p : Phase × ℝ => ((i,p.1),p.2)))).measurable
    have hu : ∀ᵐ p : Phase × ℝ ∂(μ.prod ν), p.2 ∈ Ioc 0 h :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    exact (integrable_const _).mono' hm.aestronglyMeasurable (hu.mono fun p hp => hbound p.2 hp i p.1)
  have hc : IsSeparatelyCentred μ J := by
    apply cut_sub_hint_center_generic D.hT hh'
      (cut_mix_canonical_measure_preserving D hm N hN' s hs')
      (fun t ht => cut_sub_mix_shell_center_at D hm ha hN hr ht) _ _ hfub
    · intro t ht
      have hc := hβ.cont.comp (continuous_const.prodMk continuous_id :
        Continuous (fun q : Phase × Phase => (t,q)))
      change Measurable (fun q : Phase × Phase => shellSymmetrisedKernel D.α D.χ r (D.F N) t q.1 q.2)
      simpa only [Function.comp_def,Function.uncurry, micClamp_of_mem ht] using hc.measurable
    · intro t ht z w
      exact mic_shell_symmetric D.α D.χ r (D.F N) t z w
  exact cut_sub_hint_average (N := N) hJ.measurable hc hh' hr (by positivity : 0 ≤ C*(N:ℝ)^η)
    (HC N hN d hd had r h s hr hrh hh hs)

end RieszChaos.ProofsB
