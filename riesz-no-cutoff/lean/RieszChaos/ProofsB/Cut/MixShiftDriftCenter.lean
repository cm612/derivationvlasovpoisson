module
public import RieszChaos.ProofsB.Cut.SubMixtureHintActual
public import RieszChaos.ProofsB.Cut.MixJetCanonicalCenter

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set

set_option maxHeartbeats 740000 in
theorem cut_mix_shift_drift_center (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N)) {N : ℕ} (hN : 2 ≤ N)
    {r h s : ℝ} (hr : 0 < r) (hh' : 0 < h) (hh : h ≤ 1) (hs : s ∈ Icc 0 D.T)
    (i : Phase) :
    (∫ j, micTriDrift D.T h (shellSymmetrisedKernel D.α D.χ r (D.F N)) D.flow.Φ s i j
      ∂vlasovMeasure (D.F N) s) = 0 := by
  let η : ℝ := 1
  have hη : 0 < η := one_pos
  obtain ⟨B,hB,HB⟩ := cut_mix_flow_shell_jets D hm ha
    (cut_mix_canonical_field_jet D hm (m := 4) (by omega))
    (cut_mix_canonical_score_jet D hm ha 3 hη)
  have hN' : 1 ≤ N := by omega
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
  have hbound (u : ℝ) (hu : u ∈ Icc (0:ℝ) h) (i j : Phase) :
      ‖F u i j‖ ≤ mthree_cap D.α (B*(N:ℝ)^η) r h 0 := by
    have hu₁ : u ∈ Icc (0:ℝ) 1 := ⟨hu.1,hu.2.trans hh⟩
    have ht : s+u ∈ profileTimeInterval D.T := ⟨add_nonneg hs.1 hu₁.1,add_le_add hs.2 hu₁.2⟩
    have h := (HB N hN r hr s hs u hu₁ i.1 j.1).2 0 (by omega) (i.2,j.2)
    have hm' : ‖F u i j‖ ≤ mthree_major D.α (B*(N:ℝ)^η) r D.flow.Φ s i j 0 u := by
      simpa only [F,mthree_advected,micClamp_of_mem ht,norm_iteratedFDeriv_zero,Prod.mk.eta,mthree_major] using h
    exact hm'.trans (mthree_major_le (by positivity) hr hu D.α D.flow.Φ s i j 0)
  have hfub (i : Phase) : Integrable (fun p : Phase × ℝ => F p.2 i p.1) (μ.prod ν) := by
    have hm := (hF.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd :
      Continuous (fun p : Phase × ℝ => ((i,p.1),p.2)))).measurable
    have hu : ∀ᵐ p : Phase × ℝ ∂(μ.prod ν), p.2 ∈ Ioc 0 h :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    exact (integrable_const _).mono' hm.aestronglyMeasurable (hu.mono fun p hp => hbound p.2 (Ioc_subset_Icc_self hp) i p.1)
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
  let β := shellSymmetrisedKernel D.α D.χ r (D.F N)
  have he (j : Phase) : F 0 i j = β s i j := by
    unfold F mthree_advected β
    rw [add_zero,micClamp_of_mem hs',D.frame.characteristics.identity s hs',
      D.frame.characteristics.identity s hs']
  have hi : Integrable (β s i) μ := by
    have he' : β s i = fun j => F 0 i j := funext fun j => (he j).symm
    rw [he']
    have hc' := (hF.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const :
      Continuous (fun j : Phase => ((i,j),(0:ℝ))))).measurable
    exact (integrable_const _).mono' hc'.aestronglyMeasurable
      (ae_of_all _ fun j => hbound 0 ⟨le_rfl,hh'.le⟩ i j)
  have hJ' : Integrable (J i) μ := by
    unfold J shlHint
    simp only [intervalIntegral.integral_of_le hh'.le]
    exact (hfub i).integral_prod_left
  change (∫ j, h⁻¹*J i j - β s i j ∂μ) = 0
  rw [integral_sub (hJ'.const_mul _) hi,integral_const_mul,hc.1 i,
    (cut_sub_mix_shell_center_at D hm ha hN hr hs').1 i,mul_zero,sub_zero]

end RieszChaos.ProofsB
