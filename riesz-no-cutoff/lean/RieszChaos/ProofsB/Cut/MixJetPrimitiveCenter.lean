module

public import RieszChaos.ProofsB.Cut.MixJetShellCenter
public import RieszChaos.ProofsB.Cut.MixJetFlowShell

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory RieszChaos.Proofs
open scoped ContDiff

private theorem cut_mix_fixed_mark_integrand_meas {G : ℝ × Phase × Phase → ℝ}
    (hG : Measurable G) (z : Phase) (h : ℝ) :
    Measurable (fun p : Phase × ℝ => (1-p.2/h)*G (p.2,z,p.1)) :=
  (measurable_const.sub (measurable_snd.div_const h)).mul
    (hG.comp (measurable_snd.prodMk (measurable_const.prodMk measurable_fst)))

set_option maxHeartbeats 650000 in
theorem cut_mix_primitive_center (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {N : ℕ} (hN : 1 ≤ N)
    (hpush : ∀ s ∈ profileTimeInterval D.T, ∀ t ∈ profileTimeInterval D.T,
      MeasurePreserving (D.flow.Φ t s) (vlasovMeasure (D.F N) s) (vlasovMeasure (D.F N) t))
    (hscore : ∀ t ∈ profileTimeInterval D.T, ∃ S : ℝ, Continuous (velocityScore (D.F N) t) ∧
      ∀ z, ‖velocityScore (D.F N) t z‖ ≤ S)
    (hD : ∀ t ∈ profileTimeInterval D.T, ∃ A ≥ 0, ContDiff ℝ 2 (D.F N t) ∧
      (∀ z, 0 < D.F N t z) ∧ ∀ z, ‖fderiv ℝ (D.F N t) z‖ ≤ A*japaneseBracket z^(-(8:ℝ)))
    (hd : ∀ t ∈ profileTimeInterval D.T, Differentiable ℝ (Real.log ∘ D.F N t))
    {r h s : ℝ} (hr : 0 < r) (hh : 0 < h) (hh1 : h ≤ 1) (hs : s ∈ Icc 0 D.T)
    {C : ℝ} (hC : 0 ≤ C)
    (hvel : mthree_velocity_bound D.α D.T (D.F N) D.flow.Φ D.χ C) :
    IsSeparatelyCentred (vlasovMeasure (D.F N) s)
      (shlP D.T h D.α D.χ r (D.F N) D.flow.Φ s) := by
  have hs' := profileTimeInterval_subset hs
  refine cut_mark_primitive_center D.hT hh hs' (hpush s hs') ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨S,hSc,hSb⟩ := hscore t ht
    obtain ⟨A,hA,hcd,hpos,hAj⟩ := hD t ht
    exact cut_mix_shell_center D hm hN ht hr hcd hpos hA hAj hSc hSb
  · intro t ht
    obtain ⟨_,hS,_⟩ := hscore t ht
    obtain ⟨_,_,HE⟩ := cut_mix_shell_field_jets D hm
    have hK := (mthree_kernel_smooth (α := D.α) D.hχ hr).continuous
    have hE := (HE N hN r hr t ht).1.continuous
    have hc {a b : Phase × Phase → Phase} (ha : Continuous a) (hb : Continuous b) :
        Continuous (fun p => shellLinearisedKernel D.α D.χ r (D.F N) t (a p) (b p)) :=
      (hS.comp ha).inner ((hK.comp ((continuous_fst.comp ha).sub (continuous_fst.comp hb))).sub
        (hE.comp (continuous_fst.comp ha)))
    exact ((hc continuous_fst continuous_snd).add (hc continuous_snd continuous_fst)).measurable
  · intro t ht z w
    unfold shellSymmetrisedKernel bKernel
    exact add_comm _ _
  · intro z
    let μ := vlasovMeasure (D.F N) s
    let ν := (volume : Measure ℝ).restrict (Ioc 0 h)
    let _ : IsProbabilityMeasure μ := D.prob N hN s hs'
    let _ : IsFiniteMeasure ν := ⟨by dsimp [ν]; rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    let G := fun p : Phase × ℝ => (1-p.2/h)*
      mthree_advected D.T D.α D.χ r (D.F N) D.flow.Φ s p.2 z p.1
    have hmG : Measurable G :=
      cut_mix_fixed_mark_integrand_meas (cut_mix_advected_shell_meas D hm hN hd hr s) z h
    refine (integrable_const (mthree_cap D.α C r h 0)).mono' hmG.aestronglyMeasurable ?_
    have hu : ∀ᵐ p : Phase × ℝ ∂(μ.prod ν), p.2 ∈ Ioc 0 h :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hu] with p hp
    have hp' : p.2 ∈ Icc 0 1 := ⟨hp.1.le,hp.2.trans hh1⟩
    have hmain := (hvel r hr s hs p.2 hp' z.1 p.1.1).2 0 (by norm_num) (z.2,p.1.2)
    rw [norm_iteratedFDeriv_zero] at hmain
    have hw : |1-p.2/h| ≤ 1 := by
      have h₀ := div_nonneg hp.1.le hh.le
      have h₁ := (div_le_one hh).mpr hp.2
      rw [abs_of_nonneg (by linarith)]
      linarith
    calc
      ‖G p‖ ≤ ‖mthree_advected D.T D.α D.χ r (D.F N) D.flow.Φ s p.2 z p.1‖ := by
        unfold G
        rw [norm_mul,Real.norm_eq_abs (1-p.2/h)]
        exact mul_le_of_le_one_left (norm_nonneg _) hw
      _ ≤ _ := hmain.trans (mthree_major_le hC hr (Ioc_subset_Icc_self hp) D.α D.flow.Φ s z p.1 0)

end RieszChaos.ProofsB
