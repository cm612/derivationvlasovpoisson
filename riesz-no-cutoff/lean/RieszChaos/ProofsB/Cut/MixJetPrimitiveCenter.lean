module

public import RieszChaos.ProofsB.Cut.MixJetMeas
public import RieszChaos.ProofsB.Cut.MixSymbolKernel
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
    (ha : cut_mix_symbol D)
    (hscore : ∀ t ∈ profileTimeInterval D.T, ∃ S : ℝ, Continuous (D.a N t) ∧
      ∀ z, ‖D.a N t z‖ ≤ S)
    {r h s : ℝ} (hr : 0 < r) (hh : 0 < h) (hh1 : h ≤ 1) (hs : s ∈ Icc 0 D.T)
    {C : ℝ} (hC : 0 ≤ C)
    (hvel : cut_mix_velocity_bound D N C) :
    IsSeparatelyCentred (vlasovMeasure (D.F N) s)
      (cut_mix_p D h r N s) := by
  have hs' := profileTimeInterval_subset hs
  refine cut_mark_primitive_center D.hT hh hs' (hpush s hs') ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨S,hSc,hSb⟩ := hscore t ht
    exact cut_mix_shell_center D hm hN ht hr hSc hSb
  · intro t ht
    obtain ⟨S,hSc,hSb⟩ := hscore t ht
    exact (cut_mix_q_continuous D hm hN ht hr hSc hSb).measurable
  · intro t ht z w
    exact cut_mix_q_symm D r N t z w
  · intro z
    let μ := vlasovMeasure (D.F N) s
    let ν := (volume : Measure ℝ).restrict (Ioc 0 h)
    let _ : IsProbabilityMeasure μ := D.prob N hN s hs'
    let _ : IsFiniteMeasure ν := ⟨by dsimp [ν]; rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    let G := fun p : Phase × ℝ => (1-p.2/h)*
      cut_mix_adv D r N s p.2 z p.1
    have hmG : Measurable G :=
      cut_mix_fixed_mark_integrand_meas (cut_mix_advected_shell_meas D hm ha hN hr s) z h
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
      ‖G p‖ ≤ ‖cut_mix_adv D r N s p.2 z p.1‖ := by
        unfold G
        rw [norm_mul,Real.norm_eq_abs (1-p.2/h)]
        exact mul_le_of_le_one_left (norm_nonneg _) hw
      _ ≤ _ := hmain.trans (mthree_major_le hC hr (Ioc_subset_Icc_self hp) D.α D.flow.Φ s z p.1 0)

end RieszChaos.ProofsB
