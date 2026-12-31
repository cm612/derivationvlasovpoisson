module

public import RieszChaos.ProofsB.Cut.CoulMixtureRows
public import RieszChaos.ProofsB.Cut.CoulMixtureSmall

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory RieszChaos.Proofs
open scoped InnerProductSpace ENNReal

theorem cut_coul_mix_field_bound
    {f : ℝ → Phase → ℝ} {s : ℝ} (hf : Measurable (f s)) (hn : ∀ z, 0 ≤ f s z)
    [IsProbabilityMeasure (vlasovMeasure f s)]
    {C : ℝ≥0∞} (hC : C ≠ ⊤) {K : Pos → Pos} {x : Pos}
    (hi : Integrable (fun z : Phase => K (x-position z)) (vlasovMeasure f s))
    (hC' : (∫⁻ z : Phase, ENNReal.ofReal ‖K (x-position z)‖ ∂vlasovMeasure f s) ≤ C) :
    ‖∫ y : Pos, spatialDensity f s y • K (x-y)‖ ≤ C.toReal := by
  rw [← cut_slice_kernel_fubini hf hn (fun y => K (x-y)) hi]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1
  rw [ofReal_integral_eq_lintegral_ofReal hi.norm (ae_of_all _ fun _ => norm_nonneg _),
    ENNReal.ofReal_toReal hC]
  exact hC'

set_option maxHeartbeats 500000 in
theorem cut_coul_mixture_bare_integrable (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (hslice : cut_mix_centring_at D)
    (ha : ∀ N, D.a N = velocityScore (D.F N)) :
    ∀ N s, s ∈ Icc 0 D.T →
      Integrable (pairKernelAverage (N := N) (bKernel (linearisedKernel 2 (D.F N)) s))
        (productLaw (D.F N) s N) := by
  have hα : IsRieszExponent (2:ℝ) := by constructor <;> norm_num
  obtain ⟨B,hB,hdec⟩ := cut_mix_density_bracket D hm 8
  obtain ⟨C,_,hC,_,H⟩ := cut_coul_mixture_pair_rows D hm
  intro N s hs
  by_cases hN : N = 0
  · subst N
    have h0 : Integrable (fun _ : Config 0 => (0:ℝ)) (productLaw (D.F 0) s 0) :=
      integrable_zero _ _ _
    exact h0.congr (ae_of_all _ fun Z => (pairKernelAverage_of_le_one (by norm_num) _ Z).symm)
  have hN₁ : 1 ≤ N := by omega
  let f := D.F N
  let μ := vlasovMeasure f s
  let K := linearisedKernel 2 f s
  let P := bKernel (linearisedKernel 2 f) s
  have ht := profileTimeInterval_subset hs
  let _ := D.prob N hN₁ s ht
  have hf := D.meas N hN₁ s ht
  have hnon (z : Phase) := (hdec N s ht z).1
  have hF (z : Phase) := (hdec N s ht z).2
  obtain ⟨L,hL,hscore,_⟩ := hslice N hN₁ s hs
  have hψ : Measurable (velocityScore f s) := by
    rw [show velocityScore f s = D.a N s from congrFun (ha N).symm s]
    exact cut_mix_trial_score_meas D N hN₁ ht
  have hKm : Measurable (Function.uncurry K) := by
    have hE : Measurable (rieszField 2 f s) :=
      cut_slice_kernel_measurable hf (pr_rieszKernel_measurable 2)
    have hk : Measurable (fun p : Phase × Phase => rieszKernel 2 (position p.1-position p.2)) :=
      (pr_rieszKernel_measurable 2).comp ((measurable_fst.comp measurable_fst).sub
        (measurable_fst.comp measurable_snd))
    exact (hψ.comp measurable_fst).inner (hk.sub (hE.comp (measurable_fst.comp measurable_fst)))
  have hE (x : Pos) : ‖rieszField 2 f s x‖ ≤ C.toReal :=
    cut_coul_mix_field_bound hf hnon hC.ne (cut_slice_riesz_row hα hf hnon hB hF x) (H N hN₁ s hs x).1
  have Hrow (z : Phase) : (∫⁻ w, ENNReal.ofReal |K z w| ∂μ) ≤ ENNReal.ofReal (L*(2*C.toReal)) := by
    let A := ENNReal.ofReal L
    let B := C
    have hB' : ENNReal.ofReal C.toReal = B := ENNReal.ofReal_toReal hC.ne
    have hpt (w : Phase) : ENNReal.ofReal |K z w| ≤
      A * (ENNReal.ofReal ‖rieszKernel 2 (position z-position w)‖ + B) := by
      let y := rieszKernel 2 (position z-position w)
      let e := rieszField 2 f s (position z)
      have h : |K z w| ≤ L*(‖y‖+C.toReal) :=
        (abs_real_inner_le_norm (velocityScore f s z) (y-e)).trans
          (mul_le_mul (hscore z) ((norm_sub_le y e).trans
            (add_le_add le_rfl (hE (position z)))) (norm_nonneg _) hL)
      simpa only [y, ENNReal.ofReal_mul hL, ENNReal.ofReal_add (norm_nonneg _) ENNReal.toReal_nonneg, hB']
        using ENNReal.ofReal_le_ofReal h
    calc
      _ ≤ ∫⁻ w, A * (ENNReal.ofReal ‖rieszKernel 2 (position z-position w)‖ + B) ∂μ :=
        lintegral_mono hpt
      _ = A * ((∫⁻ w, ENNReal.ofReal ‖rieszKernel 2 (position z-position w)‖ ∂μ)+B) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_right _ measurable_const]
        simp [A]
      _ ≤ A*(B+B) := mul_le_mul' le_rfl (add_le_add ((H N hN₁ s hs (position z)).1) le_rfl)
      _ = _ := by
        rw [← hB',← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
          ← ENNReal.ofReal_mul hL,two_mul]
  have hi := (cut_discard_pair_of_row_lintegral (μ := μ) hKm (by positivity) Hrow).1
  have hmS : Measurable (Function.uncurry K ∘ (Prod.swap : Phase × Phase → Phase × Phase)) :=
    hKm.comp measurable_swap
  have hPm : Measurable (Function.uncurry P) :=
    Measurable.add (f := Function.uncurry K) (g := Function.uncurry K ∘ Prod.swap) hKm hmS
  have hPi : Integrable (Function.uncurry P) (μ.prod μ) := hi.add hi.swap
  rw [productLaw_eq_pi]
  exact (cut_discard_pair_first hN₁ hPm hPi).1

end RieszChaos.ProofsB
