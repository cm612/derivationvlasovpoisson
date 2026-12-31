module

public import RieszChaos.ProofsB.Cut.SubReady
public import RieszChaos.ProofsB.Cut.CoulMixField
public import RieszChaos.ProofsB.Cut.CoulMixtureKernel
public import RieszChaos.ProofsB.Cut.CoulMixtureRows
public import RieszChaos.ProofsB.Cut.CoulMixtureMidpoint
public import RieszChaos.ProofsB.Cut.DiscardOrdinary
public import RieszChaos.ProofsB.Cut.MixCentringDef

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory RieszChaos.Proofs
open scoped InnerProductSpace ENNReal

theorem cut_sub_mixture_bare_row (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ N, 1 ≤ N → ∀ s ∈ Icc 0 D.T, ∀ x : Pos,
      (∫⁻ w, ENNReal.ofReal ‖rieszKernel D.α (x-position w)‖ ∂vlasovMeasure (D.F N) s) ≤ C := by
  obtain ⟨_,ν,_,hν,_,H⟩ := cut_mix_forest_envelope D hm
  let _ := hν
  have hα := D.hα
  have hα2 : D.α ≤ 2 := by linarith [D.hd,row_d_nonneg_of_isSignScaleRow D.hrow]
  let B := ∫⁻ x in Metric.ball (0:Pos) 2, ENNReal.ofReal (‖x‖^(-D.α))
  have hB : B < ⊤ := bk_ball_integral_lt_top hα
  refine ⟨B*ν univ+1,ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top hB
    (measure_lt_top _ _),ENNReal.one_lt_top⟩,?_⟩
  intro N hN s hs x
  let μ := vlasovMeasure (D.F N) s
  let _ : IsProbabilityMeasure μ := D.prob N hN s (profileTimeInterval_subset hs)
  have hμ : μ ≤ volume.prod ν := H N hN s hs
  let q := fun y => ENNReal.ofReal ‖bkKs D.α 1 (x-y)‖
  have hq : Measurable q := (bk_Ks_measurable D.α 1).comp (measurable_const.sub measurable_id)
  have hqB : (∫⁻ w, q (position w) ∂μ) ≤ B*ν univ := by
    refine (cut_coul_spatial_lintegral_le hμ hq).trans (mul_le_mul' ?_ le_rfl)
    calc
      _ ≤ ∫⁻ y, bkBall D.α 1 (x-y) := lintegral_mono fun y => bk_Ks_le_ball hα 1 (x-y)
      _ = ∫⁻ y, bkBall D.α 1 y := lintegral_sub_left_eq_self (μ := volume) _ _
      _ ≤ B := by
        simpa only [ENNReal.ofReal_one,one_mul] using
          (bk_ball_lintegral hα hα2 (by norm_num : (0:ℝ)<1) le_rfl)
  calc
    _ ≤ ∫⁻ w, q (position w)+1 ∂μ := by
      apply lintegral_mono
      intro w
      let y := x-position w
      by_cases hy : ‖y‖ ≤ 1
      · apply le_add_right
        change ENNReal.ofReal ‖rieszKernel D.α y‖ ≤ ENNReal.ofReal ‖bkKs D.α 1 y‖
        simp [bkKs,ite_eq_left hy]
      · apply le_add_left
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal ((pr_norm_riesz_le hα y).trans
          (Real.rpow_le_one_of_one_le_of_nonpos (le_of_not_ge hy) (neg_nonpos.mpr hα.pos.le)))
    _ ≤ _ := by
      have hp : Measurable (fun w : Phase => q (position w)) := hq.comp measurable_fst
      rw [lintegral_add_left hp]
      simpa using add_le_add hqB (le_refl (1:ℝ≥0∞))

noncomputable def cut_sub_slice_pair (f : ℝ → Phase → ℝ) (s : ℝ) (J : Pos → Pos)
    (z w : Phase) : ℝ :=
  ⟪velocityScore f s z,
    J (position z-position w) - ∫ y : Pos, spatialDensity f s y • J (position z-y)⟫_ℝ

set_option maxHeartbeats 400000 in
theorem cut_sub_slice_pair_prod {f : ℝ → Phase → ℝ} {s : ℝ}
    (hf : Measurable (f s)) (hnon : ∀ z, 0 ≤ f s z)
    [IsProbabilityMeasure (vlasovMeasure f s)] {J : Pos → Pos} (hJ : Measurable J)
    {L : ℝ} (hL : 0 ≤ L) (hψ : Measurable (velocityScore f s))
    (hscore : ∀ z, ‖velocityScore f s z‖ ≤ L) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hJi : ∀ x : Pos, Integrable (fun w : Phase => J (x-position w)) (vlasovMeasure f s))
    (hrow : ∀ x : Pos,
       (∫⁻ w, ENNReal.ofReal ‖J (x-position w)‖ ∂vlasovMeasure f s) ≤ C) :
    let p := cut_sub_slice_pair f s J
    Measurable (Function.uncurry p) ∧
      Integrable (Function.uncurry p) ((vlasovMeasure f s).prod (vlasovMeasure f s)) := by
  intro p
  let μ := vlasovMeasure f s
  let E := fun x : Pos => ∫ y : Pos, spatialDensity f s y • J (x-y)
  have hEm : Measurable E := cut_slice_kernel_measurable hf hJ
  have hEb (x : Pos) : ‖E x‖ ≤ C.toReal :=
    cut_coul_mix_field_bound hf hnon hC (hJi x) (hrow x)
  have hpm : Measurable (Function.uncurry p) := by
    have hx : Measurable (fun q : Phase × Phase => position q.1) :=
      measurable_fst.comp measurable_fst
    have hy : Measurable (fun q : Phase × Phase => position q.2) :=
      measurable_fst.comp measurable_snd
    exact (hψ.comp measurable_fst).inner ((hJ.comp (hx.sub hy)).sub (hEm.comp hx))
  have hp (z w : Phase) : ENNReal.ofReal |p z w| ≤
      ENNReal.ofReal L * (ENNReal.ofReal ‖J (position z-position w)‖ + C) := by
    have H : |p z w| ≤ L * (‖J (position z-position w)‖ + C.toReal) := by
      refine (abs_real_inner_le_norm (velocityScore f s z) _).trans ?_
      exact mul_le_mul (hscore z) ((norm_sub_le _ _).trans (add_le_add le_rfl (hEb (position z))))
        (norm_nonneg _) hL
    simpa only [ENNReal.ofReal_mul hL,ENNReal.ofReal_add (norm_nonneg _)
      ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hC] using ENNReal.ofReal_le_ofReal H
  have hP (z : Phase) : (∫⁻ w, ENNReal.ofReal |p z w| ∂μ) ≤ ENNReal.ofReal (L*(2*C.toReal)) := by
    refine (lintegral_mono (hp z)).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_right _ measurable_const]
    simp only [lintegral_const,measure_univ,mul_one]
    refine (mul_le_mul' le_rfl (add_le_add (hrow (position z)) le_rfl)).trans_eq ?_
    rw [two_mul,ENNReal.ofReal_mul hL,ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hC]
  exact ⟨hpm,(cut_discard_pair_of_row_lintegral (μ := μ) hpm
    (show 0 ≤ L*(2*C.toReal) by positivity) hP).1⟩

set_option maxHeartbeats 600000 in
theorem cut_sub_slice_pair_integrable {f : ℝ → Phase → ℝ} {s : ℝ}
    (hf : Measurable (f s)) (hnon : ∀ z, 0 ≤ f s z)
    [IsProbabilityMeasure (vlasovMeasure f s)] {J : Pos → Pos} (hJ : Measurable J)
    {L : ℝ} (hL : 0 ≤ L) (hψ : Measurable (velocityScore f s))
    (hscore : ∀ z, ‖velocityScore f s z‖ ≤ L) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hJi : ∀ x : Pos, Integrable (fun w : Phase => J (x-position w)) (vlasovMeasure f s))
    (hrow : ∀ x : Pos,
       (∫⁻ w, ENNReal.ofReal ‖J (x-position w)‖ ∂vlasovMeasure f s) ≤ C) (N : ℕ) :
    let p := cut_sub_slice_pair f s J
    Integrable (pairKernelAverage (N := N) (fun z w => p z w + p w z)) (productLaw f s N) := by
  intro p
  obtain ⟨hpm,hpi⟩ := cut_sub_slice_pair_prod hf hnon hJ hL hψ hscore hC hJi hrow
  let Q : Phase → Phase → ℝ := fun z w => p z w + p w z
  change Integrable (pairKernelAverage Q) (productLaw f s N)
  have hpm' : Measurable (Function.uncurry p) := hpm
  have hm : Measurable (Function.uncurry Q) :=
    Measurable.add (f := Function.uncurry p) (g := Function.uncurry p ∘ Prod.swap)
      hpm' (hpm'.comp measurable_swap)
  have hpi' : Integrable (Function.uncurry p) ((vlasovMeasure f s).prod (vlasovMeasure f s)) := hpi
  have hi : Integrable (Function.uncurry Q) ((vlasovMeasure f s).prod (vlasovMeasure f s)) := by
    change Integrable (fun z : Phase × Phase => p z.1 z.2 + p z.2 z.1) _
    exact hpi'.add hpi'.swap
  exact cut_sub_pair_average_integrable hm hi N


set_option maxHeartbeats 650000 in
theorem cut_sub_ready_mixture (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (ha₀ : cut_mix_symbol D) (hα₂ : D.α < 2)
    (hc : cut_mix_centring_at D) : cut_sub_ready D := by
  have ha := cut_mix_symbol_score ha₀ hα₂
  obtain ⟨C,hC,Hrow⟩ := cut_sub_mixture_bare_row D hm
  obtain ⟨B,hB,Hdec⟩ := cut_mix_density_bracket D hm 8
  constructor
  · intro N s hs
    by_cases hN : N = 0
    · subst N
      exact ae_of_all _ (fun _ i => Fin.elim0 i)
    · exact cut_coul_ae_collisionFree (D.meas N (by omega) s (profileTimeInterval_subset hs)) N
  · intro N R s hR hs
    by_cases hN : N = 0
    · subst N
      simpa [pairKernelAverage] using
        (integrable_zero (Config 0) ℝ (productLaw (D.F 0) s 0))
    have hN1 : 1 ≤ N := by omega
    let f := D.F N
    let μ := vlasovMeasure f s
    have hs' := profileTimeInterval_subset hs
    let _ : IsProbabilityMeasure μ := D.prob N hN1 s hs'
    have hf := D.meas N hN1 s hs'
    have hnon (z : Phase) : 0 ≤ f s z := (Hdec N s hs' z).1
    have hdec (z : Phase) : f s z ≤ B*japaneseBracket z^(-(8:ℝ)) := (Hdec N s hs' z).2
    obtain ⟨L,hL,hscore,_⟩ := hc N hN1 s hs
    have hψ : Measurable (velocityScore f s) := by
      rw [show velocityScore f s = D.a N s from congrFun (ha N).symm s]
      exact cut_mix_trial_score_meas D N hN1 hs'
    have hBare : Integrable (pairKernelAverage (N := N) (bKernel (linearisedKernel D.α f) s))
        (productLaw f s N) :=
      cut_sub_slice_pair_integrable hf hnon (pr_rieszKernel_measurable D.α) hL hψ hscore hC.ne
        (cut_slice_riesz_row D.hα hf hnon hB hdec) (Hrow N hN1 s hs) N
    let J := regularisedKernel D.α D.χ R
    have hJ : Measurable J := pr_regKernel_measurable D.hχ hR
    have hJi (x : Pos) : Integrable (fun w : Phase => J (x-position w)) μ :=
      (integrable_const (R^(-D.α))).mono'
        (hJ.comp (measurable_const.sub measurable_fst)).aestronglyMeasurable
        (ae_of_all _ fun w => pr_regKernel_bound D.hα D.hχ hR (x-position w))
    have hJr (x : Pos) : (∫⁻ w, ENNReal.ofReal ‖J (x-position w)‖ ∂μ) ≤ ENNReal.ofReal (R^(-D.α)) :=
      (lintegral_mono (fun w => ENNReal.ofReal_le_ofReal (pr_regKernel_bound D.hα D.hχ hR
        (x-position w)))).trans_eq (by simp)
    have hReg : Integrable (pairKernelAverage (N := N) (cut_sub_regular_kernel D N R s))
        (productLaw f s N) :=
      cut_sub_slice_pair_integrable hf hnon hJ hL hψ hscore ENNReal.ofReal_ne_top hJi hJr N
    convert hBare.sub hReg using 1
    funext Z
    unfold pairKernelAverage
    simp only [Pi.sub_apply]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i < j <;> simp [h,f]

end RieszChaos.ProofsB
