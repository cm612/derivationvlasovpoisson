module

public import RieszChaos.ProofsB.Mid.MidIndependentFiveIdentity
public import RieszChaos.ProofsB.Cut.MixE2Eval
public import RieszChaos.ProofsB.Cut.MixSymbolKernel
public import RieszChaos.ProofsB.Cut.MixJetN4Uniform
public import RieszChaos.ProofsB.Cut.MixShiftPart
public import RieszChaos.ProofsB.Mid.MidShiftedUFacts
public import RieszChaos.ProofsB.Mid.MidE2SmallEval
public import RieszChaos.ProofsB.Mid.MidTripleNormScale
public import RieszChaos.ProofsB.Mid.MidResidualScalePositive
public import RieszChaos.ProofsB.Mid.MidL1Assembly

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Set Filter MeasureTheory
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 730000 in
theorem cut_mix_E2_U (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : cut_mix_symbol D) (hα2 : D.α≤2)
    {K : Set ℝ} {sc : ℝ→MidScales} (hsc : ShellMidScaleData K sc)
    (hdα : ∀ z∈K,(sc z).d≤2-D.α) : cut_mix_shift_part D K sc 2 := by
  intro η hη
  obtain ⟨C,hC,HC⟩ := cut_mix_N4_uniform D hm ha hα2 hsc hdα hη
  obtain ⟨_,_,HGm⟩ := (cut_mix_canonical_marked_rows D hsc hm ha hα2 hdα).2.1 false η hη
  obtain ⟨Ch,hCh,Hh⟩ := hsc.h_little
  have Hhsmall := eventually_mul_rpow_neg_le hsc.delta_pos hCh zero_lt_one
  refine ⟨C,hC,?_⟩
  filter_upwards [HC,HGm,Hh,Hhsmall,hsc.r_le_h,hsc.positive_lengths,shellMidScaleData_eventually_basic hsc,
    eventually_ge_atTop (2:ℕ)] with N hN4 hgm hh hsmall hrh hp hb hN z hz s hs V
  let a := sc z
  obtain ⟨hr,hhpos,_,_,_,heps,_⟩ := hp z hz
  obtain ⟨hB,hc,hL,hν,hcB,hBL,hL1,hν1,hB2⟩ := hb z hz
  have hh1 : a.h N≤1 := (by simpa only [mul_one] using hh z hz : a.h N≤Ch*(N:ℝ)^(-hsc.delta)).trans (by simpa using hsmall)
  have hL' : 0 < a.L N := hL
  have hs' := profileTimeInterval_subset hs
  have hn : 1≤N := by omega
  let μ := vlasovMeasure (D.F N) s
  let _ : IsProbabilityMeasure μ := D.prob N hn s hs'
  let _ : IsProbabilityMeasure (productLaw (D.F N) s N) := isProbabilityMeasure_productLaw (D.prob N hn s hs')
  let p := cut_mix_p D (a.h N) (a.r N) N s
  let g := midPrimitiveG p
  let A := n2A D.α (D.F N) D.χ (a.B N) (a.c N) (a.nu N) (a.L N) s D.flow.Φ
  let LU := n2LU D.α (D.F N) D.χ (a.B N) (a.c N) (a.nu N) (a.L N) s D.flow.Φ
  let U (i k : Phase) := (a.L N)⁻¹ • LU i k
  obtain ⟨_,_,hgm,P,hP,_,hgb,_⟩ := cut_mix_primitive_fixed D hm ha hN hr (hrh z hz) hh1 hs (hgm z hz s hs).1
  have hAm : Measurable (Function.uncurry A) := by
    have H := cut_mix_impulse_measurable D (N:=N) hs hL.le hL1 hc hcB hν
      (w:=fun u=>1-u/a.L N) (continuous_const.sub (continuous_id.div_const _)).measurable
    exact H
  have hLUm : Measurable (Function.uncurry LU) := by
    have H := cut_mix_impulse_measurable D (N:=N) hs hL.le hL1 hc hcB hν (w:=fun _=>1) measurable_const
    change Measurable (fun q : Phase×Phase=>LU q.1 q.2)
    unfold LU n2LU
    simpa only [Function.uncurry_def,one_smul,a] using H
  have hUm : Measurable (Function.uncurry U) := (measurable_const (a:=(a.L N)⁻¹)).smul hLUm
  have hbL (i k : Phase) : ‖LU i k‖≤2*a.L N*a.c N^(-D.α) := by
    unfold LU n2LU
    have H := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun u=>centredKernel D.α (D.F N) D.χ (a.B N) (a.c N) (a.nu N) D.flow.Φ (s+u) s i k)
      (C := 2*a.c N^(-D.α)) (a := 0) (b := a.L N)
    refine (H ?_).trans_eq (by rw [sub_zero,abs_of_pos hL]; ring)
    intro u hu
    let R := rawKernel D.α D.χ (a.B N) (a.c N) (a.nu N) D.flow.Φ (s+u) s
    have hR := norm_rawKernel_le_cpow D.hα.pos D.hχ hB hc hν hcB D.flow.Φ (s+u) s
    have hm' : ‖∫ y,R i y ∂μ‖ ≤ a.c N^(-D.α) :=
      (norm_integral_le_integral_norm _).trans (by
        simpa using integral_mono_of_nonneg (μ:=μ) (ae_of_all _ fun _=>norm_nonneg _)
          (integrable_const _) (ae_of_all _ (hR i)))
    exact (norm_sub_le _ _).trans ((add_le_add (hR i k) hm').trans_eq (by ring))
  have hUb (i k : Phase) : ‖U i k‖≤2*a.c N^(-D.α) := by
    unfold U
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hL')]
    refine (mul_le_mul_of_nonneg_left (hbL i k) (by positivity)).trans_eq ?_
    field_simp [hL'.ne']
  have heV : V=fun X=>((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>
      midShiftedEval N A g (fun i _ k=>U i k) false (X i) (X j) (X k)) := by
    funext X
    exact (cut_mix_E2_U_eval D a s X).trans (by simp only [midShiftedEval,Bool.false_eq_true,if_false,sub_zero,one_div]; rfl)
  obtain ⟨hVm,hVI,hV2⟩ := heV.symm ▸ mid_shifted_U_fixed (μ:=productLaw (D.F N) s N)
    g A U hgm hAm hUm hP (by positivity : 0≤2*a.c N^(-D.α)) hgb hUb
  have H := hN4 z hz s hs (fun _=>1) measurable_const (fun _ _=>by norm_num) 1 ⟨zero_le_one,le_rfl⟩
  have hVscaled : midRawL2 (D.F N) s (fun X=>a.L N*V X)≤C*(N:ℝ)^η*a.L N*midU a N := by
    have e : (fun X=>a.L N*V X)=fun X=>((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>
        g ((X i).1,(X i).2+(1/(N:ℝ))•A (X i) (X k)) (X j) (LU (X i) (X k))) := by
      funext X
      rw [heV]
      simp only [midShiftedEval,Bool.false_eq_true,if_false,sub_zero,one_div,U,map_smul,smul_eq_mul]
      rw [mid_triple_sum_scale]
      field_simp [hL'.ne'] <;> ring
    rw [e]
    unfold LU n2LU
    simpa only [Function.uncurry_def,one_smul,a] using H
  have hVbound : midRawL2 (D.F N) s V≤C*(N:ℝ)^η*midU a N := by
    unfold midRawL2 at hVscaled ⊢
    simp only [mul_pow,integral_const_mul,Real.sqrt_mul (sq_nonneg (a.L N))] at hVscaled
    rw [Real.sqrt_sq hL'.le] at hVscaled
    exact (le_of_mul_le_mul_left
      (hVscaled.trans_eq (by ring : C*(N:ℝ)^η*a.L N*midU a N=(a.L N)*(C*(N:ℝ)^η*midU a N))) hL)
  have H₁ := (mid_real_L1_le_L2 V hVm.aestronglyMeasurable hV2).2
  have hResidual := mid_residual_scale_positive a N hr hhpos hc hB hL heps hν
  refine ⟨hVm,?_⟩
  rw [←ofReal_integral_eq_lintegral_ofReal hVI.abs (ae_of_all _ fun _=>abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal
    (H₁.trans (hVbound.trans (mul_le_mul_of_nonneg_left (hResidual.2.trans (le_abs_self _)) (by positivity))))

end RieszChaos.ProofsB
