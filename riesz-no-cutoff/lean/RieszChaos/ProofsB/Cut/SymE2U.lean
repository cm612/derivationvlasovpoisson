module

public import RieszChaos.ProofsB.Cut.SymN4Uniform
public import RieszChaos.ProofsB.Mid.MidShiftedResidualActualMeas
public import RieszChaos.ProofsB.Mid.MidShiftedUFacts
public import RieszChaos.ProofsB.Cut.SymShiftEval
public import RieszChaos.ProofsB.Mid.MidTripleNormScale
public import RieszChaos.ProofsB.Mid.MidResidualScalePositive
public import RieszChaos.ProofsB.Mid.MidL1Assembly

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Set Filter MeasureTheory CoulombCutoff
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 730000 in
theorem cut_sym_E2_U_of_rows (D : CutTrial) (R₀ : ℕ → ℝ) (hsy : cut_sym_data D R₀)
    (hfixed : cut_sym_fixed D R₀)
    {K : Set ℝ} {sc : ℝ→MidScales} (hsc : ShellMidScaleData K sc)
    (hdα : ∀ z ∈ K,(sc z).d ≤ 0)
    (hbaseRows : cut_sym_M3_base_rows (K := K) sc D R₀)
    (hprow : ∀ η > (0:ℝ), ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop,
      ∀ z ∈ K, ∀ s ∈ Icc 0 D.T,
        rowNorm (vlasovMeasure D.g s) (cut_sym_p D R₀ N ((sc z).r N) ((sc z).h N) s)
          ≤ ENNReal.ofReal (C*(N:ℝ)^η*(Real.sqrt ((sc z).h N)*((sc z).r N)^(sc z).d))) :
    ∀ η : ℝ, 0 < η → ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ z ∈ K, ∀ s ∈ Icc 0 D.T,
      let V := cut_sym_part D R₀ (N:=N) (sc z) s 2
      Measurable V ∧ (∫⁻ X, ENNReal.ofReal |V X| ∂productLaw D.g s N) ≤
        ENNReal.ofReal (C*(N:ℝ)^η*|midRawResidualScale (sc z) N|) := by
  intro η hη
  obtain ⟨C,hC,HC⟩ := cut_sym_N4_uniform D R₀ hsy hfixed hsc hdα hbaseRows hprow hη
  obtain ⟨Ch,hCh,Hh⟩ := hsc.h_little
  have Hhsmall := eventually_mul_rpow_neg_le hsc.delta_pos hCh zero_lt_one
  refine ⟨C,hC,?_⟩
  filter_upwards [HC,Hh,Hhsmall,hsc.r_le_h,hsc.positive_lengths,shellMidScaleData_eventually_basic hsc,
    eventually_ge_atTop (2:ℕ)] with N hN4 hh hsmall hrh hp hb hN z hz s hs V
  let a := sc z
  obtain ⟨hr,hhpos,_,_,_,heps,_⟩ := hp z hz
  obtain ⟨hB,hc,hL,hν,hcB,hBL,hL1,hν1,hB2⟩ := hb z hz
  have hh1 : a.h N≤1 := (by simpa only [mul_one] using hh z hz : a.h N≤Ch*(N:ℝ)^(-hsc.delta)).trans (by simpa using hsmall)
  have hL' : 0 < a.L N := hL
  have hs' := profileTimeInterval_subset hs
  have hn : 1≤N := by omega
  let μ := vlasovMeasure D.g s
  let _ : IsProbabilityMeasure μ := hsy.base.isProbabilityMeasure_vlasovMeasure hsy.frame hs'
  let _ : IsProbabilityMeasure (productLaw D.g s N) := isProbabilityMeasure_productLaw (hsy.base.isProbabilityMeasure_vlasovMeasure hsy.frame hs')
  let p := cut_sym_p D R₀ N (a.r N) (a.h N) s
  let g := midPrimitiveG p
  let A := n2A 2 D.g D.χ (a.B N) (a.c N) (a.nu N) (a.L N) s D.flow.Φ
  let LU := n2LU 2 D.g D.χ (a.B N) (a.c N) (a.nu N) (a.L N) s D.flow.Φ
  let U (i k : Phase) := (a.L N)⁻¹ • LU i k
  obtain ⟨_,_,hgm,_,⟨P,hP,_,hgb⟩,_,_⟩ := hfixed N (a.r N) (a.h N) s hr hhpos hh1 hs
  have hα : IsRieszExponent (2:ℝ) := ⟨by norm_num,by norm_num⟩
  have hAm : Measurable (Function.uncurry A) :=
    mid_N2_A_measurable hsy.frame hs hL.le hL1 D.hχ hc hB hν
  have hUm : Measurable (Function.uncurry U) :=
    mid_physical_E2_U_measurable hα hsy.base hsy.frame D.hχ
      ⟨hr,hhpos,hh1,hc,hcB,hν,hL,hL1⟩ hs
  obtain ⟨C₀,hC₀,HC₀⟩ := mid_impulse_uniform hα.1 hsy.base hsy.frame D.hχ
  have hbL (i k : Phase) : ‖LU i k‖≤2*a.L N*a.c N^(-(2:ℝ)) := by
    have H := (HC₀ s hs _ hL hL1 _ _ _ hc hcB hν (fun _=>1) measurable_const
      (fun _ _=>by norm_num) i k).1
    simpa only [LU,n2LU,one_smul] using H
  have hUb (i k : Phase) : ‖U i k‖≤2*a.c N^(-(2:ℝ)) := by
    unfold U
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hL')]
    refine (mul_le_mul_of_nonneg_left (hbL i k) (by positivity)).trans_eq ?_
    field_simp [hL'.ne']
  have heV : V=fun X=>((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>
      midShiftedEval N A g (fun i _ k=>U i k) false (X i) (X j) (X k)) := by
    funext X
    exact (cut_sym_E2_U_eval D R₀ a s X).trans (by simp only [midShiftedEval,Bool.false_eq_true,ite_false,sub_zero]; rfl)
  obtain ⟨hVm,hVI,hV2⟩ := heV.symm ▸ mid_shifted_U_fixed (μ:=productLaw D.g s N)
    g A U hgm hAm hUm hP (by positivity : 0≤2*a.c N^(-(2:ℝ))) hgb hUb
  have H := hN4 z hz s hs (fun _=>1) measurable_const (fun _ _=>by norm_num) (Or.inr rfl) 1 ⟨zero_le_one,le_rfl⟩
  have hVscaled : midRawL2 D.g s (fun X=>a.L N*V X)≤C*(N:ℝ)^η*a.L N*midU a N := by
    have e : (fun X=>a.L N*V X)=fun X=>((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>
        g ((X i).1,(X i).2+(1/(N:ℝ))•A (X i) (X k)) (X j) (LU (X i) (X k))) := by
      funext X
      rw [heV]
      simp only [midShiftedEval,Bool.false_eq_true,ite_false,sub_zero,one_div,U,map_smul,smul_eq_mul]
      rw [mid_triple_sum_scale]
      field_simp [hL'.ne'] <;> ring
    rw [e]
    unfold LU n2LU
    simpa only [Function.uncurry_def,one_smul,a] using H
  have hVbound : midRawL2 D.g s V≤C*(N:ℝ)^η*midU a N := by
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

theorem cut_sym_E2_U (D : CutTrial) (R₀ : ℕ → ℝ) (hsy : cut_sym_data D R₀)
    (hfixed : cut_sym_fixed D R₀)
    (hbaseRows : cut_sym_M3_base_rows (K := cut_coul_midpoint_window) expScalesCoulomb D R₀)
    (hprow : ∀ η > (0:ℝ), ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop,
      ∀ z ∈ cut_coul_midpoint_window, ∀ s ∈ Icc 0 D.T,
        rowNorm (vlasovMeasure D.g s)
          (cut_sym_p D R₀ N ((expScalesCoulomb z).r N) ((expScalesCoulomb z).h N) s)
          ≤ ENNReal.ofReal (C*(N:ℝ)^η*
            (Real.sqrt ((expScalesCoulomb z).h N)*((expScalesCoulomb z).r N)^(expScalesCoulomb z).d))) :
    cut_sym_shift_part D R₀ 2 :=
  cut_sym_E2_U_of_rows D R₀ hsy hfixed shellMidScaleDataCoulomb (fun _ _ => le_rfl) hbaseRows hprow

end RieszChaos.ProofsB
