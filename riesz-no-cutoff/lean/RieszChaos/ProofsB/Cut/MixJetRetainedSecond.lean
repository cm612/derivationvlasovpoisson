module

public import RieszChaos.ProofsB.Mid.MidRetainedRow
public import RieszChaos.ProofsB.Cut.MixJetShellField

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs MeasureTheory Set
open scoped ENNReal

theorem cut_mix_vol_marginal (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) :
    ∃ M ≥ 0, ∀ N t, t ∈ profileTimeInterval D.T → ∀ x : Pos,
      (∫⁻ v : Pos, ENNReal.ofReal (D.F N t (x,v))) ≤ ENNReal.ofReal M := by
  obtain ⟨A,hA,HA⟩ := cut_mix_density_bracket D hm 8
  let W := fun v : Pos => A*(1+‖v‖^2)^(-(4:ℝ))
  have hW : Integrable W := s2_integrable_vel_majorant.const_mul A
  have hW0 (v : Pos) : 0 ≤ W v := by dsimp [W]; positivity
  refine ⟨∫ v,W v,integral_nonneg hW0,fun N t ht x => ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hW (ae_of_all _ hW0)]
  apply lintegral_mono
  intro v
  apply ENNReal.ofReal_le_ofReal
  apply cut_symbol_decay_velocity (x := x) (v := v) hA
  have h := (HA N t ht (x,v)).2
  rw [Real.rpow_neg (japaneseBracket_pos _).le,Real.rpow_natCast,←div_eq_mul_inv] at h
  simpa only [mul_comm] using (le_div_iff₀ (pow_pos (japaneseBracket_pos (x,v)) 8)).mp h

set_option maxHeartbeats 650000 in
theorem cut_mix_retained_second_row (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {d : ℝ}
    (hd : 0 ≤ d) (hd2 : d<1/2) (hαd : D.α ≤ 2-d) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ s∈profileTimeInterval D.T,∀ c B ν : ℝ,0<c→c ≤ 1→c ≤ B→0<ν→∀ z : Phase,
      ∫ z',‖midAnnulusRaw D.α D.χ c B ν z z'-midAnnulusMean D.α D.χ c B ν (D.F N) s z‖^2 ∂(vlasovMeasure (D.F N) s)
         ≤ C*c^(-1+2*d) := by
  obtain ⟨_,_,Hf⟩ := cut_mix_density_bracket D hm 8
  have hα := D.hα.one_lt
  have hχ := D.hχ
  obtain ⟨M,hM,hMrad⟩ := cut_mix_vol_marginal D hm
  obtain ⟨Cr,hCr,hr⟩ := mid_annulus_real_nonneg d D.α hα hd hd2 hαd
  let C := max M 0*Cr+1
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro N hN s hs c B ν hc hc1 hcB hν z
  let μ := vlasovMeasure (D.F N) s
  haveI : IsProbabilityMeasure μ := D.prob N hN s hs
  let F (z' : Phase) := midAnnulusRaw D.α D.χ c B ν z z'
  let O (z' : Phase) := ind_Kout D.α c (z.1-z'.1)
  have hfm := D.meas N hN s hs
  have hOen : ∫⁻ z',ENNReal.ofReal (‖O z'‖^2) ∂μ ≤ ENNReal.ofReal (C*c^(-1+2*d)) :=
    mid_kout_spatial_explicit D.α d hα hd hd2 hαd (D.F N) s M Cr hfm
      (hMrad N s hs) inferInstance hCr hr c hc hc1 z.1
  have hFm : Measurable F := by
    have H := (mid_annulus_raw_continuous hα hχ hc hcB hν).measurable.comp
      (measurable_const.prodMk measurable_id : Measurable (fun z' : Phase=>(z,z')))
    convert H using 1 <;> rfl
  have hFbd (z' : Phase) : ‖F z'‖ ≤ ‖O z'‖ := mid_retained_norm_le_outer hχ hc hcB hν z z'
  have hF2en : ∫⁻ z',ENNReal.ofReal (‖F z'‖^2) ∂μ ≤ ENNReal.ofReal (C*c^(-1+2*d)) :=
    (lintegral_mono (fun z'=>ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hFbd z') 2))).trans hOen
  let S := Real.sqrt (c^(-(2*D.α)))
  have hDb (z' : Phase) : ‖F z'‖ ≤ S := by
    have hO2 : ‖O z'‖^2 ≤ c^(-(2*D.α)) := by
      unfold O
      rw [indeb_kout_sq D.α c hc]
      split_ifs with H
      · exact Real.rpow_le_rpow_of_nonpos hc H.le (by linarith)
      · positivity
    exact (hFbd z').trans ((Real.sqrt_sq (norm_nonneg (O z'))).symm.le.trans (Real.sqrt_le_sqrt hO2))
  have hFI : Integrable F μ := (integrable_const S).mono' hFm.aestronglyMeasurable (ae_of_all _ hDb)
  have hF2 : Integrable (fun z'=>‖F z'‖^2) μ :=
    (integrable_const (S^2)).mono' (hFm.norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun z'=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hDb z') 2)
  have hraw : ∫ z',‖F z'‖^2 ∂μ ≤ C*c^(-1+2*d) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z'=>sq_nonneg _) hF2.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hF2en
  have hmean : ∫ z',F z' ∂μ=midAnnulusMean D.α D.χ c B ν (D.F N) s z := by
    dsimp [μ,midAnnulusMean]
    unfold vlasovMeasure
    rw [integral_withDensity_eq_integral_toReal_smul hfm.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal ((Hf N s hs _).1)] <;> rfl
  rw [←hmean]
  change (∫ z',‖F z'-(∫ y,F y ∂μ)‖^2 ∂μ) ≤ _
  rw [mid_centered_vector_row F hFI hF2]
  exact (sub_le_self _ (sq_nonneg _)).trans hraw

end RieszChaos.ProofsB
