module

public import RieszChaos.ProofsB.Cut.MixJetBareAll
public import RieszChaos.ProofsB.Cut.MixJetRetainedFirst
public import RieszChaos.ProofsB.Cut.SubMixtureAnnulus
public import RieszChaos.ProofsB.Cut.NineSlice
public import RieszChaos.ProofsB.Cut.MixSliceData

@[expose] public section
namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.N2 MeasureTheory Set
open scoped ENNReal Interval

set_option maxHeartbeats 650000 in
theorem cut_mix_mean_rows (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) :
    ∃ M ≥ 0, ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval D.T, ∀ c B ν : ℝ,
      0 < c → c ≤ B → 0 < ν → ∀ z : Phase,
      Integrable (fun q => D.F N t q*‖midAnnulusRaw D.α D.χ c B ν z q‖) volume ∧
        (∫ q,D.F N t q*‖midAnnulusRaw D.α D.χ c B ν z q‖) ≤ M := by
  obtain ⟨Q,hQ,HQ⟩ := cut_mix_bare_row_all D hm
  refine ⟨Q.toReal,ENNReal.toReal_nonneg,?_⟩
  intro N hN t ht c B ν hc hcB hν z
  obtain ⟨_,_,_,hpos,_⟩ := cut_mix_slice_ratios D hm N hN t ht
  let μ := vlasovMeasure (D.F N) t
  let _ : IsProbabilityMeasure μ := D.prob N hN t ht
  let R (q : Phase) := ‖midAnnulusRaw D.α D.χ c B ν z q‖
  have hR (q : Phase) : R q ≤ ‖rieszKernel D.α (position z-position q)‖ := by
    change ‖cutFactor D.χ B c ν (z.1-q.1) (z.2-q.2) • rieszKernel D.α (z.1-q.1)‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (cutFactor_abs_le_one D.hχ (hc.trans_le hcB) hc hν hcB _ _)
  have hRm : Measurable R :=
    ((mid_annulus_raw_continuous D.hα.one_lt D.hχ hc hcB hν).measurable.comp
      (show Measurable (fun q : Phase => (z,q)) from measurable_const.prodMk measurable_id)).norm
  have hI : Integrable R μ :=
    ⟨hRm.aestronglyMeasurable,show (∫⁻ q,‖R q‖ₑ ∂μ) < ⊤ from by
      have he (q : Phase) : ‖R q‖ₑ = ENNReal.ofReal (R q) := by
        rw [Real.eNorm_eq_ofReal_abs,abs_of_nonneg (show 0 ≤ R q from norm_nonneg _)]
      simp_rw [he]
      exact ((lintegral_mono (fun q => ENNReal.ofReal_le_ofReal (hR q))).trans
        (HQ N hN t ht (position z))).trans_lt hQ⟩
  have hRows : (∫ q,R q ∂μ) ≤ Q.toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => norm_nonneg _) hI.aestronglyMeasurable]
    exact ENNReal.toReal_mono hQ.ne
      ((lintegral_mono (fun q => ENNReal.ofReal_le_ofReal (hR q))).trans (HQ N hN t ht (position z)))
  have hf := (D.meas N hN t ht).ennreal_ofReal
  have htr : (fun q => (ENNReal.ofReal (D.F N t q)).toReal • R q) =
      fun q => D.F N t q * R q := by
    funext q
    rw [ENNReal.toReal_ofReal (hpos q).le,smul_eq_mul]
  have hreal : Integrable (fun q => D.F N t q*R q) := by
    dsimp [μ] at hI
    unfold vlasovMeasure at hI
    exact htr ▸ (integrable_withDensity_iff_integrable_smul' hf
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hI
  refine ⟨hreal,?_⟩
  dsimp [μ] at hRows
  unfold vlasovMeasure at hRows
  rw [integral_withDensity_eq_integral_toReal_smul hf
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) R,htr] at hRows
  exact hRows

set_option maxHeartbeats 650000 in
theorem cut_mix_mean_interval (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    {N : ℕ} (hN : 1 ≤ N) {s L c B ν : ℝ}
    (hs : s ∈ Icc 0 D.T) (hL : 0 ≤ L) (hL1 : L ≤ 1) (hc : 0 < c) (hcB : c ≤ B) (hν : 0 < ν)
    {w : ℝ → ℝ} (hw : Continuous w) (z : Phase) :
    IntervalIntegrable (fun u => w u • midAnnulusMean D.α D.χ c B ν (D.F N) (s+u)
      (D.flow.Φ (s+u) s z)) volume 0 L := by
  have hC := (cut_sub_mix_annulus_mean_reg D hm hN hc hcB hν).1
  have hΦ := continuous_flow_clamped D.frame hs hL hL1
  have hΦ' := hΦ.comp (continuous_id.prodMk continuous_const : Continuous (fun u : ℝ => (u,z)))
  have ht : Continuous (fun u : ℝ => s+clamp01 L u) := continuous_const.add (continuous_clamp01 L)
  have H := (hw.smul (hC.comp (ht.prodMk hΦ'))).continuousOn.intervalIntegrable_of_Icc (μ := volume) hL
  refine H.congr ?_
  intro u hu
  have hu' : u ∈ Icc 0 L := by simpa only [uIcc_of_le hL] using uIoc_subset_uIcc hu
  have ht' : s+u ∈ profileTimeInterval D.T := ⟨add_nonneg hs.1 hu'.1,add_le_add hs.2 (hu'.2.trans hL1)⟩
  have hc' : clamp01 L u = u := by unfold clamp01; rw [min_eq_left hu'.2,max_eq_right hu'.1]
  change w u • midAnnulusMean D.α D.χ c B ν (D.F N) (micClamp D.T (s+clamp01 L u))
    (D.flow.Φ (s+clamp01 L u) s z) = _
  rw [hc',micClamp_of_mem ht']

end RieszChaos.ProofsB
