module

public import RieszChaos.ProofsB.Cut.OuterMixLog
public import RieszChaos.ProofsB.Cut.OuterMixTailBound
public import RieszChaos.ProofsB.Cut.MixSliceData
public import RieszChaos.ProofsB.Cut.SwcMixBasicMoments

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped ENNReal

theorem cut_outer_tail_meas (D : CutTrial) (ha : ∀ N, D.a N = velocityScore (D.F N))
    {N : ℕ} (hn : 1 ≤ N) {s : ℝ} (hs : s ∈ profileTimeInterval D.T) (c : ℝ) :
    Measurable (cut_outer_tail_score c (D.F N) s) := by
  have hsc := cut_mix_trial_score_meas D N hn hs
  rw [ha] at hsc
  exact (measurable_const.div ((D.meas N hn s hs).add measurable_const)).smul hsc

set_option maxHeartbeats 650000 in
theorem cut_outer_tail_square (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N)) :
    ∃ C ≥ 0, ∀ N, 1 ≤ N → ∀ s ∈ profileTimeInterval D.T, ∀ r : ℝ, 0 < r →
      let a := cut_outer_tail_score (r^40) (D.F N) s
      Integrable (fun z => ‖a z‖^2) (vlasovMeasure (D.F N) s) ∧
      (∫ z, ‖a z‖^2 ∂vlasovMeasure (D.F N) s) ≤ C*r^10 := by
  obtain ⟨A,hA,HA⟩ := cut_mix_density_decay D hm 16
  let hf := cut_mix_flat D hm
  obtain ⟨G,hG,hF⟩ := cut_mix_canonical D hm
  obtain ⟨C,hC,HC⟩ := zlg_score D.hα hf hG (show 0 < (1:ℝ)/8 by norm_num) (by norm_num)
  let J := fun z : Phase => (1+‖z‖)^(-(8:ℝ))
  have hJ : Integrable J := integrable_one_add_norm (μ := (volume : Measure Phase)) (r := 8)
    (by simp; norm_num)
  have hnJ : 0 ≤ ∫ z, J z := integral_nonneg fun z => by unfold J; positivity
  refine ⟨C^2*Real.sqrt A*(∫ z, J z),by positivity,?_⟩
  intro N hN s hs r hr a
  have hd : ∀ z, ‖velocityScore (D.F N) s z‖ ≤ C * D.F N s z ^ (-((1:ℝ)/8)) := by
    simpa only [velocityScore,hF N s hs] using (HC (cut_mix_rate N) (cut_mix_rate_mem hN) s hs).1
  obtain ⟨_,_,_,hp,_⟩ := cut_mix_slice_ratios D hm N hN s hs
  have hx : (r^40)^((1:ℝ)/4) = r^10 := by
    rw [← Real.rpow_natCast_mul hr.le]
    norm_num
  have hb (z : Phase) : D.F N s z * ‖a z‖^2 ≤ (C^2 * Real.sqrt A * r^10)*J z := by
    have h := cut_outer_fraction_bound (c := r^40) (hp z) (by positivity)
      (show 0 < 1 + ‖z‖ by positivity) hC (HA N s hs z).2 (hd z)
    rw [hx] at h
    exact h
  have hmeas := (cut_outer_tail_meas D ha hN hs (r^40)).norm.pow_const (2:ℕ)
  have hi : Integrable (fun z => D.F N s z * ‖a z‖^2) := by
    refine (hJ.const_mul (C^2*Real.sqrt A*r^10)).mono'
      ((D.meas N hN s hs).mul hmeas).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hp z).le (sq_nonneg _))]
    exact hb z
  unfold vlasovMeasure
  rw [integrable_withDensity_iff_integrable_smul' (D.meas N hN s hs).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul (D.meas N hN s hs).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hp _).le,smul_eq_mul]
  refine ⟨hi,?_⟩
  refine (integral_mono hi (hJ.const_mul (C^2*Real.sqrt A*r^10)) hb).trans_eq ?_
  rw [integral_const_mul]
  ring

end RieszChaos.ProofsB
