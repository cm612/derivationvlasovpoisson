module

public import RieszChaos.ProofsB.Cut.PathH0tMoment
public import RieszChaos.ProofsB.Cut.SwcMixCrudeMoment
public import RieszChaos.ProofsB.Cut.CoulMixtureBare

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory Filter
open scoped ENNReal

/-- The transported mixture law has polynomial mark moments of every
fixed order. -/
theorem cut_path_mix_mark_integrable (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {N : ℕ} (hN : 1 ≤ N)
    {s : ℝ} (hs : s ∈ profileTimeInterval D.T) (k : ℕ) :
    Integrable (fun z : Phase => japaneseBracket z^k) (vlasovMeasure (D.F N) s) := by
  obtain ⟨C,hC,HC⟩ := cut_mix_density_bracket D hm (k+8)
  have hc : Continuous (fun z : Phase => japaneseBracket z) := by
    unfold japaneseBracket phaseNormSq
    fun_prop
  have hf := D.meas N hN s hs
  have hn (z) := (HC N s hs z).1
  have hv : Integrable (fun z : Phase => C * japaneseBracket z ^ (-(8:ℝ))) :=
    (RieszChaos.Proofs.pr_jb_rpow_integrable (r := 8) (by norm_num)).const_mul C
  unfold vlasovMeasure
  rw [integrable_withDensity_iff_integrable_smul' hf.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hn _)]
  refine hv.mono' (hf.smul (hc.measurable.pow_const _)).aestronglyMeasurable ?_
  filter_upwards with z
  have hJ := japaneseBracket_pos z
  rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (hn z) (pow_nonneg hJ.le _))]
  refine (mul_le_mul_of_nonneg_right (HC N s hs z).2 (pow_nonneg hJ.le _)).trans_eq ?_
  rw [← Real.rpow_natCast, mul_assoc,← Real.rpow_add hJ]
  congr 2
  push_cast
  ring

/-- Polynomial configurations times the Newton norm are integrable
under the mixture law. -/
theorem cut_path_h0t_mark_newton_mixture (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {N : ℕ} (hN : 1 ≤ N)
    (s : ℝ) (hs : s ∈ Icc 0 D.T) (k : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    Integrable (fun Z : Config N => (C * ∑ l, japaneseBracket (Z l)^k) *
      (1 + ‖RieszChaos.rieszParticleField D.α Z‖)) (productLaw (D.F N) s N) := by
  have ht := profileTimeInterval_subset hs
  let μ := vlasovMeasure (D.F N) s
  let : IsProbabilityMeasure μ := D.prob N hN s ht
  apply cut_path_h0t_mark_newton D.α k hC
  · intro l
    have h := cut_path_mix_mark_integrable D hm hN ht (k*4)
    have hmap : MeasurePreserving (fun Z : Config N => Z l)
        (productLaw (D.F N) s N) μ := by
      change MeasurePreserving (fun Z : Config N => Z l) (Measure.pi (fun _ : Fin N => μ)) μ
      exact measurePreserving_eval _ _
    have hi := hmap.integrable_comp_of_integrable h
    let X := fun Z : Config N => (japaneseBracket (Z l)^k)^4
    have hX : Integrable X (productLaw (D.F N) s N) := by
      simpa only [X,Function.comp_def,pow_mul] using hi
    have hn (Z : Config N) : 0 ≤ X Z := pow_nonneg (pow_nonneg (japaneseBracket_pos _).le _) _
    exact ⟨∫ Z, X Z ∂productLaw (D.F N) s N,integral_nonneg hn,
      (ofReal_integral_eq_lintegral_ofReal hX (ae_of_all _ hn)).symm.le⟩
  · obtain ⟨M,P,hM,HM⟩ := cut_swc_mix_crude_moment D hm
    exact ⟨M*(N:ℝ)^P,by positivity,(HM N hN s hs).1⟩

end RieszChaos.ProofsB
