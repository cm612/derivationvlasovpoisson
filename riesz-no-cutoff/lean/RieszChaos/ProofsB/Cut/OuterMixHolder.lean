module

public import RieszChaos.ProofsB.Cut.OuterMixFourth
public import RieszChaos.ProofsB.Cut.NineSoft

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ENNReal

theorem cut_outer_mix_sharp (D : CutTrial) :
    ∃ M ≥ 0, ∀ N, 1 ≤ N → ∀ s ∈ Icc 0 D.T, ∀ b : ℝ, ∀ i k : Phase,
      ‖ind_kout D.α (D.F N) b s i k‖ ≤ ‖rieszKernel D.α (position k-position i)‖ + M := by
  obtain ⟨M,hM,H⟩ := cut_nine_riesz D
  refine ⟨M,hM,?_⟩
  intro N hn s hs b i k
  have he (x : Pos) : ‖ind_Kout D.α b x‖ ≤ ‖rieszKernel D.α x‖ := by
    unfold ind_Kout ind_Kin
    split <;> simp
  unfold ind_kout
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [show position k-position i = -(position i-position k) by abel,rieszKernel_neg,norm_neg]
    exact he _
  · refine (norm_integral_le_lintegral_norm _).trans ?_
    exact ENNReal.toReal_le_of_le_ofReal hM ((lintegral_mono
      (fun z => ENNReal.ofReal_le_ofReal (he (position i-position z)))).trans (H N hn s hs (position i)))

set_option maxHeartbeats 700000 in
theorem cut_outer_mix_holder (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N)) :
    ∃ C ≥ 0, ∀ N, 1 ≤ N → ∀ s ∈ Icc 0 D.T, ∀ b : ℝ, ∀ k : Phase,
      (∫⁻ i, ENNReal.ofReal (‖velocityScore (D.F N) s i‖ * ‖ind_kout D.α (D.F N) b s i k‖)
        ∂vlasovMeasure (D.F N) s) ≤ ENNReal.ofReal C := by
  obtain ⟨A,hA,HA⟩ := cut_outer_score_fourth D hm ha
  obtain ⟨B,hB,HB⟩ := cut_swc_mix_force_power_row D hm
  obtain ⟨M,hM,H⟩ := cut_outer_mix_sharp D
  refine ⟨A^(1/4:ℝ)*B^(3/4:ℝ)+A^(1/4:ℝ)*(M^(4/3:ℝ))^(3/4:ℝ),by positivity,?_⟩
  intro N hn s hs b k
  have ht := profileTimeInterval_subset hs
  let μ := vlasovMeasure (D.F N) s
  haveI : IsProbabilityMeasure μ := D.prob N hn s ht
  let W := fun i => ‖velocityScore (D.F N) s i‖
  let K := fun i => ‖rieszKernel D.α (position k-position i)‖
  have hw : Measurable W := by
    have h := cut_mix_trial_score_meas D N hn ht
    rw [ha] at h
    exact h.norm
  have hk : Measurable K :=
    ((indd_kernel_meas D.α).comp (measurable_const.sub measurable_fst)).norm
  have hw₀ (i) : 0 ≤ W i := norm_nonneg _
  have hf := cut_swc_holder_product hw hk hw₀ (fun _ => norm_nonneg _) hA hB
    (HA N hn s ht) (HB N hn s hs (position k))
  have hm' : (∫⁻ _i : Phase, ENNReal.ofReal (M^(4/3:ℝ)) ∂μ) ≤ ENNReal.ofReal (M^(4/3:ℝ)) := by simp
  have he := cut_swc_holder_product hw (measurable_const (a:=M)) hw₀ (fun _ => hM)
    hA (by positivity : 0 ≤ M^(4/3:ℝ)) (HA N hn s ht) hm'
  calc
    _ ≤ ∫⁻ i, ENNReal.ofReal (W i*K i) + ENNReal.ofReal (W i*M) ∂μ := by
      refine lintegral_mono fun i => ?_
      dsimp only
      rw [← ENNReal.ofReal_add (mul_nonneg (hw₀ i) (norm_nonneg _)) (mul_nonneg (hw₀ i) hM),
        ← mul_add]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (H N hn s hs b i k) (hw₀ i))
    _ ≤ _ := by
      have hmeas : Measurable (fun i => ENNReal.ofReal (W i*K i)) := (hw.mul hk).ennreal_ofReal
      rw [lintegral_add_left hmeas,ENNReal.ofReal_add (by positivity) (by positivity)]
      exact add_le_add hf he

end RieszChaos.ProofsB
