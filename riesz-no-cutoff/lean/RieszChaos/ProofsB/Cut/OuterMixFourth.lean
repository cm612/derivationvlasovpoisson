module

public import RieszChaos.ProofsB.Cut.OuterMixTailSquare
public import RieszChaos.ProofsB.Cut.SwcHolder

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ENNReal

theorem cut_outer_score_fourth_bound {u J C A : ℝ} (hu : 0 < u) (hJ : 0 < J)
    (hA : u*J^16 ≤ A) {v : Pos} (hv : ‖v‖ ≤ C*u^(-((1:ℝ)/8))) :
    u * ‖v‖^4 ≤ C^4*Real.sqrt A*J^(-(8:ℝ)) := by
  have hroot : Real.sqrt u ≤ Real.sqrt A * J^(-(8:ℝ)) := by
    have H := Real.sqrt_le_sqrt hA
    rw [Real.sqrt_mul hu.le,show (16:ℕ) = 8*2 by rfl,pow_mul,Real.sqrt_sq (by positivity)] at H
    rw [Real.rpow_neg hJ.le,show (8:ℝ) = ((8:ℕ):ℝ) by norm_num,Real.rpow_natCast,← div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity)).mpr H
  have he : u * (u^(-((1:ℝ)/8)))^4 = Real.sqrt u := by
    rw [mul_comm,← Real.rpow_mul_natCast hu.le,← Real.rpow_add_one hu.ne',Real.sqrt_eq_rpow]
    congr 1
    norm_num
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 4) hu.le).trans ?_
  rw [mul_pow, mul_left_comm,he,mul_assoc]
  exact mul_le_mul_of_nonneg_left hroot (by positivity)

/-- The fourth moment of the physical score is uniform in the mixture
parameter, including where the generating density vanishes. -/
theorem cut_outer_score_fourth (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N)) :
    ∃ C ≥ 0, ∀ N, 1 ≤ N → ∀ s ∈ profileTimeInterval D.T,
      (∫⁻ z, ENNReal.ofReal (‖velocityScore (D.F N) s z‖^4) ∂vlasovMeasure (D.F N) s)
        ≤ ENNReal.ofReal C := by
  obtain ⟨A,hA,HA⟩ := cut_mix_density_decay D hm 16
  let hf := cut_mix_flat D hm
  obtain ⟨G,hG,hF⟩ := cut_mix_canonical D hm
  obtain ⟨C,hC,HC⟩ := zlg_score D.hα hf hG (show 0 < (1:ℝ)/8 by norm_num) (by norm_num)
  let J := fun z : Phase => (1+‖z‖)^(-(8:ℝ))
  have hJ : Integrable J := integrable_one_add_norm (μ := (volume : Measure Phase)) (r := 8)
    (by simp; norm_num)
  have h0 (z : Phase) : 0 ≤ C^4*Real.sqrt A*J z := by unfold J; positivity
  refine ⟨∫ z, C^4*Real.sqrt A*J z,integral_nonneg h0,?_⟩
  intro N hN s hs
  have hd : ∀ z, ‖velocityScore (D.F N) s z‖ ≤ C * D.F N s z ^ (-((1:ℝ)/8)) := by
    simpa only [velocityScore,hF N s hs] using (HC (cut_mix_rate N) (cut_mix_rate_mem hN) s hs).1
  obtain ⟨_,_,_,hp,_⟩ := cut_mix_slice_ratios D hm N hN s hs
  have hsc := cut_mix_trial_score_meas D N hN hs
  rw [ha] at hsc
  unfold vlasovMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ (D.meas N hN s hs).ennreal_ofReal
    (hsc.norm.pow_const (4:ℕ)).ennreal_ofReal]
  refine (lintegral_mono fun z => ?_).trans_eq
    (ofReal_integral_eq_lintegral_ofReal (hJ.const_mul (C^4*Real.sqrt A)) (ae_of_all _ h0)).symm
  dsimp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (hp z).le]
  exact ENNReal.ofReal_le_ofReal (cut_outer_score_fourth_bound (hp z)
    (show 0 < 1 + ‖z‖ by positivity) (HA N s hs z).2 (hd z))

end RieszChaos.ProofsB
