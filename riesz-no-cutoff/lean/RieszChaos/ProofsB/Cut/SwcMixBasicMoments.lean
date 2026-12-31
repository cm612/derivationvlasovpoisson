module

public import RieszChaos.ProofsB.Cut.SwcMixForceMoment
public import RieszChaos.ProofsB.IndDbPi

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory Filter RieszChaos.Proofs
open scoped ENNReal

theorem cut_swc_mix_velocity_moment (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) :
    ∃ C ≥ 0, ∀ N, 1 ≤ N → ∀ s ∈ Icc 0 D.T,
      (∫⁻ z : Phase, ENNReal.ofReal ((1+‖velocity z‖)^2) ∂vlasovMeasure (D.F N) s) ≤ ENNReal.ofReal C := by
  obtain ⟨B,hB,H⟩ := cut_mix_density_decay D hm 10
  let K := fun z : Phase => (1+‖z‖)^(-(8:ℝ))
  have hK : Integrable K := integrable_one_add_norm (μ := (volume : Measure Phase)) (r := 8) (by simp; norm_num)
  have hK₀ (z : Phase) : 0 ≤ K z := by unfold K; positivity
  refine ⟨∫ z, B*K z,integral_nonneg (fun z => mul_nonneg hB (hK₀ z)),?_⟩
  intro N hN s hs
  let G := fun z : Phase => (1+‖velocity z‖)^2
  have hG : Measurable G := (measurable_const.add measurable_snd.norm).pow_const _
  have ht := profileTimeInterval_subset hs
  have hf := D.meas N hN s ht
  unfold vlasovMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ hf.ennreal_ofReal hG.ennreal_ofReal]
  refine (lintegral_mono fun z => ?_).trans_eq
    (ofReal_integral_eq_lintegral_ofReal (hK.const_mul B) (ae_of_all _ fun z => mul_nonneg hB (hK₀ z))).symm
  have ⟨hF,hBz⟩ := H N s ht z
  change ENNReal.ofReal (D.F N s z) * ENNReal.ofReal (G z) ≤ ENNReal.ofReal (B*K z)
  rw [← ENNReal.ofReal_mul hF]
  apply ENNReal.ofReal_le_ofReal
  have hbase : 0 < 1+‖z‖ := by positivity
  have hD : D.F N s z * G z * (1+‖z‖)^8 ≤ B := calc
    _ ≤ D.F N s z*(1+‖z‖)^2*(1+‖z‖)^8 := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hF) (by positivity)
      exact pow_le_pow_left₀ (show 0 ≤ 1+‖velocity z‖ by positivity) (add_le_add_right (norm_snd_le z) 1) 2
    _ = D.F N s z*(1+‖z‖)^10 := by ring
    _ ≤ _ := hBz
  unfold K
  rw [show (-8:ℝ) = -((8:ℕ):ℝ) by norm_num,Real.rpow_neg hbase.le,Real.rpow_natCast,← div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos hbase _)).2 hD

theorem cut_swc_mix_force_power_row (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) :
    ∃ C ≥ 0, ∀ N, 1 ≤ N → ∀ s ∈ Icc 0 D.T, ∀ x : Pos,
      (∫⁻ z : Phase, ENNReal.ofReal (‖rieszKernel D.α (x-position z)‖^(4/3:ℝ))
        ∂vlasovMeasure (D.F N) s) ≤ ENNReal.ofReal C := by
  let a := D.α*(4/3:ℝ)
  have hα2 : D.α ≤ 2 := by linarith [D.hd,S11.predictionRow_d_nonneg D.hrow]
  obtain ⟨B,hB,HB⟩ := inddb_ball_bound (α := a) (by unfold a; linarith)
  obtain ⟨_,ν,_,hν,_,H⟩ := cut_mix_forest_envelope D hm
  let _ := hν
  have hνf : ν univ ≠ ⊤ := measure_ne_top _ _
  refine ⟨B*(ν univ).toReal+1,by positivity,?_⟩
  intro N hN s hs x
  let μ := vlasovMeasure (D.F N) s
  let _ := D.prob N hN s (profileTimeInterval_subset hs)
  let b := fun y : Pos => ENNReal.ofReal
    ((Metric.closedBall (0:Pos) 1).indicator (fun u : Pos => ‖u‖^(-a)) y)
  let q := fun y : Pos => b (x-y)
  have hb : Measurable b :=
    ENNReal.measurable_ofReal.comp ((indb_kernel_norm_measurable a).indicator measurableSet_closedBall)
  have hq : Measurable q := hb.comp (measurable_const.sub measurable_id)
  have hqB : (∫⁻ y, q y) ≤ ENNReal.ofReal B := calc
    _ = ∫⁻ y, b y := lintegral_sub_left_eq_self (μ := volume) b x
    _ ≤ _ := by simpa only [b,Real.one_rpow,mul_one] using HB 1 zero_lt_one
  have hR : (∫⁻ z : Phase, q (position z) ∂μ) ≤ ENNReal.ofReal B*ν univ :=
    (cut_coul_spatial_lintegral_le (H N hN s hs) hq).trans (mul_le_mul' hqB le_rfl)
  calc
    _ ≤ ∫⁻ z : Phase, q (position z)+1 ∂μ := by
      apply lintegral_mono
      intro z
      let y := x-position z
      have hpow : ‖rieszKernel D.α y‖^(4/3:ℝ) ≤ ‖y‖^(-a) := by
        refine (Real.rpow_le_rpow (norm_nonneg _) (pr_norm_riesz_le D.hα y) (by norm_num)).trans_eq ?_
        rw [← Real.rpow_mul (norm_nonneg _)]
        congr 1
        unfold a
        ring
      by_cases hy : ‖y‖ ≤ 1
      · apply le_add_right
        change _ ≤ b y
        unfold b
        rw [indicator_of_mem (show y ∈ Metric.closedBall (0:Pos) 1 by
          simpa only [Metric.mem_closedBall,dist_zero_right] using hy)]
        exact ENNReal.ofReal_le_ofReal hpow
      · apply le_add_left
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (hpow.trans
          (Real.rpow_le_one_of_one_le_of_nonpos (le_of_not_ge hy) (by dsimp [a]; linarith [D.hα.1])))
    _ ≤ ENNReal.ofReal B*ν univ+1 := by
      have hp : Measurable (fun z : Phase => q (position z)) := hq.comp measurable_fst
      rw [lintegral_add_left hp,lintegral_const,measure_univ,mul_one]
      exact add_le_add hR le_rfl
    _ = _ := by
      rw [ENNReal.ofReal_add (by positivity) zero_le_one,ENNReal.ofReal_one,
        ENNReal.ofReal_mul hB,ENNReal.ofReal_toReal hνf]

theorem cut_swc_mix_force_power_pair (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) :
    ∃ C ≥ 0, ∀ N, 1 ≤ N → ∀ s ∈ Icc 0 D.T, ∀ i j : Fin N, i ≠ j →
      (∫⁻ Z : Config N, ENNReal.ofReal (‖rieszKernel D.α (position (Z i)-position (Z j))‖^(4/3:ℝ))
        ∂productLaw (D.F N) s N) ≤ ENNReal.ofReal C := by
  obtain ⟨C,hC,H⟩ := cut_swc_mix_force_power_row D hm
  refine ⟨C,hC,?_⟩
  intro N hN s hs i j hij
  let _ := D.prob N hN s (profileTimeInterval_subset hs)
  let q : Phase × Phase → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (‖rieszKernel D.α (position p.1-position p.2)‖^(4/3:ℝ))
  have hq : Measurable q := ((pr_rieszKernel_measurable _).comp
    ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd))).norm.pow_const
      _ |>.ennreal_ofReal
  change (∫⁻ Z : Config N, q (Z i,Z j) ∂productLaw (D.F N) s N) ≤ _
  rw [inddb_pair_lintegral hij (fun x y => q (x,y)) hq]
  refine (lintegral_mono (fun z => H N hN s hs (position z))).trans_eq ?_
  rw [lintegral_const,measure_univ,mul_one]

end RieszChaos.ProofsB
