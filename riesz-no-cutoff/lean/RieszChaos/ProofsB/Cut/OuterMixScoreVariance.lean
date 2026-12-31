module

public import RieszChaos.ProofsB.Cut.OuterMixScoreCenter
public import RieszChaos.ProofsB.Cut.OuterMixScorePoint
public import RieszChaos.ProofsB.Cut.MixJetVisit
public import RieszChaos.ProofsB.IndCVar

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory RieszChaos
open scoped ENNReal

set_option maxHeartbeats 730000 in
theorem cut_outer_mix_soft_variance (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N)) (hc : cut_outer_soft_center_at D)
    (hα : D.α ≤ 2) {η : ℝ} (hη : 0 < η) :
    ∃ C ≥ 0, ∀ N ≥ 1, ∀ d : ℝ, d ≤ 2-D.α →
      ∀ a r : ℝ, 0 < a → a ≤ r → r ≤ 2*a → r ≤ 1 → ∀ s ∈ profileTimeInterval D.T,
      let Q := pairKernelAverage (N := N) (bKernel (cut_outer_soft_pair D N a r) s)
      MemLp Q 2 (productLaw (D.F N) s N) ∧
      eLpNorm Q 2 (productLaw (D.F N) s N) ≤ ENNReal.ofReal (C*r^(-η)*r^(-1/2+d)) := by
  obtain ⟨K,hK,HK⟩ := cut_outer_mix_soft_point D hm hα hη
  have hpush (N : ℕ) (hN : 1 ≤ N) (s : ℝ) (hs : s ∈ profileTimeInterval D.T)
      (t : ℝ) (ht : t ∈ profileTimeInterval D.T) := cut_sub_mix_law_transport D hm hN hs ht
  obtain ⟨M,hM,HM⟩ := cut_mix_one_radius D hm hpush
  let C := Real.sqrt (2*(8*M+1))*K
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro N hN d hd a r hA hAR hra hr₁ s hs Q
  let : ContinuousSMul ℝ Pos := inferInstance
  let : ContinuousSMul ℝ Phase := Prod.continuousSMul
  let : ContinuousSMul ℝ (Phase × Phase) := Prod.continuousSMul
  have hr := hA.trans_le hAR
  let μ := vlasovMeasure (D.F N) s
  let _ : IsProbabilityMeasure μ := D.prob N hN s hs
  let q := bKernel (cut_outer_soft_pair D N a r) s
  have hqd := (cut_outer_mix_soft_kernel_regular D hm ha hN hA hAR).2.1 s hs
  have hqc : Continuous (Function.uncurry q) := continuous_iff_continuousAt.2 fun z => (hqd z).continuousAt
  let B := K*r^(-η)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let L := C*r^(-η)*r^(-1/2+d)
  have hL : 0 ≤ L := by dsimp [L,C]; positivity
  have hmass (z : Phase) : (∫⁻ w, ENNReal.ofReal (q z w ^ 2) ∂μ) ≤ ENNReal.ofReal (L^2) := by
    let E := {w : Phase | ‖position z-position w‖ ≤ 2*r}
    have hE : MeasurableSet E := measurableSet_le ((measurable_const.sub measurable_fst).norm) measurable_const
    have hμE : μ E ≤ ENNReal.ofReal (M*(2*r)^3) := by
      have h := HM N hN s hs s hs (position z) (2*r) (by positivity)
      simpa only [μ,E,D.frame.characteristics.identity s hs,norm_sub_rev (position z)] using h
    let A := 2*(B*r^(-D.α))^2
    let J := 2*(B*r^(3-D.α))^2
    have hA₀ : 0 ≤ A := by dsimp [A]; positivity
    have hJ : 0 ≤ J := by dsimp [J]; positivity
    have hpt (w : Phase) : ENNReal.ofReal (q z w^2) ≤ E.indicator (fun _ => ENNReal.ofReal A) w + ENNReal.ofReal J := by
      have H : ‖q z w‖ ≤ B*r^(-D.α)*(if w ∈ E then 1 else 0)+B*r^(3-D.α) := (HK N hN a r hA hAR hra hr₁ s hs z w).1
      by_cases hw : w ∈ E
      · rw [if_pos hw,mul_one,Real.norm_eq_abs] at H
        rw [Set.indicator_of_mem hw,← ENNReal.ofReal_add hA₀ hJ]
        apply ENNReal.ofReal_le_ofReal
        have H₂ := pow_le_pow_left₀ (abs_nonneg _) H 2
        rw [sq_abs] at H₂
        dsimp [A,J]
        nlinarith only [H₂,sq_nonneg (B*r^(-D.α)-B*r^(3-D.α))]
      · rw [if_neg hw,mul_zero,zero_add,Real.norm_eq_abs] at H
        rw [Set.indicator_of_notMem hw,zero_add]
        apply ENNReal.ofReal_le_ofReal
        have H₂ := pow_le_pow_left₀ (abs_nonneg _) H 2
        rw [sq_abs] at H₂
        dsimp [J]
        nlinarith only [H₂,sq_nonneg (B*r^(3-D.α))]
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_right _ measurable_const,lintegral_indicator_const hE,lintegral_const,measure_univ,mul_one]
    refine (add_le_add (mul_le_mul' le_rfl hμE) le_rfl).trans ?_
    rw [← ENNReal.ofReal_mul hA₀,← ENNReal.ofReal_add (by positivity) hJ]
    apply ENNReal.ofReal_le_ofReal
    have hpow : (r^(-D.α))^2*r^(3:ℕ) = r^(3-2*D.α) := by
      rw [← Real.rpow_natCast (r^(-D.α)) 2,← Real.rpow_mul hr.le,
        ← Real.rpow_natCast r 3,← Real.rpow_add hr]
      congr 1
      push_cast
      ring
    have hpow' : (r^(3-D.α))^2 ≤ r^(3-2*D.α) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hr.le]
      exact Real.rpow_le_rpow_of_exponent_ge hr hr₁ (by push_cast; linarith)
    have hpowL : (r^(-1/2+d))^2 = r^(-1+2*d) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hr.le]
      congr 1
      push_cast
      ring
    have hLe : L^2 = (2*(8*M+1))*B^2*r^(-1+2*d) := by
      dsimp [L,C,B]
      rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity),hpowL]
      ring
    rw [hLe]
    calc
      _ = 16*M*B^2*((r^(-D.α))^2*r^(3:ℕ))+2*B^2*(r^(3-D.α))^2 := by dsimp [A,J]; ring
      _ ≤ 16*M*B^2*r^(3-2*D.α)+2*B^2*r^(3-2*D.α) := by
        rw [hpow]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow' (by positivity))
      _ = (2*(8*M+1))*B^2*r^(3-2*D.α) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr hr₁ (by linarith)) (by positivity)
  have hqm : Measurable (fun p : Phase × Phase => q p.1 p.2) := hqc.measurable
  have hsq : (∫⁻ p : Phase × Phase, ENNReal.ofReal (q p.1 p.2^2) ∂(μ.prod μ)) ≤ ENNReal.ofReal (L^2) := by
    rw [lintegral_prod _ (hqm.pow_const 2).ennreal_ofReal.aemeasurable]
    exact (lintegral_mono hmass).trans_eq (by simp)
  have hI : Integrable (fun p : Phase × Phase => q p.1 p.2^2) (μ.prod μ) := by
    refine ⟨(hqm.pow_const 2).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)]
    exact hsq.trans_lt ENNReal.ofReal_lt_top
  have hcenter := hc N hN a r hA hAR s hs
  exact ⟨indc_pairAvg_memLp (N := N) μ q hqm hI,
    indc_pairAvg_L2 (N := N) μ q hqm hI hcenter.2 hcenter.1 hL hsq⟩

end RieszChaos.ProofsB
