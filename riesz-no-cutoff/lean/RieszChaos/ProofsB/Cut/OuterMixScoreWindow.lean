module

public import RieszChaos.ProofsB.Cut.OuterMixSoftWindow
public import RieszChaos.ProofsB.Cut.OuterMixScoreMoment
public import RieszChaos.ProofsB.Cut.OuterMixScoreVariance
public import RieszChaos.ProofsB.Cut.OuterMixScoreClip
public import RieszChaos.ProofsB.Cut.OuterMixScorePower
public import RieszChaos.ProofsB.MicTruncLambda

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 775000 in
theorem cut_outer_mix_soft_window_of_ssc (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N))
    (hα : D.α ≤ maxSubcriticalAlpha) (hc : cut_outer_soft_center_at D)
    (hT : cut_outer_mix_target D)
    (hSSCbuild : ∀ N ≥ 1, ∀ a r h C : ℝ, 0 < a → a ≤ r → 0 < h → 0 ≤ C →
      (∀ t ∈ profileTimeInterval D.T, ∀ z w, |bKernel (cut_outer_soft_pair D N a r) t z w| ≤ C) →
      SmoothSymmetricCorrection D.T (D.S N)
        (mshPClamp D.T h (bKernel (cut_outer_soft_pair D N a r)) D.flow.Φ)) :
    cut_outer_soft_window D := by
  have hα₂ : D.α ≤ 2 := hα.trans (by norm_num [maxSubcriticalAlpha])
  have had : (73:ℝ)/1000 ≤ 2-D.α := by unfold maxSubcriticalAlpha at hα; linarith
  have hd : 0 ≤ (73:ℝ)/1000 := by norm_num
  have hd' : (73:ℝ)/1000 < 1/2 := by norm_num
  obtain ⟨H₁,hH₁,hH₁',CT,hCT,HT⟩ := hT
  obtain ⟨H₂,hH₂,hH₂',CM,hCM,HM⟩ :=
    cut_outer_mix_soft_moment D hm ha hc hα₂ (by norm_num : 0 < (1:ℝ)/5000) 30 (by omega)
  obtain ⟨CB,hCB,HB⟩ :=
    cut_outer_mix_soft_variance D hm ha hc hα₂ (by norm_num : 0 < (1:ℝ)/5000)
  let H := min H₁ H₂
  have hH : 0 < H := lt_min hH₁ hH₂
  have hξ : 0 < midSubXi := by norm_num [midSubXi]
  have hξ₁ : midSubXi ≤ 1 := by norm_num [midSubXi]
  let R := min 1 (H^(1/midSubXi))
  have hR : 0 < R := lt_min one_pos (Real.rpow_pos_of_pos hH _)
  let C := 2+(3*CT)+(CB*(2*CM)^(30:ℕ))
  refine ⟨R,hR,C,by dsimp [C]; positivity,?_⟩
  filter_upwards [HT,eventually_ge_atTop (2:ℕ)] with N hNT hN
  intro a r hA hAR hra hrR hrN Q
  have hN' : 1 ≤ N := by omega
  have hr := hA.trans_le hAR
  have hr₁ : r ≤ 1 := hrR.trans (min_le_left _ _)
  let h := r^midSubXi
  have hh : 0 < h := Real.rpow_pos_of_pos hr _
  have hrh : r ≤ h := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hr hr₁ hξ₁
  have hhH : h ≤ H := by
    refine (Real.rpow_le_rpow hr.le (hrR.trans (min_le_right _ _)) hξ.le).trans_eq ?_
    rw [← Real.rpow_mul hH.le,one_div_mul_cancel hξ.ne',Real.rpow_one]
  have hhh₁ : h ≤ H₁ := hhH.trans (min_le_left _ _)
  have hhh₂ : h ≤ H₂ := hhH.trans (min_le_right _ _)
  let P : ConfigObservable N := mshPClamp D.T h Q D.flow.Φ
  let P' := micTruncObs micLambda (r^((1/10:ℝ)/2)) P
  obtain ⟨B,hB,HB'⟩ := cut_outer_mix_soft_cap D hm hα₂ hN' hA hAR hra hr₁
  have hSSC : SmoothSymmetricCorrection D.T (D.S N) P :=
    hSSCbuild N hN' a r h B hA hAR hh hB (fun t ht z w => by
      rw [← Real.norm_eq_abs]
      exact HB' t ht z w)
  have hΛc : ContDiff ℝ 1 micLambda := micLambda_contDiff.of_le (by simp)
  have hΛ1 (x : ℝ) (hx : |x| ≤ 1) : deriv micLambda x = 1 := by rw [micLambda_deriv]; exact micPhi_eq_one hx
  have hΛd (x : ℝ) : 0 ≤ deriv micLambda x ∧ deriv micLambda x ≤ 1 := by
    rw [micLambda_deriv]
    exact ⟨micPhi_nonneg x,micPhi_le_one x⟩
  refine ⟨P',msh_trunc_ssc hSSC hΛc micLambda_abs_le_two (Real.rpow_pos_of_pos hr _),?_⟩
  intro s hs
  have hs' := profileTimeInterval_subset hs
  let _ : IsProbabilityMeasure (productLaw (D.F N) s N) := isProbabilityMeasure_productLaw (D.prob N hN' s hs')
  obtain ⟨b,hb,hb₁,hraw⟩ := cut_outer_mix_shell_rate hN hrN hr₁
  obtain ⟨hI,hE⟩ := hNT a r h b s hA hAR hra hrh hhh₁ hrN hb hb₁ hs
  have he : configL1Norm (D.F N) s (fun X =>
      particleTransportDerivative D.T (D.S N) P s X+pairKernelAverage (Q s) X) ≤
      (3*CT)*r^cut_outer_power :=
    hE.trans ((mul_le_mul_of_nonneg_left hraw hCT).trans_eq (by ring))
  have hBrow := HB N hN' (73/1000) had a r hA hAR hra hr₁ s hs'
  have hBpow : CB*r^(-(1/5000:ℝ))*r^(-(1:ℝ)/2+73/1000) = CB*r^(-1/2+cut_outer_mix_d) := by
    rw [mul_assoc,← Real.rpow_add hr]
    congr 2 <;> norm_num [cut_outer_mix_d]
  have hBl2 := hBrow.2
  rw [hBpow] at hBl2
  have hMrow := (HM N hN' (73/1000) hd had hd' a r h s hA hAR hra hrh hhh₂ hs).2.2
  have hPe : P s = pairKernelAverage (micTriKernel D.T h Q D.flow.Φ s) := by
    unfold P mshPClamp
    rw [micClamp_of_mem hs']
  have hM' : eLpNorm (P s) (ENNReal.ofReal (2*(30:ℝ))) (productLaw (D.F N) s N) ≤
      ENNReal.ofReal ((2*CM)*r^(1/10:ℝ)) := by
    rw [hPe]
    refine hMrow.trans (ENNReal.ofReal_le_ofReal ?_)
    have hm := mul_le_mul_of_nonneg_left (cut_outer_mix_moment_power hN' hrN hr₁) hCM
    exact (le_of_eq (by ring)).trans (hm.trans_eq (by ring))
  have Hclip := cut_outer_clip D.hT (D.hS N) hs' (D.meas N hN' s hs') hSSC hI
    hΛc hΛ1 micLambda_abs_le_two hΛd (by omega : 1 ≤ (30:ℕ)) hr hr₁
    (by norm_num : 0 < (1:ℝ)/10)
    (by norm_num [cut_outer_mix_d] : 1 ≤ (-1/2+cut_outer_mix_d)+(1/10:ℝ)*(30:ℝ)/2)
    (by positivity : 0 ≤ 2*CM) hCB hBrow.1 hBl2 hM' he
  obtain ⟨hbound,_,hi,hcl⟩ := Hclip
  have hSup : configSupNorm (P' s) ≤ 2*r^((1/10:ℝ)/2) :=
    csSup_le (Set.range_nonempty _) (by rintro _ ⟨X,rfl⟩; exact hbound X)
  have hpS : r^((1/10:ℝ)/2) ≤ r^cut_outer_power :=
    Real.rpow_le_rpow_of_exponent_ge hr hr₁ (by norm_num [cut_outer_power])
  have hpR : r ≤ r^cut_outer_power := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hr hr₁ (show cut_outer_power ≤ (1:ℝ) by norm_num [cut_outer_power])
  refine ⟨hi,?_⟩
  change configSupNorm (P' s) + configL1Norm (D.F N) s
    (fun X => particleTransportDerivative D.T (D.S N) P' s X+pairKernelAverage (Q s) X) ≤ _
  refine (add_le_add hSup hcl).trans ?_
  unfold C
  rw [add_mul,add_mul]
  linarith only [mul_le_mul_of_nonneg_left hpS (by norm_num : (0:ℝ) ≤ 2),
    mul_le_mul_of_nonneg_left hpR (by positivity : 0 ≤ CB*(2*CM)^(30:ℕ))]

end RieszChaos.ProofsB
