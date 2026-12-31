module

public import RieszChaos.ProofsB.S11Migrate.M7.M7BackgroundStep
public import RieszChaos.ProofsB.S5.FiniteStep.S5FiniteStepBasic
public import RieszChaos.ProofsB.S5.S5Independent

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11Migrate.M7

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S10Corrected

lemma m7_variation_diff_norms
    {w₁ w₂ : Phase} {r δ₁ δ₂ : ℝ} (hr0 : 0 < r)
    (h₁ : variationSize w₁ r ≤ δ₁) (h₂ : variationSize w₂ r ≤ δ₂) :
    ‖position (w₁ - w₂)‖ ≤ r * (δ₁ + δ₂) ∧
      ‖velocity (w₁ - w₂)‖ ≤ δ₁ + δ₂ := by
  have hsub := (RieszChaos.ProofsB.S5Additive.variationSize_sub_le' w₁ w₂ hr0.le).trans
    (add_le_add h₁ h₂)
  unfold variationSize at hsub
  have hpos : 0 ≤ ‖position (w₁ - w₂)‖ / r :=
    div_nonneg (norm_nonneg _) hr0.le
  have hvel : 0 ≤ ‖velocity (w₁ - w₂)‖ := norm_nonneg _
  constructor
  · have hdiv : ‖position (w₁ - w₂)‖ / r ≤ δ₁ + δ₂ := by
      linarith
    have hmul := mul_le_mul_of_nonneg_right hdiv hr0.le
    have hcancel : ‖position (w₁ - w₂)‖ / r * r = ‖position (w₁ - w₂)‖ := by
      field_simp [hr0.ne']
    rw [hcancel] at hmul
    linarith [hmul]
  · linarith

lemma m7BgRelPos_continuousOn
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    {flow : IndependentVlasovFlow α T f}
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (n : ℕ) (i j : Fin N) (t : ℕ) (k p' : Fin N) (Z : Config N) :
    ContinuousOn (fun r : ℝ =>
      m7BgRelPos α T f χ row flow n s N i j t k p' r Z)
      (Set.Icc (0 : ℝ) (signH row N)) := by
  have hT : 0 ≤ T := le_trans hs.1 hs.2
  have hk : ContinuousOn (fun r : ℝ =>
      backgroundPath α χ row flow.Φ n s N i j t k r Z)
      (Set.Icc (0 : ℝ) (signH row N)) :=
    continuousOn_backgroundPath_all flow.characteristic hχ hrow hN hs hT n i j Z t k
  have hp : ContinuousOn (fun r : ℝ =>
      backgroundPath α χ row flow.Φ n s N i j t p' r Z)
      (Set.Icc (0 : ℝ) (signH row N)) :=
    continuousOn_backgroundPath_all flow.characteristic hχ hrow hN hs hT n i j Z t p'
  exact (continuous_fst : Continuous (fun q : Phase => q.1)).comp_continuousOn (hk.sub hp)

lemma m7BgRelVel_continuousOn
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    {flow : IndependentVlasovFlow α T f}
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (n : ℕ) (i j : Fin N) (t : ℕ) (k p' : Fin N) (Z : Config N) :
    ContinuousOn (fun r : ℝ =>
      m7BgRelVel α T f χ row flow n s N i j t k p' r Z)
      (Set.Icc (0 : ℝ) (signH row N)) := by
  have hT : 0 ≤ T := le_trans hs.1 hs.2
  have hk : ContinuousOn (fun r : ℝ =>
      backgroundPath α χ row flow.Φ n s N i j t k r Z)
      (Set.Icc (0 : ℝ) (signH row N)) :=
    continuousOn_backgroundPath_all flow.characteristic hχ hrow hN hs hT n i j Z t k
  have hp : ContinuousOn (fun r : ℝ =>
      backgroundPath α χ row flow.Φ n s N i j t p' r Z)
      (Set.Icc (0 : ℝ) (signH row N)) :=
    continuousOn_backgroundPath_all flow.characteristic hχ hrow hN hs hT n i j Z t p'
  exact (continuous_snd : Continuous (fun q : Phase => q.2)).comp_continuousOn (hk.sub hp)

lemma m7IndRelPos_continuousOn
    {α T : ℝ} {f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f) {row : ScalesRow}
    (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (k p' : Fin N) (Z : Config N) :
    ContinuousOn (fun r : ℝ => m7IndRelPos flow s N k p' r Z)
      (Set.Icc (0 : ℝ) (signH row N)) := by
  have hT : 0 ≤ T := le_trans hs.1 hs.2
  have hhle : signH row N ≤ 1 := signH_le_one'' row hrow hN
  have hk := continuousOn_independentPath flow.characteristic hs hT hhle (Z k)
  have hp := continuousOn_independentPath flow.characteristic hs hT hhle (Z p')
  exact (continuous_fst : Continuous (fun q : Phase => q.1)).comp_continuousOn (hk.sub hp)

lemma m7IndRelVel_continuousOn
    {α T : ℝ} {f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f) {row : ScalesRow}
    (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (k p' : Fin N) (Z : Config N) :
    ContinuousOn (fun r : ℝ => m7IndRelVel flow s N k p' r Z)
      (Set.Icc (0 : ℝ) (signH row N)) := by
  have hT : 0 ≤ T := le_trans hs.1 hs.2
  have hhle : signH row N ≤ 1 := signH_le_one'' row hrow hN
  have hk := continuousOn_independentPath flow.characteristic hs hT hhle (Z k)
  have hp := continuousOn_independentPath flow.characteristic hs hT hhle (Z p')
  exact (continuous_snd : Continuous (fun q : Phase => q.2)).comp_continuousOn (hk.sub hp)

lemma m7BackgroundStepDeriv_continuousOn
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {Z : Config N} (hN : 1 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hstep : M7BackgroundStepIdentity α T f χ row flow n s N i j Z)
    (t : ℕ) (k : Fin N) (hk : k ∈ predictionIndexSet i j) :
    ContinuousOn (fun r : ℝ =>
      m7BackgroundStepDeriv α T f χ row flow n s N i j t k r Z)
      (Set.Icc (0 : ℝ) (signH row N)) := by
  classical
  let lval := m7BackgroundStepLval row n t N
  have hlpos : 0 < lval := by
    dsimp [lval, m7BackgroundStepLval]
    split_ifs
    · exact signBPrime_pos' row hN
    · exact signB_pos' row hN
  have hlh : lval ≤ signH row N := by
    dsimp [lval, m7BackgroundStepLval]
    split_ifs
    · exact le_trans (signBPrime_le_signB_le_signH row hrow hN).1
        (signBPrime_le_signB_le_signH row hrow hN).2
    · exact (signBPrime_le_signB_le_signH row hrow hN).2
  have hQ : ContDiff ℝ (⊤ : ℕ∞) (fun q : Pos × Pos =>
      predictionQ α χ row N lval q.1 q.2) :=
    RieszChaos.contDiff_predictionQ_fun hχ row N lval
  have hFDcont : Continuous (fderiv ℝ (fun q : Pos × Pos =>
      predictionQ α χ row N lval q.1 q.2)) :=
    hQ.continuous_fderiv (by simp)
  have hT : 0 ≤ T := le_trans hs.1 hs.2
  have hHpos : 0 < signH row N := signH_pos'' row hN
  have hderiv_pair : ∀ p' ∈ (predictionIndexSet i j).erase k,
      ContinuousOn (fun r : ℝ =>
        fderiv ℝ (fun q : Pos × Pos => predictionQ α χ row N lval q.1 q.2)
          (backgroundPath α χ row flow.Φ n s N i j t k r Z -
            backgroundPath α χ row flow.Φ n s N i j t p' r Z)
          (backgroundVariationTs α T χ row flow.Φ n s N i j t k r Z -
            backgroundVariationTs α T χ row flow.Φ n s N i j t p' r Z))
        (Set.Icc (0 : ℝ) (signH row N)) := by
    intro p' hp'
    have hp'I : p' ∈ predictionIndexSet i j := Finset.mem_of_mem_erase hp'
    have hpathk := continuousOn_backgroundPath_all flow.characteristic hχ hrow hN hs hT n i j Z t k
    have hpathp := continuousOn_backgroundPath_all flow.characteristic hχ hrow hN hs hT n i j Z t p'
    have hpair := hpathk.sub hpathp
    have hFD := hFDcont.comp_continuousOn hpair
    have hvk : ContinuousOn (fun r : ℝ =>
        backgroundVariationTs α T χ row flow.Φ n s N i j t k r Z)
        (Set.Icc (0 : ℝ) (signH row N)) := hstep.continuous_variation t k hk
    have hvp : ContinuousOn (fun r : ℝ =>
        backgroundVariationTs α T χ row flow.Φ n s N i j t p' r Z)
        (Set.Icc (0 : ℝ) (signH row N)) := hstep.continuous_variation t p' hp'I
    exact hFD.clm_apply (hvk.sub hvp)
  -- sum over p' and scalar multiplication
  have hsum_cont : ContinuousOn (fun r : ℝ =>
      ∑ p' ∈ (predictionIndexSet i j).erase k,
        fderiv ℝ (fun q : Pos × Pos => predictionQ α χ row N lval q.1 q.2)
          (backgroundPath α χ row flow.Φ n s N i j t k r Z -
            backgroundPath α χ row flow.Φ n s N i j t p' r Z)
          (backgroundVariationTs α T χ row flow.Φ n s N i j t k r Z -
            backgroundVariationTs α T χ row flow.Φ n s N i j t p' r Z))
      (Set.Icc (0 : ℝ) (signH row N)) :=
    continuousOn_finsetSum _ hderiv_pair
  exact hsum_cont.const_smul (1 / (N : ℝ))

end RieszChaos.ProofsB.S11Migrate.M7
