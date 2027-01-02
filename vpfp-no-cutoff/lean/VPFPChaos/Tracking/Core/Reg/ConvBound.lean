module

public import VPFPChaos.Tracking.A2.ConvolutionTools

/-!
# Every-order bound for convolutions with a locally integrable kernel on `Pos`

The smooth, compactly supported factor `K` of a convolution `K ⋆[L] F` carries all the
derivatives.  The other factor `F` only needs to be locally integrable, with uniformly bounded
integrals over closed balls of every fixed radius.  This is the `Pos`-version of
`trkP3_conv_iteratedFDeriv_bound`, with the hypothesis `‖F‖ ≤ C` replaced by the ball hypothesis.

Main declarations: `trkCR_conv_norm_le` (order `0`), `trkCR_conv_iteratedFDeriv_bound` (all orders).
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Convolution

/-- Order `0`: the convolution `K ⋆[L] F` is bounded on `Pos` when `F` has uniformly bounded
integrals over closed balls of every radius. -/
lemma trkCR_conv_norm_le {X W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (K : Pos → X) (L : X →L[ℝ] Pos →L[ℝ] W) (hL : ∀ a : X, ‖L a‖ ≤ ‖a‖)
    (hK : Continuous K) (hKc : HasCompactSupport K)
    (F : Pos → Pos) (hFloc : LocallyIntegrable F volume)
    (hFb : ∀ R : ℝ, ∃ C : ℝ, ∀ x : Pos, ∫ t in closedBall x R, ‖F t‖ ≤ C) :
    ∃ M : ℝ, ∀ z : Pos, ‖(K ⋆[L, volume] F) z‖ ≤ M := by
  obtain ⟨R0, hR0⟩ := hKc.isCompact.isBounded.subset_closedBall (0 : Pos)
  obtain ⟨Kmax, hKmax⟩ := hK.bounded_above_of_compact_support hKc
  set Km : ℝ := max Kmax 0 with hKm
  have hKm0 : 0 ≤ Km := le_max_right _ _
  obtain ⟨C, hC⟩ := hFb R0
  refine ⟨Km * C, fun z => ?_⟩
  set f : Pos → ℝ := fun u => ‖L (K (z - u)) (F u)‖ with hf
  have hnorm : ‖(K ⋆[L, volume] F) z‖ ≤ ∫ u, f u := by
    rw [convolution_def]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    rw [← integral_sub_left_eq_self f volume z]
    simp [hf]
  have hG : Integrable ((closedBall z R0).indicator (fun u => Km * ‖F u‖)) volume := by
    have hI : IntegrableOn (fun u => ‖F u‖) (closedBall z R0) volume :=
      (hFloc.integrableOn_isCompact (isCompact_closedBall z R0)).norm
    exact (integrable_indicator_iff measurableSet_closedBall).mpr (hI.const_mul Km)
  have hpt : ∀ u, f u ≤ (closedBall z R0).indicator (fun u => Km * ‖F u‖) u := by
    intro u
    by_cases hu : u ∈ closedBall z R0
    · rw [indicator_of_mem hu]
      have h1 : ‖L (K (z - u)) (F u)‖ ≤ ‖K (z - u)‖ * ‖F u‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hL (K (z - u))) (norm_nonneg _))
      have h2 : ‖K (z - u)‖ ≤ Km := (hKmax (z - u)).trans (le_max_left _ _)
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    · rw [indicator_of_notMem hu]
      have hzu : z - u ∉ closedBall (0 : Pos) R0 := by
        intro h
        apply hu
        rw [mem_closedBall, dist_eq_norm]
        rw [mem_closedBall_zero_iff] at h
        rw [← norm_neg, neg_sub]
        exact h
      have hK0 : K (z - u) = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro h
        exact hzu (hR0 h)
      simp [hf, hK0]
  have hint : ∫ u, f u ≤ ∫ u, (closedBall z R0).indicator (fun u => Km * ‖F u‖) u :=
    integral_mono_of_nonneg (Eventually.of_forall fun u => norm_nonneg _) hG
      (Eventually.of_forall hpt)
  have hcalc : ∫ u, (closedBall z R0).indicator (fun u => Km * ‖F u‖) u
      = Km * ∫ u in closedBall z R0, ‖F u‖ := by
    rw [integral_indicator measurableSet_closedBall, integral_const_mul]
  calc ‖(K ⋆[L, volume] F) z‖ ≤ ∫ u, f u := hnorm
    _ ≤ ∫ u, (closedBall z R0).indicator (fun u => Km * ‖F u‖) u := hint
    _ = Km * ∫ u in closedBall z R0, ‖F u‖ := hcalc
    _ ≤ Km * C := mul_le_mul_of_nonneg_left (hC z) hKm0

/-- **Every order.**  For `K` smooth with compact support and `F` locally integrable with uniformly
bounded integrals over closed balls, every iterated derivative of `K ⋆[L] F` is bounded on `Pos`. -/
theorem trkCR_conv_iteratedFDeriv_bound :
    ∀ (j : ℕ) {X W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup W] [NormedSpace ℝ W]
      (K : Pos → X) (L : X →L[ℝ] Pos →L[ℝ] W),
      (∀ a : X, ‖L a‖ ≤ ‖a‖) → ContDiff ℝ (⊤ : ℕ∞) K → HasCompactSupport K →
      ∀ (F : Pos → Pos), LocallyIntegrable F volume →
      (∀ R : ℝ, ∃ C : ℝ, ∀ x : Pos, ∫ t in closedBall x R, ‖F t‖ ≤ C) →
      ∃ M : ℝ, ∀ z : Pos, ‖iteratedFDeriv ℝ j (fun z : Pos => (K ⋆[L, volume] F) z) z‖ ≤ M := by
  have hvol1 : (volume : Measure Pos).IsAddLeftInvariant := inferInstance
  have hvol2 : (volume : Measure Pos).IsNegInvariant := inferInstance
  intro j
  induction j with
  | zero =>
    intro X W _ _ _ _ K L hL hK hKc F hFloc hFb
    obtain ⟨M, hM⟩ := trkCR_conv_norm_le K L hL hK.continuous hKc F hFloc hFb
    exact ⟨M, fun z => by rw [norm_iteratedFDeriv_zero]; exact hM z⟩
  | succ j ih =>
    intro X W _ _ _ _ K L hL hK hKc F hFloc hFb
    have hK1 : ContDiff ℝ 1 K := hK.of_le (by simp)
    have hK' : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ K) := hK.fderiv_right (le_refl _)
    have hKc' : HasCompactSupport (fderiv ℝ K) := hKc.fderiv ℝ
    have hL' : ∀ a : Pos →L[ℝ] X, ‖(L.precompL Pos) a‖ ≤ ‖a‖ := by
      intro a
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun b => ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg a) (norm_nonneg b))
        fun e => ?_
      rw [ContinuousLinearMap.precompL_apply]
      have h1 : ‖(L (a e)) b‖ ≤ ‖a e‖ * ‖b‖ := by
        calc ‖(L (a e)) b‖ ≤ ‖L (a e)‖ * ‖b‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖a e‖ * ‖b‖ := mul_le_mul_of_nonneg_right (hL (a e)) (norm_nonneg b)
      have h2 : ‖a e‖ ≤ ‖a‖ * ‖e‖ := ContinuousLinearMap.le_opNorm a e
      calc ‖(L (a e)) b‖ ≤ ‖a e‖ * ‖b‖ := h1
        _ ≤ (‖a‖ * ‖e‖) * ‖b‖ :=
            mul_le_mul_of_nonneg_right h2 (norm_nonneg b)
        _ = ‖a‖ * ‖b‖ * ‖e‖ := by ring
    have hFd : ∀ z : Pos, HasFDerivAt (fun z : Pos => (K ⋆[L, volume] F) z)
        ((fderiv ℝ K ⋆[L.precompL Pos, volume] F) z) z :=
      fun z => hKc.hasFDerivAt_convolution_left L hK1 hFloc z
    obtain ⟨M, hM⟩ :=
      ih (X := Pos →L[ℝ] X) (W := Pos →L[ℝ] W)
        (fderiv ℝ K) (L.precompL Pos) hL' hK' hKc' F hFloc hFb
    refine ⟨M, fun z => ?_⟩
    have hfd : fderiv ℝ (fun z : Pos => (K ⋆[L, volume] F) z) =
        fun z : Pos => (fderiv ℝ K ⋆[L.precompL Pos, volume] F) z := by
      funext z
      exact (hFd z).fderiv
    rw [← norm_iteratedFDeriv_fderiv (f := fun z : Pos => (K ⋆[L, volume] F) z) (n := j)]
    rw [hfd]
    exact hM z

end VPFPChaos.Tracking.Core
