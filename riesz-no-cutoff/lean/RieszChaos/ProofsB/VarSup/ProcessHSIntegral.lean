module

public import RieszChaos.ProofsB.HSVolterra

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace RieszChaos.ProofsB

/-- Integrating an operator-norm continuous family with uniformly bounded
Hilbert–Schmidt norm gives a Hilbert–Schmidt operator. -/
theorem varSup_hs_integral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {t B : ℝ} (ht : 0 ≤ t) (hB : 0 ≤ B)
    (F : ℝ → E →L[ℝ] E) (hc : ContinuousOn F (Icc 0 t))
    (hb : ∀ s ∈ Icc 0 t, ∃ h : IsHilbertSchmidt (F s), hsNorm _ h ≤ B) :
    ∃ h : IsHilbertSchmidt (∫ s in (0 : ℝ)..t, F s), hsNorm _ h ≤ t * B := by
  obtain ⟨hbase, _⟩ := hb 0 ⟨le_rfl, ht⟩
  obtain ⟨w, b, _⟩ := hbase
  let A := ∫ s in (0 : ℝ)..t, F s
  have hI : IntervalIntegrable F volume 0 t := hc.intervalIntegrable_of_Icc ht
  have hcont (i : w) : ContinuousOn (fun s => ‖F s (b i)‖) (Icc 0 t) :=
    ((continuous_eval_const (b i)).comp_continuousOn hc).norm
  have hterm (i : w) : ‖A (b i)‖ ^ 2 ≤ t * ∫ s in (0 : ℝ)..t, ‖F s (b i)‖ ^ 2 := by
    have hnorm : ‖A (b i)‖ ≤ ∫ s in (0 : ℝ)..t, ‖F s (b i)‖ := by
      change ‖(∫ s in (0 : ℝ)..t, F s) (b i)‖ ≤ _
      rw [ContinuousLinearMap.intervalIntegral_apply hI]
      exact intervalIntegral.norm_integral_le_integral_norm ht
    refine (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans ?_
    simpa only [sub_zero] using hsvolterra_intervalIntegral_sq_le ht (hcont i)
  have hfinsum (J : Finset w) : (∑ i ∈ J, ‖A (b i)‖ ^ 2) ≤ (t * B) ^ 2 := by
    have hbasis (s : ℝ) (hs : s ∈ Icc 0 t) : (∑ i ∈ J, ‖F s (b i)‖ ^ 2) ≤ B ^ 2 := by
      obtain ⟨hsum, hsumle⟩ := hsvolterra_summable_and_tsum_le b (hb s hs)
      exact (hsum.sum_le_tsum J (fun i _ => sq_nonneg _)).trans hsumle
    have hint (i : w) : IntervalIntegrable (fun s => ‖F s (b i)‖ ^ 2) volume 0 t :=
      ((hcont i).pow 2).intervalIntegrable_of_Icc ht
    have hintsum : IntervalIntegrable (fun s => ∑ i ∈ J, ‖F s (b i)‖ ^ 2) volume 0 t :=
      (continuousOn_finsetSum J fun i _ => (hcont i).pow 2).intervalIntegrable_of_Icc ht
    calc
      _ ≤ ∑ i ∈ J, t * ∫ s in (0 : ℝ)..t, ‖F s (b i)‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => hterm i
      _ = t * ∫ s in (0 : ℝ)..t, ∑ i ∈ J, ‖F s (b i)‖ ^ 2 := by
        rw [← Finset.mul_sum, intervalIntegral.integral_finsetSum (fun i _ => hint i)]
      _ ≤ t * ∫ _ in (0 : ℝ)..t, B ^ 2 :=
        mul_le_mul_of_nonneg_left
          (intervalIntegral.integral_mono_on ht hintsum intervalIntegrable_const hbasis) ht
      _ = _ := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  have hsummable : Summable (fun i : w => ‖A (b i)‖ ^ 2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) hfinsum
  have hA : IsHilbertSchmidt A := ⟨w, b, hsummable⟩
  refine ⟨hA, ?_⟩
  have hsq : hsNormSq A hA = ∑' i : w, ‖A (b i)‖ ^ 2 :=
    hsNormSqAlong_eq_of_basis (hsBasis A hA) b A (hsBasis_summable A hA) hsummable
  change hsNorm A hA ≤ t * B
  unfold hsNorm
  rw [hsq, ← Real.sqrt_sq (mul_nonneg ht hB)]
  exact Real.sqrt_le_sqrt (Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) hfinsum)

end RieszChaos.ProofsB
