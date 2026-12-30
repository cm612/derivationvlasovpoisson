module

public import RieszChaos.ProofsB.VarSup.ProcessCorrected
public import RieszChaos.ProofsB.VarSup.ProcessRegSchur

/-! # Smallness of the centered generator pairing (TeX 580–626) -/

@[expose] public section
namespace RieszChaos.ProofsB

open Filter MeasureTheory Set RieszChaos.Proofs
open scoped ENNReal Topology

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
  {Φ : ℝ → ℝ → Phase → Phase}

set_option maxHeartbeats 500000 in
private theorem varSup_pair_error_bound {β : ℝ} (hf : BaseProfile α T f)
    (hα : IsRieszExponent α) (hβ : IsRieszExponent β) (hab : α < β)
    (hχ : SmoothCutoff χ) (hΦ : IsVlasovFrame α T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ), 0 < R →
      ∀ (D : RegularisedBackwardData α T f χ R), D.base.Φ = Φ →
      ∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T,
      ∀ A : ℝ, 0 ≤ A → (∀ x y : Phase, |D.Pkernel s t x y| ≤ A) →
        |varSupProcessPairing D s t| ≤ A * C * (2 * R) ^ (β - α) := by
  let μ := vlasovMeasure f 0
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_vlasovMeasure_zero hf
  obtain ⟨B, hB, hb⟩ := varSup_force_diff hf hα hβ hab hχ
  obtain ⟨M, hM, hm⟩ := varSup_frame_schur hf hΦ hβ
  refine ⟨B * M.toReal, mul_nonneg hB ENNReal.toReal_nonneg, ?_⟩
  intro R hR D hd s hs t ht A hA hP
  let P (q : Phase × Phase) := D.Pkernel s t q.1 q.2
  let K (q : Phase × Phase) := pulledBackKernel α f D.base.Φ s q.1 q.2
  let J (q : Phase × Phase) := regularisedPulledBackKernel α χ R f D.base.Φ s q.1 q.2
  let H (q : Phase × Phase) := P q * K q - P q * J q
  let W (q : Phase × Phase) := varSupFrameKernel β T Φ s q.1 q.2
  let d : ℝ := (2 * R) ^ (β - α)
  have hd0 : 0 ≤ d := Real.rpow_nonneg (by positivity) _
  have hAK : Integrable (fun q => P q * K q) (μ.prod μ) := bp_true hα hf hχ hR D hs ht
  have hAJ : Integrable (fun q => P q * J q) (μ.prod μ) := bp_pairing hα hf hχ hR D hs ht
  have hH : Integrable H (μ.prod μ) := hAK.sub hAJ
  have hEq : varSupProcessPairing D s t = ∫ q, H q ∂μ.prod μ := by
    rw [varSupProcessPairing, show kernelPairing μ (D.Pkernel s t)
        (pulledBackKernel α f D.base.Φ s) = ∫ q, P q * K q ∂μ.prod μ from
        (integral_prod _ hAK).symm,
      show kernelPairing μ (D.Pkernel s t) (regularisedPulledBackKernel α χ R f D.base.Φ s) =
        ∫ q, P q * J q ∂μ.prod μ from (integral_prod _ hAJ).symm,
      ← integral_sub hAK hAJ]
  have hWm : Measurable W := by
    change Measurable (fun q : Phase × Phase => varSupFrameKernel β T Φ s q.1 q.2)
    simp_rw [varSup_frame_norm hβ hs]
    have hmΦ := (hΦ.pushes_measure s hs).measurable
    exact (measurable_const.add ((pr_rieszKernel_measurable β).comp
      ((measurable_fst.comp (hmΦ.comp measurable_fst)).sub
        (measurable_fst.comp (hmΦ.comp measurable_snd)))).norm).ennreal_ofReal
  have hW : (∫⁻ q, W q ∂μ.prod μ) ≤ M := by
    rw [lintegral_prod_symm _ hWm.aemeasurable]
    exact (lintegral_mono (hm s hs)).trans (by simp)
  have hpoint (q : Phase × Phase) : ENNReal.ofReal |H q| ≤
      ENNReal.ofReal (A * (B * d)) * W q := by
    rw [show H q = P q * (K q - J q) by dsimp [H]; ring,
      abs_mul, show W q = ENNReal.ofReal
        (1 + ‖rieszKernel β ((Φ s 0 q.1).1 - (Φ s 0 q.2).1)‖) from
          varSup_frame_norm hβ hs _ _, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hdiff : |K q - J q| ≤
        B * d * (1 + ‖rieszKernel β ((Φ s 0 q.1).1 - (Φ s 0 q.2).1)‖) := by
      simpa only [K, J, pulledBackKernel, regularisedPulledBackKernel, hd, d]
        using hb R hR s hs (Φ s 0 q.1) (Φ s 0 q.2)
    exact (mul_le_mul (hP q.1 q.2) hdiff (abs_nonneg _) hA).trans_eq (by ring)
  have hF : ENNReal.ofReal (∫ q, |H q| ∂μ.prod μ) ≤
      ENNReal.ofReal (A * (B * d)) * M := by
    rw [ofReal_integral_eq_lintegral_ofReal (by simpa only [Real.norm_eq_abs] using hH.norm)
      (ae_of_all _ fun q => abs_nonneg (H q))]
    exact (lintegral_mono hpoint).trans (by
      rw [lintegral_const_mul'' _ hWm.aemeasurable]
      exact mul_le_mul_right hW _)
  have hF' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM.ne) hF
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ => abs_nonneg _),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hF'
  rw [hEq]
  exact abs_integral_le_integral_abs.trans (hF'.trans_eq (by dsimp [d]; ring))

/-- The difference of the true and regularized pairings is uniformly small
on the time triangle, when the backward kernel grows at most as `1/R`. -/
theorem varSup_process_pair_error (hf : BaseProfile α T f) (hα : IsRieszExponent α)
    (h2 : α < 2) (hχ : SmoothCutoff χ) (hΦ : IsVlasovFrame α T f Φ)
    (hp : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → R ≤ 1 →
      ∀ D : RegularisedBackwardData α T f χ R, D.base.Φ = Φ →
      ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ z z' : Phase,
        |D.Pkernel s t z z'| ≤ C / R)
    {R : ℕ → ℝ} (hR : ∀ r, 0 < R r) (hr : Tendsto R atTop (𝓝 0))
    (D : ∀ r, RegularisedBackwardData α T f χ (R r)) (hd : ∀ r, (D r).base.Φ = Φ) :
    ∀ η : ℝ, 0 < η → ∀ᶠ r in atTop, ∀ s ∈ Icc (0 : ℝ) T,
      ∀ t ∈ Icc s T, |varSupProcessPairing (D r) s t| ≤ η := by
  let β : ℝ := (α + 4) / 2
  have hβ : IsRieszExponent β := ⟨by dsimp [β]; linarith [hα.1],
    by dsimp [β]; linarith⟩
  have hab : α < β := by dsimp [β]; linarith
  have he : 0 < β - α - 1 := by dsimp [β]; linarith
  obtain ⟨C, hC, hbound⟩ := varSup_pair_error_bound hf hα hβ hab hχ hΦ
  obtain ⟨B, hB, hp⟩ := hp
  let F : ℝ := B * C * 2 ^ (β - α)
  have hP : Tendsto (fun r => R r ^ (β - α - 1)) atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (β - α - 1) (Or.inr he.le)).tendsto.comp hr
    simpa only [Function.comp_def, Real.zero_rpow he.ne'] using h
  have hF : Tendsto (fun r => F * R r ^ (β - α - 1)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := F)).mul hP
  intro η hη
  filter_upwards [hr.eventually (eventually_le_nhds (show (0 : ℝ) < 1 by norm_num)),
    hF.eventually (eventually_le_nhds hη)] with r hr1 hsmall s hs t ht
  have ht' : t ∈ Icc (0 : ℝ) T := ⟨hs.1.trans ht.1, ht.2⟩
  have hsub : Icc (0 : ℝ) T ⊆ profileTimeInterval T := by
    intro x hx
    exact ⟨hx.1, by linarith [hx.2]⟩
  have h := hbound (R r) (hR r) (D r) (hd r) s (hsub hs) t (hsub ht')
    (B / R r) (div_nonneg hB (hR r).le) (hp (R r) (hR r) hr1 (D r) (hd r) s hs t ht')
  refine h.trans ((le_of_eq ?_).trans hsmall)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (hR r).le,
    Real.rpow_sub (hR r) (β - α) 1, Real.rpow_one]
  dsimp [F]
  ring

end RieszChaos.ProofsB
