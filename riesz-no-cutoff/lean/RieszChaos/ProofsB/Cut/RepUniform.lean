module

public import RieszChaos.ProofsB.Cut.CutRepeatScore
public import RieszChaos.ProofsB.S3.GoodRowUniform

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter

/-- One polynomial envelope for all start times, labels, and prediction orders. -/
theorem cut_repeat_score_envelope_uniform {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : BaseProfile α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) (flow : IndependentVlasovFlow α T f) :
    ∃ C ≥ 0, ∀ (n N : ℕ), 1 ≤ N → ∀ s ∈ Icc 0 T, ∀ (i j : Fin N) (Z : Config N),
      |(∫ u in (0 : ℝ)..signH row N,
        |cutPredictedSymbol (velocityScore f) χ row flow n s i j u Z|)| ≤
          C * (N : ℝ) ^ ((row.a : ℝ) * α) := by
  obtain ⟨C, hC, hψ⟩ := hf.score_boundedLipschitz.bounded
  refine ⟨2 * C, by positivity, ?_⟩
  intro n N hN1 s hs i j Z
  have hN0 : 0 < (N : ℝ) := zero_lt_one.trans_le (by exact_mod_cast hN1)
  have hh := signH_pos row hN1
  have hh1 := signH_le_one hrow hN1
  simp only [cut_predictedSymbol_score]
  rw [intervalIntegral.integral_of_le hh.le,
    abs_of_nonneg (integral_nonneg (fun _ => abs_nonneg _))]
  let B := 2 * C * signA row N ^ (-α)
  have hB : 0 ≤ B := mul_nonneg (by positivity) (Real.rpow_nonneg (signA_pos row hN1).le _)
  have hpoint (u : ℝ) (hu : u ∈ Ioc 0 (signH row N)) :
      |predictionL row χ flow n s i j u Z| ≤ B := by
    have htime : s + u ∈ profileTimeInterval T :=
      ⟨add_nonneg hs.1 hu.1.le, by linarith [hs.2, hu.2, hh1]⟩
    exact abs_predictionL_le hα row hrow hχ flow n s hN1 _ _ u hC (hψ (s + u) htime) Z
  calc
    _ ≤ ∫ _u in Ioc (0 : ℝ) (signH row N), B := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) integrableOn_const
      exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ hpoint)
    _ = signH row N * B := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc, sub_zero, max_eq_left hh.le]
    _ ≤ B := mul_le_of_le_one_left hB hh1
    _ = _ := by
      dsimp [B, signA, lengthScale]
      rw [← Real.rpow_mul hN0.le]
      congr 2 <;> ring

/-- The uniform one-row probability estimate removes the good-set restriction
from the ordinary score bound, simultaneously for every distinct pair. -/
theorem cut_repeat_score_uniform_conditional {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {flow : IndependentVlasovFlow α T f} {row : ScalesRow}
    (hα : IsRieszExponent α) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) ≤ 2 - α)
    (hf : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ) (hχ : SmoothCutoff χ)
    (n : ℕ) :
    let P := fun (N : ℕ) s (i j : Fin N) (Z : Config N) =>
      ∫ u in (0 : ℝ)..signH row N, |cutPredictedSymbol (velocityScore f) χ row flow n s i j u Z|
    let M := fun N => signH row N * signRstar row N ^ (2 * (row.d : ℝ))
    (∀ η : ℝ, 0 < η → ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 T,
      ∀ i j : Fin N, i ≠ j →
        (∫ Z in {Z : Config N | PredictionGoodRow 1 α T f χ row flow s N Z},
          P N s i j Z ^ 2 ∂productLaw f s N) ≤ C * (N : ℝ) ^ η * M N) →
    ∀ η : ℝ, 0 < η → ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 T,
      ∀ i j : Fin N, i ≠ j →
        Integrable (fun Z => P N s i j Z ^ 2) (productLaw f s N) ∧
        (∫ Z, P N s i j Z ^ 2 ∂productLaw f s N) ≤ C * (N : ℝ) ^ η * M N := by
  intro P M hgood η hη
  obtain ⟨C, hC, hcap⟩ := cut_repeat_score_envelope_uniform hα hf hχ hrow flow
  obtain ⟨K, hK, hKN⟩ := hgood η hη
  let e : ℝ := (row.a : ℝ) * α
  let c : ℝ := (row.h : ℝ) + (row.Rstar : ℝ) * (2 * (row.d : ℝ))
  let D := 2 * e + c
  have hprob := prediction_good_probability_row_uniform hα hrow hd hf hframe hχ D
  refine ⟨K + C ^ 2, add_nonneg hK (sq_nonneg C), ?_⟩
  filter_upwards [hKN, hprob, eventually_ge_atTop (1 : ℕ)] with N hKN hprob hN
  intro s hs i j hij
  let μ := productLaw f s N
  let G := {Z : Config N | PredictionGoodRow 1 α T f χ row flow s N Z}
  let A := C * (N : ℝ) ^ e
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : 0 < (N : ℝ) := zero_lt_one.trans_le hN1
  haveI : IsProbabilityMeasure (vlasovMeasure f s) :=
    hf.isProbabilityMeasure_vlasovMeasure hframe (profileTimeInterval_subset hs)
  haveI : IsFiniteMeasure μ := by
    dsimp [μ]
    rw [productLaw_eq_pi]
    infer_instance
  have hm : Measurable (P N s i j) := cut_repeat_score_meas hf hχ hrow flow n hs hN i j
  have hpoint (Z : Config N) : P N s i j Z ^ 2 ≤ A ^ 2 := by
    rw [← sq_abs (P N s i j Z)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hcap n N hN s hs i j Z) 2
  have hi : Integrable (fun Z => P N s i j Z ^ 2) μ := by
    refine (integrable_const (A ^ 2)).mono' (hm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun Z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpoint Z
  have hM : M N = (N : ℝ) ^ (-c) := by
    dsimp [M, c, signH, signRstar, lengthScale]
    rw [show -((row.h : ℝ) + (row.Rstar : ℝ) * (2 * (row.d : ℝ))) =
      -(row.h : ℝ) + (-(row.Rstar : ℝ)) * (2 * (row.d : ℝ)) by ring,
      Real.rpow_add hN0, Real.rpow_mul hN0.le]
  have hM₀ : 0 ≤ M N := by rw [hM]; positivity
  have hpow : 1 ≤ (N : ℝ) ^ η := Real.one_le_rpow hN1 hη.le
  have hbad : (∫ Z in Gᶜ, P N s i j Z ^ 2 ∂μ) ≤ C ^ 2 * (N : ℝ) ^ η * M N := calc
    _ ≤ ∫ _Z in Gᶜ, A ^ 2 ∂μ :=
      integral_mono_of_nonneg (ae_of_all _ fun Z => sq_nonneg (P N s i j Z)) (integrable_const _)
        (ae_of_all _ hpoint)
    _ = μ.real Gᶜ * A ^ 2 := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ (N : ℝ) ^ (-D) * A ^ 2 := mul_le_mul_of_nonneg_right (hprob s hs) (sq_nonneg A)
    _ = C ^ 2 * M N := by
      rw [hM]
      unfold A
      rw [mul_pow, pow_two ((N : ℝ) ^ e), ← Real.rpow_add hN0 e e]
      rw [mul_left_comm, ← Real.rpow_add hN0]
      congr 2
      dsimp [D]
      ring
    _ ≤ _ := by gcongr; exact le_mul_of_one_le_right (sq_nonneg C) hpow
  have hG : MeasurableSet G := cut_repeat_good_meas hα hf.toC2 hχ hrow flow hs N
  refine ⟨hi, ?_⟩
  calc
    _ = (∫ Z in G, P N s i j Z ^ 2 ∂μ) + ∫ Z in Gᶜ, P N s i j Z ^ 2 ∂μ :=
      (integral_add_compl hG hi).symm
    _ ≤ K * (N : ℝ) ^ η * M N + C ^ 2 * (N : ℝ) ^ η * M N :=
      add_le_add (hKN s hs i j hij) hbad
    _ = _ := by ring

end RieszChaos.ProofsB
