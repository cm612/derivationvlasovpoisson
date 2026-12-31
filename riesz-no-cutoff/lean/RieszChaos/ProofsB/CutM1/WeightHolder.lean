module

public import RieszChaos.ProofsB.CutM1.WeightDefs

/-!
# Weighted bad-set Hölder inequality

For nonnegative `P ∈ L^8` and `H ∈ L^{4/3}` on a probability space and a
measurable set `B` with `μ.real B ≤ Mp`:
`∫_B P H ≤ (∫ P^8)^{1/8} (∫ H^{4/3})^{3/4} Mp^{1/8}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal

namespace RieszChaos.ProofsB.CutM1

lemma measurable_real_rpow {Ω : Type*} [MeasurableSpace Ω] {H : Ω → ℝ}
    (hH : Measurable H) {r : ℝ} (hr : 0 ≤ r) :
    Measurable (fun x => H x ^ r) :=
  (Real.continuous_rpow_const hr).measurable.comp hH

lemma cut_lintegral_weighted_crudeH_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P H : Ω → ℝ} (hPmeas : Measurable P) (hHmeas : Measurable H)
    (hPnn : ∀ x, 0 ≤ P x) (hHnn : ∀ x, 0 ≤ H x)
    {Cp CH : ℝ} (hCp0 : 0 ≤ Cp) (hCH0 : 0 ≤ CH)
    (hP8 : ∫⁻ x, ENNReal.ofReal (P x ^ 8) ∂μ ≤ ENNReal.ofReal Cp)
    (hHL43 : ∫⁻ x, ENNReal.ofReal (H x ^ (4 / 3 : ℝ)) ∂μ ≤ ENNReal.ofReal CH)
    {B : Set Ω} (hB : MeasurableSet B)
    {Mp : ℝ} (hMp0 : 0 ≤ Mp) (hprob : μ.real B ≤ Mp) :
    ∫⁻ x in B, ENNReal.ofReal (P x * H x) ∂μ ≤
      ENNReal.ofReal (Cp ^ (1 / 8 : ℝ) * CH ^ (3 / 4 : ℝ) * Mp ^ (1 / 8 : ℝ)) := by
  -- First Hölder: exponents 1/8 and 7/8.
  let f1 : Ω → ℝ≥0∞ := fun x => ENNReal.ofReal (P x ^ 8)
  let g1 : Ω → ℝ≥0∞ := B.indicator (fun x => ENNReal.ofReal (H x ^ (8 / 7 : ℝ)))
  have hf1m : Measurable f1 := (hPmeas.pow_const 8).ennreal_ofReal
  have hg1m : Measurable g1 :=
    ((measurable_real_rpow hHmeas (by norm_num : (0 : ℝ) ≤ 8 / 7)).ennreal_ofReal).indicator hB
  have hholder1 := ENNReal.lintegral_mul_norm_pow_le (μ := μ)
    hf1m.aemeasurable hg1m.aemeasurable (p := 1 / 8) (q := 7 / 8)
    (by norm_num) (by norm_num) (by norm_num)
  have hLHS1 : (fun x => f1 x ^ (1 / 8 : ℝ) * g1 x ^ (7 / 8 : ℝ)) =
      B.indicator (fun x => ENNReal.ofReal (P x * H x)) := by
    funext x
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]
      have hgx : g1 x = ENNReal.ofReal (H x ^ (8 / 7 : ℝ)) := by simp [g1, hx]
      rw [hgx]
      simp only [f1]
      have hPpow : ENNReal.ofReal (P x ^ 8) = ENNReal.ofReal (P x) ^ (8 : ℝ) := by
        have h := ENNReal.ofReal_rpow_of_nonneg (hPnn x) (p := ((8 : ℕ) : ℝ)) (by norm_num)
        have hnat : P x ^ 8 = P x ^ (((8 : ℕ) : ℝ)) := (Real.rpow_natCast (P x) 8).symm
        calc ENNReal.ofReal (P x ^ 8)
            = ENNReal.ofReal (P x ^ (((8 : ℕ) : ℝ))) := by rw [hnat]
          _ = ENNReal.ofReal (P x) ^ (((8 : ℕ) : ℝ)) := h.symm
          _ = ENNReal.ofReal (P x) ^ (8 : ℝ) := by norm_num
      have hHpow : ENNReal.ofReal (H x ^ (8 / 7 : ℝ)) =
          ENNReal.ofReal (H x) ^ (8 / 7 : ℝ) :=
        (ENNReal.ofReal_rpow_of_nonneg (hHnn x) (by norm_num)).symm
      rw [hPpow, hHpow, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      norm_num
      rw [ENNReal.ofReal_mul (hPnn x)]
    · rw [Set.indicator_of_notMem hx]
      have hgx : g1 x = 0 := by simp [g1, hx]
      rw [hgx]
      simp
  have hf1int : ∫⁻ x, f1 x ∂μ ≤ ENNReal.ofReal Cp := by simpa [f1] using hP8
  -- Bound `∫ g1` via interpolation between `H^(4/3)` and `1_B`.
  let f2 : Ω → ℝ≥0∞ := fun x => ENNReal.ofReal (H x ^ (4 / 3 : ℝ))
  let g2 : Ω → ℝ≥0∞ := B.indicator (1 : Ω → ℝ≥0∞)
  have hf2m : Measurable f2 :=
    (measurable_real_rpow hHmeas (by norm_num : (0 : ℝ) ≤ 4 / 3)).ennreal_ofReal
  have hg2m : Measurable g2 := measurable_const.indicator hB
  have hholder2 := ENNReal.lintegral_mul_norm_pow_le (μ := μ)
    hf2m.aemeasurable hg2m.aemeasurable (p := 6 / 7) (q := 1 / 7)
    (by norm_num) (by norm_num) (by norm_num)
  have hLHS2 : (fun x => f2 x ^ (6 / 7 : ℝ) * g2 x ^ (1 / 7 : ℝ)) = g1 := by
    funext x
    by_cases hx : x ∈ B
    · rw [show g2 x = 1 by simp [g2, hx]]
      have hg1eq : g1 x = ENNReal.ofReal (H x ^ (8 / 7 : ℝ)) := by simp [g1, hx]
      rw [hg1eq]
      simp only [f2]
      have hHpow : ENNReal.ofReal (H x ^ (4 / 3 : ℝ)) =
          ENNReal.ofReal (H x) ^ (4 / 3 : ℝ) :=
        (ENNReal.ofReal_rpow_of_nonneg (hHnn x) (by norm_num)).symm
      have hHpow2 : ENNReal.ofReal (H x ^ (8 / 7 : ℝ)) =
          ENNReal.ofReal (H x) ^ (8 / 7 : ℝ) :=
        (ENNReal.ofReal_rpow_of_nonneg (hHnn x) (by norm_num)).symm
      rw [hHpow, hHpow2, ← ENNReal.rpow_mul]
      congr 2
      norm_num
    · have hg2x : g2 x = 0 := by simp [g2, hx]
      have hg1x : g1 x = 0 := by simp [g1, hx]
      rw [hg2x, hg1x]
      simp
  have hf2int : ∫⁻ x, f2 x ∂μ ≤ ENNReal.ofReal CH := by simpa [f2] using hHL43
  have hg2int : ∫⁻ x, g2 x ∂μ ≤ ENNReal.ofReal Mp := by
    have h1 : ∫⁻ x, g2 x ∂μ = μ B := by
      simp only [g2, lintegral_indicator_one hB]
    rw [h1]
    have hfin : μ B ≠ ⊤ := measure_ne_top μ B
    rw [measureReal_def] at hprob
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hprob
  have hg1le : ∫⁻ x, g1 x ∂μ ≤
      (ENNReal.ofReal CH) ^ (6 / 7 : ℝ) * (ENNReal.ofReal Mp) ^ (1 / 7 : ℝ) := by
    calc ∫⁻ x, g1 x ∂μ
        = ∫⁻ x, f2 x ^ (6 / 7 : ℝ) * g2 x ^ (1 / 7 : ℝ) ∂μ := by rw [← hLHS2]
      _ ≤ (∫⁻ x, f2 x ∂μ) ^ (6 / 7 : ℝ) * (∫⁻ x, g2 x ∂μ) ^ (1 / 7 : ℝ) := hholder2
      _ ≤ (ENNReal.ofReal CH) ^ (6 / 7 : ℝ) * (ENNReal.ofReal Mp) ^ (1 / 7 : ℝ) := by
          gcongr
  have hstep2 : (∫⁻ x, g1 x ∂μ) ^ (7 / 8 : ℝ) ≤
      (ENNReal.ofReal CH) ^ (3 / 4 : ℝ) * (ENNReal.ofReal Mp) ^ (1 / 8 : ℝ) := by
    calc (∫⁻ x, g1 x ∂μ) ^ (7 / 8 : ℝ)
        ≤ ((ENNReal.ofReal CH) ^ (6 / 7 : ℝ) *
            (ENNReal.ofReal Mp) ^ (1 / 7 : ℝ)) ^ (7 / 8 : ℝ) :=
            ENNReal.rpow_le_rpow hg1le (by norm_num)
      _ = ((ENNReal.ofReal CH) ^ (6 / 7 : ℝ)) ^ (7 / 8 : ℝ) *
            ((ENNReal.ofReal Mp) ^ (1 / 7 : ℝ)) ^ (7 / 8 : ℝ) :=
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
      _ = (ENNReal.ofReal CH) ^ ((6 / 7 : ℝ) * (7 / 8)) *
            (ENNReal.ofReal Mp) ^ ((1 / 7 : ℝ) * (7 / 8)) := by
            rw [ENNReal.rpow_mul, ENNReal.rpow_mul]
      _ = (ENNReal.ofReal CH) ^ (3 / 4 : ℝ) *
            (ENNReal.ofReal Mp) ^ (1 / 8 : ℝ) := by norm_num
  have hstep1 : (∫⁻ x, f1 x ∂μ) ^ (1 / 8 : ℝ) ≤
      (ENNReal.ofReal Cp) ^ (1 / 8 : ℝ) :=
    ENNReal.rpow_le_rpow hf1int (by norm_num)
  have hmain : ∫⁻ x in B, ENNReal.ofReal (P x * H x) ∂μ ≤
      (∫⁻ x, f1 x ∂μ) ^ (1 / 8 : ℝ) * (∫⁻ x, g1 x ∂μ) ^ (7 / 8 : ℝ) := by
    rw [← lintegral_indicator hB]
    calc ∫⁻ x, B.indicator (fun x => ENNReal.ofReal (P x * H x)) x ∂μ
        = ∫⁻ x, f1 x ^ (1 / 8 : ℝ) * g1 x ^ (7 / 8 : ℝ) ∂μ := by rw [← hLHS1]
      _ ≤ _ := hholder1
  calc ∫⁻ x in B, ENNReal.ofReal (P x * H x) ∂μ
      ≤ (∫⁻ x, f1 x ∂μ) ^ (1 / 8 : ℝ) * (∫⁻ x, g1 x ∂μ) ^ (7 / 8 : ℝ) := hmain
    _ ≤ (ENNReal.ofReal Cp) ^ (1 / 8 : ℝ) *
          ((ENNReal.ofReal CH) ^ (3 / 4 : ℝ) * (ENNReal.ofReal Mp) ^ (1 / 8 : ℝ)) := by
        exact mul_le_mul hstep1 hstep2 zero_le zero_le
    _ = ENNReal.ofReal (Cp ^ (1 / 8 : ℝ)) *
          (ENNReal.ofReal (CH ^ (3 / 4 : ℝ)) * ENNReal.ofReal (Mp ^ (1 / 8 : ℝ))) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hCp0 (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg hCH0 (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg hMp0 (by norm_num)]
    _ = ENNReal.ofReal (Cp ^ (1 / 8 : ℝ) * CH ^ (3 / 4 : ℝ) * Mp ^ (1 / 8 : ℝ)) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hCH0 _),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hCp0 _)]
        congr 1
        ring


/-- Bochner form: integrability of `P * H` and the weighted bad-set integral
bound. -/
lemma cut_weighted_crudeH_integrable_and_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P H : Ω → ℝ} (hPmeas : Measurable P) (hHmeas : Measurable H)
    (hPnn : ∀ x, 0 ≤ P x) (hHnn : ∀ x, 0 ≤ H x)
    {Cp CH : ℝ} (hCp0 : 0 ≤ Cp) (hCH0 : 0 ≤ CH)
    (hP8 : ∫⁻ x, ENNReal.ofReal (P x ^ 8) ∂μ ≤ ENNReal.ofReal Cp)
    (hHL43 : ∫⁻ x, ENNReal.ofReal (H x ^ (4 / 3 : ℝ)) ∂μ ≤ ENNReal.ofReal CH)
    {B : Set Ω} (hB : MeasurableSet B)
    {Mp : ℝ} (hMp0 : 0 ≤ Mp) (hprob : μ.real B ≤ Mp) :
    Integrable (fun x => P x * H x) μ ∧
    (∫ x in B, P x * H x ∂μ ≤
      Cp ^ (1 / 8 : ℝ) * CH ^ (3 / 4 : ℝ) * Mp ^ (1 / 8 : ℝ)) := by
  have hPHmeas : Measurable (fun x => P x * H x) := hPmeas.mul hHmeas
  have hPHnn : ∀ x, 0 ≤ P x * H x := fun x => mul_nonneg (hPnn x) (hHnn x)
  -- Finiteness on the whole space (test `B = univ`, `Mp = 1`).
  have huniv := cut_lintegral_weighted_crudeH_le hPmeas hHmeas hPnn hHnn hCp0 hCH0
    hP8 hHL43 (B := Set.univ) MeasurableSet.univ (by norm_num : (0 : ℝ) ≤ 1)
    (by
      rw [measureReal_def, measure_univ]
      norm_num)
  have hlin_univ : ∫⁻ x, ENNReal.ofReal (P x * H x) ∂μ ≤
      ENNReal.ofReal (Cp ^ (1 / 8 : ℝ) * CH ^ (3 / 4 : ℝ) * (1 : ℝ) ^ (1 / 8 : ℝ)) := by
    simpa using huniv
  have hfin : ∫⁻ x, ENNReal.ofReal (P x * H x) ∂μ < ⊤ :=
    lt_of_le_of_lt hlin_univ ENNReal.ofReal_lt_top
  have hint : Integrable (fun x => P x * H x) μ := by
    refine ⟨hPHmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hPHnn)]
    exact hfin
  refine ⟨hint, ?_⟩
  have hBlin := cut_lintegral_weighted_crudeH_le hPmeas hHmeas hPnn hHnn hCp0 hCH0
    hP8 hHL43 hB hMp0 hprob
  have hIntB : ∫ x in B, P x * H x ∂μ =
      (∫⁻ x in B, ENNReal.ofReal (P x * H x) ∂μ).toReal := by
    rw [← integral_indicator hB]
    have h2 : ∫ x, B.indicator (fun x => P x * H x) x ∂μ =
        (∫⁻ x, ENNReal.ofReal (B.indicator (fun x => P x * H x) x) ∂μ).toReal := by
      refine integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun x => ?_) ((hPHmeas.indicator hB).aestronglyMeasurable)
      by_cases hx : x ∈ B <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx, hPHnn]
    rw [h2]
    congr 1
    rw [← lintegral_indicator hB]
    congr 1
    funext x
    by_cases hx : x ∈ B <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx]
  rw [hIntB]
  have hrhs0 : 0 ≤ Cp ^ (1 / 8 : ℝ) * CH ^ (3 / 4 : ℝ) * Mp ^ (1 / 8 : ℝ) := by positivity
  exact ENNReal.toReal_le_of_le_ofReal hrhs0 hBlin

end RieszChaos.ProofsB.CutM1
