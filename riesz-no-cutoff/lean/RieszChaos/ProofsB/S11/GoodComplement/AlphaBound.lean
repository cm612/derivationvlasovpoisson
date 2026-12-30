module

public import RieszChaos.ProofsB.S11.GoodComplement.BadBound
public import RieszChaos.ProofsB.S3.GoodRowUniform

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped BigOperators Topology ENNReal

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

lemma badProb_both_uniform_of_subcritical_row
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {s : ℝ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hα : IsRieszExponent α)
    (hsub : (scalesRowSubcritical.d : ℝ) ≤ 2 - α)
    (hs : s ∈ Set.Icc (0 : ℝ) T) :
    ∀ D : ℝ, ∀ᶠ N : ℕ in atTop,
      (productLaw f s N).real
        {Z : Config N | ¬ PredictionGood 1 α T f χ flow s N Z} ≤
        (N : ℝ) ^ (-D) := by
  have hrow_sub : IsSignScaleRow scalesRowSubcritical := Or.inl rfl
  have hrow_coul : IsSignScaleRow scalesRowCoulomb := Or.inr rfl
  have hd_coul : (scalesRowCoulomb.d : ℝ) ≤ 2 - α := by
    have hsubval : (scalesRowSubcritical.d : ℝ) = 73 / 1000 := by
      rw [scalesRowSubcritical_d_eq_subcriticalD]
      norm_num [subcriticalD]
    have hcoulval : (scalesRowCoulomb.d : ℝ) = 0 := by
      rw [scalesRowCoulomb_d_eq_zero]
      norm_num
    linarith
  intro D
  have hsubEv := prediction_good_probability_row_uniform hα hrow_sub hsub
    hbase hframe hχ (D + 1)
  have hcoulEv := prediction_good_probability_row_uniform hα hrow_coul hd_coul
    hbase hframe hχ (D + 1)
  filter_upwards [hsubEv, hcoulEv, eventually_ge_atTop 2] with N hsubN hcoulN hN2
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN1)
  have hNge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  let μ := productLaw f s N
  have hprob_v : IsProbabilityMeasure (vlasovMeasure f s) :=
    isProbabilityMeasure_vlasovMeasure_of_base hbase (profileTimeInterval_subset hs)
  have hprob0 : IsProbabilityMeasure (productLaw f s N) := by
    haveI : IsProbabilityMeasure (vlasovMeasure f s) := hprob_v
    rw [productLaw_eq_pi]
    infer_instance
  haveI : IsProbabilityMeasure μ := by simpa [μ] using hprob0
  let badSub : Set (Config N) :=
    {Z | ¬ PredictionGoodRow 1 α T f χ scalesRowSubcritical flow s N Z}
  let badCoul : Set (Config N) :=
    {Z | ¬ PredictionGoodRow 1 α T f χ scalesRowCoulomb flow s N Z}
  have hsubN' : μ.real badSub ≤ (N : ℝ) ^ (-(D + 1)) := by
    simpa [μ, badSub] using hsubN s hs
  have hcoulN' : μ.real badCoul ≤ (N : ℝ) ^ (-(D + 1)) := by
    simpa [μ, badCoul] using hcoulN s hs
  have hsubset : {Z : Config N | ¬ PredictionGood 1 α T f χ flow s N Z} ⊆
      badSub ∪ badCoul := by
    intro Z hZ
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    apply hZ
    rw [predictionGood_iff_forall_fin2]
    intro r
    fin_cases r
    · change PredictionGoodRow 1 α T f χ (signRowOf 0) flow s N Z
      rw [signRowOf_zero]
      have hmem : Z ∉ badSub := hnot.1
      exact not_not.mp hmem
    · change PredictionGoodRow 1 α T f χ (signRowOf 1) flow s N Z
      rw [signRowOf_one]
      have hmem : Z ∉ badCoul := hnot.2
      exact not_not.mp hmem
  have hfin : μ (badSub ∪ badCoul) ≠ ⊤ := measure_ne_top _ _
  have hmeas_le : μ.real {Z : Config N | ¬ PredictionGood 1 α T f χ flow s N Z} ≤
      μ.real (badSub ∪ badCoul) := measureReal_mono hsubset hfin
  have hunion : μ.real (badSub ∪ badCoul) ≤ μ.real badSub + μ.real badCoul :=
    measureReal_union_le (μ := μ) badSub badCoul
  have hsum : μ.real {Z : Config N | ¬ PredictionGood 1 α T f χ flow s N Z} ≤
      2 * (N : ℝ) ^ (-(D + 1)) := by
    have h := le_trans hmeas_le (le_trans hunion (add_le_add hsubN' hcoulN'))
    have h2 : 2 * (N : ℝ) ^ (-(D + 1)) =
        (N : ℝ) ^ (-(D + 1)) + (N : ℝ) ^ (-(D + 1)) := by ring
    rw [h2]
    exact h
  have h2Ninv : 2 * (N : ℝ)⁻¹ ≤ 1 := by
    have h := (div_le_one hNpos).mpr hNge2
    simpa [div_eq_mul_inv] using h
  have hpow_split : (N : ℝ) ^ (-(D + 1)) =
      (N : ℝ) ^ (-D) * (N : ℝ)⁻¹ := by
    rw [← Real.rpow_neg_one (N : ℝ)]
    rw [← Real.rpow_add hNpos]
    congr 1
    ring
  have hpow_pos : 0 ≤ (N : ℝ) ^ (-D) := Real.rpow_nonneg hNpos.le _
  have hfinalpow : 2 * (N : ℝ) ^ (-(D + 1)) ≤ (N : ℝ) ^ (-D) := by
    rw [hpow_split]
    calc 2 * ((N : ℝ) ^ (-D) * (N : ℝ)⁻¹)
        = (2 * (N : ℝ)⁻¹) * (N : ℝ) ^ (-D) := by ring
      _ ≤ 1 * (N : ℝ) ^ (-D) := mul_le_mul_of_nonneg_right h2Ninv hpow_pos
      _ = (N : ℝ) ^ (-D) := one_mul _
  exact le_trans hsum hfinalpow

theorem transcostBadPart_starBound_of_subcritical_row
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hα : IsRieszExponent α)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) ≤ 2 - α)
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hsub : (scalesRowSubcritical.d : ℝ) ≤ 2 - α) :
    StarBound
      (fun N : ℕ => transcostBadPart α T f χ row flow n s N)
      (fun N : ℕ => transcostBound row N) :=
  transcostBadPart_starBound_of_badProb hbase hχ hα hrow hd hs
    (badProb_both_uniform_of_subcritical_row hbase hframe hχ hα hsub hs)

theorem transcostBadPart_starBound_subcritical_row
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hα : IsRieszExponent α)
    (hd : (scalesRowSubcritical.d : ℝ) ≤ 2 - α)
    (hs : s ∈ Set.Icc (0 : ℝ) T) :
    StarBound
      (fun N : ℕ => transcostBadPart α T f χ scalesRowSubcritical flow n s N)
      (fun N : ℕ => transcostBound scalesRowSubcritical N) :=
  transcostBadPart_starBound_of_subcritical_row hbase hframe hχ hα
    (Or.inl rfl) hd hs hd

theorem transcostBadPart_starBound_of_alpha_le_maxSubcriticalAlpha
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hα : IsRieszExponent α)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) ≤ 2 - α)
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hαmax : α ≤ maxSubcriticalAlpha) :
    StarBound
      (fun N : ℕ => transcostBadPart α T f χ row flow n s N)
      (fun N : ℕ => transcostBound row N) := by
  have hsub : (scalesRowSubcritical.d : ℝ) ≤ 2 - α := by
    rw [scalesRowSubcritical_d_eq_subcriticalD]
    rw [maxSubcriticalAlpha_eq_two_sub_subcriticalD] at hαmax
    linarith
  exact transcostBadPart_starBound_of_subcritical_row hbase hframe hχ hα
    hrow hd hs hsub

end RieszChaos.ProofsB.S11
