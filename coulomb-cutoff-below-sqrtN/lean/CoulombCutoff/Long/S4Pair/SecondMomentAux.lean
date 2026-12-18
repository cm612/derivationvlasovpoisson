module

public import CoulombCutoff.Long.S4Pair.CommonLabel

/-!
# rev3 §4.6: generic pieces of `conditional_second_moment` (node B.4.13)

Pieces of the reduction of `conditional_second_moment` (rev3 L1364-1446; = rev4 A.S4.19-21) to
per-colouring estimates:
* `measure_card_filter_lt_le`: Fubini–Markov on a finite colour space, counting form, for
  arbitrary (not necessarily measurable) bad sets (measurable hulls), as rev4
  `measure_lt_colour_measure_le`: if every slice has measure `≤ δ`, the set of configurations for
  which more than `η` colourings are bad has measure `≤ #colourings · δ/η`;
* `second_moment_numerics`: `2 N^{20} e^{-(A+2)p} ≤ e^{-Ap}` for large `N` (`p ≥ N^{κ/168}`).

Main declarations: `measure_card_filter_lt_le`, `second_moment_numerics`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open scoped ENNReal

open Classical in
/-- **Fubini–Markov on a finite colour space, counting form** (rev3 L1442-1446: "by Fubini and
Markov the fraction of colourings for which the estimates fail is at most `N^{-20}` outside an
exception"; rev4 `measure_lt_colour_measure_le`): for any sets `B ξ` (outer measure) with
`ν (B ξ) ≤ δ`, `ν {Z : η < #{ξ : Z ∈ B ξ}} ≤ #ι · δ / η`. -/
theorem measure_card_filter_lt_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (ν : Measure Ω) (B : ι → Set Ω) (δ η : ℝ≥0∞) (hδ : ∀ ξ, ν (B ξ) ≤ δ) (hη0 : η ≠ 0)
    (hηtop : η ≠ ⊤) :
    ν {Z | η < ((Finset.univ.filter fun ξ => Z ∈ B ξ).card : ℝ≥0∞)} ≤
      (Fintype.card ι : ℝ≥0∞) * δ / η := by
  classical
  set B' : ι → Set Ω := fun ξ => toMeasurable ν (B ξ) with hB'
  have hB'm : ∀ ξ, MeasurableSet (B' ξ) := fun ξ => measurableSet_toMeasurable ν _
  set F : Ω → ℝ≥0∞ := fun Z => ∑ ξ, (B' ξ).indicator 1 Z with hF
  have hFm : Measurable F :=
    Finset.measurable_sum _ fun ξ _ => measurable_one.indicator (hB'm ξ)
  have hcard : ∀ Z, ((Finset.univ.filter fun ξ => Z ∈ B ξ).card : ℝ≥0∞) ≤ F Z := by
    intro Z
    calc ((Finset.univ.filter fun ξ => Z ∈ B ξ).card : ℝ≥0∞)
        = ∑ ξ, (B ξ).indicator (1 : Ω → ℝ≥0∞) Z := by
          rw [Finset.card_filter]
          push_cast
          refine Finset.sum_congr rfl fun ξ _ => ?_
          by_cases h : Z ∈ B ξ <;> simp [h]
      _ ≤ F Z := Finset.sum_le_sum fun ξ _ =>
          Set.indicator_le_indicator_of_subset (subset_toMeasurable ν _) (fun _ => bot_le) Z
  have hint : ∫⁻ Z, F Z ∂ν ≤ (Fintype.card ι : ℝ≥0∞) * δ := by
    rw [hF, lintegral_finsetSum _ fun ξ _ => measurable_one.indicator (hB'm ξ)]
    calc ∑ ξ, ∫⁻ Z, (B' ξ).indicator 1 Z ∂ν = ∑ ξ, ν (B ξ) := by
          refine Finset.sum_congr rfl fun ξ _ => ?_
          rw [lintegral_indicator_one (hB'm ξ), hB', measure_toMeasurable]
      _ ≤ ∑ _ξ : ι, δ := Finset.sum_le_sum fun ξ _ => hδ ξ
      _ = (Fintype.card ι : ℝ≥0∞) * δ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc ν {Z | η < ((Finset.univ.filter fun ξ => Z ∈ B ξ).card : ℝ≥0∞)}
      ≤ ν {Z | η ≤ F Z} := measure_mono fun Z hZ => (le_of_lt hZ).trans (hcard Z)
    _ ≤ (∫⁻ Z, F Z ∂ν) / η := meas_ge_le_lintegral_div hFm.aemeasurable hη0 hηtop
    _ ≤ (Fintype.card ι : ℝ≥0∞) * δ / η := by gcongr

/-- **Numerology of the colouring step** (rev3 L1442-1446): for `A ≥ 1` and `N` large,
`2 N^{20} e^{-(A+2)p} ≤ e^{-Ap}` (`20 log N ≤ N^{κ/168} ≤ p`, `p ≥ 1 ≥ log 2`). -/
theorem second_moment_numerics {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : 0 < κ) (A : ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      2 * (N : ℝ) ^ (20 : ℝ) * Real.exp (-((A + 2) * pLong β κ N)) ≤
        Real.exp (-(A * pLong β κ N)) := by
  have hs : 0 < κ / 168 := by positivity
  have hlo := (isLittleO_log_rpow_atTop hs).bound (c := 1 / 20) (by norm_num)
  have h2 := tendsto_natCast_atTop_atTop.eventually hlo
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 h2
  refine ⟨max N₁ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNone : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hb := hN₁ N ((le_max_left _ _).trans hN)
  have hp := rowgood_rpow_le_pLong hβ hκ hN1
  set p := pLong β κ N with hpdef
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hNone
  have hrp : 0 ≤ (N : ℝ) ^ (κ / 168) := Real.rpow_nonneg hNpos.le _
  rw [Real.norm_of_nonneg hlogN, Real.norm_of_nonneg hrp] at hb
  have h20 : 20 * Real.log N ≤ p := by linarith
  have hp1 : 1 ≤ p := le_trans (Real.one_le_rpow hNone hs.le) hp
  have hlog2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  -- `2 N^{20} ≤ e^{2p}`
  have hkey : 2 * (N : ℝ) ^ (20 : ℝ) ≤ Real.exp (2 * p) := by
    have e1 : 2 * (N : ℝ) ^ (20 : ℝ) = Real.exp (Real.log 2 + 20 * Real.log N) := by
      rw [Real.exp_add, Real.exp_log (by norm_num), Real.rpow_def_of_pos hNpos]
      ring_nf
    rw [e1]
    exact Real.exp_le_exp.2 (by linarith)
  calc 2 * (N : ℝ) ^ (20 : ℝ) * Real.exp (-((A + 2) * p))
      ≤ Real.exp (2 * p) * Real.exp (-((A + 2) * p)) :=
        mul_le_mul_of_nonneg_right hkey (Real.exp_pos _).le
    _ = Real.exp (-(A * p)) := by rw [← Real.exp_add]; ring_nf

end CoulombCutoff
