module
public import RepulsiveChaos.Setting.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal

open scoped Classical in
/-- (VT7) Union over polynomially-in-`exp` many lists, Markov over colourings (`bad_colour_fraction` with `ε = N^{-100}`): if every `B κ S` has probability `≤ ε₁` then
outside a set of measure `≤ #lists · N^{100} ε₁` every list has fewer than `N^{-100} 2^N` bad colourings. -/
theorem colour_lists_union {N : ℕ} (hN : 1 ≤ N) (μ : Measure (Config N)) [IsProbabilityMeasure μ]
    (B : (Fin N → Bool) → Finset (Fin N) → Set (Config N)) (hB : ∀ κ S, MeasurableSet (B κ S))
    (lists : Finset (Finset (Fin N))) (ε₁ : ℝ) (hε₁ : 0 ≤ ε₁)
    (hprob : ∀ κ, ∀ S ∈ lists, μ (B κ S) ≤ ENNReal.ofReal ε₁) :
    ∃ G : Set (Config N), MeasurableSet G ∧
      μ Gᶜ ≤ ENNReal.ofReal ((lists.card:ℝ)*(N:ℝ)^100*ε₁) ∧
      ∀ Z ∈ G, ∀ S ∈ lists,
        (((Finset.univ.filter (fun κ : Fin N → Bool => Z ∈ B κ S)).card : ℝ)) <
          (N:ℝ)^(-100:ℤ)*2^N := by
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN
  set c : ℝ := (N:ℝ)^(-100:ℤ)*2^N with hc_def
  have hcpos : 0 < c := mul_pos (zpow_pos hNpos _) (by positivity)
  have hzk : (N:ℝ)^(-100:ℤ) * (N:ℝ)^100 = 1 := by
    rw [zpow_neg]; norm_num
    exact inv_mul_cancel₀ (pow_ne_zero _ hNpos.ne')
  -- ENNReal counting function of the colourings for a list `S`
  let F : Finset (Fin N) → Config N → ℝ≥0∞ := fun S Z =>
    ∑ κ : Fin N → Bool, (B κ S).indicator (1 : Config N → ℝ≥0∞) Z
  have hFmeas : ∀ S, Measurable (F S) := fun S =>
    Finset.measurable_sum _ (fun κ _ => (measurable_one).indicator (hB κ S))
  have hHmeas : ∀ S, MeasurableSet {Z | ENNReal.ofReal c ≤ F S Z} := fun S =>
    measurableSet_le measurable_const (hFmeas S)
  -- Markov bound on each list
  have hMarkov : ∀ S ∈ lists, μ {Z | ENNReal.ofReal c ≤ F S Z} ≤ ENNReal.ofReal ((N:ℝ)^100*ε₁) := by
    intro S hS
    have hint : ∫⁻ Z, F S Z ∂μ ≤ ENNReal.ofReal ((2:ℝ)^N * ε₁) := by
      simp only [F]
      rw [lintegral_finsetSum _ (fun κ _ => (measurable_one).indicator (hB κ S))]
      simp_rw [lintegral_indicator_one (hB _ S)]
      calc ∑ κ : Fin N → Bool, μ (B κ S) ≤ ∑ κ : Fin N → Bool, ENNReal.ofReal ε₁ :=
            Finset.sum_le_sum (fun κ _ => hprob κ S hS)
        _ = ENNReal.ofReal ((2:ℝ)^N * ε₁) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
            simp
    have hmk := mul_meas_ge_le_lintegral₀ (μ := μ) (hFmeas S).aemeasurable (ENNReal.ofReal c)
    have hsplit : ENNReal.ofReal ((2:ℝ)^N * ε₁) = ENNReal.ofReal c * ENNReal.ofReal ((N:ℝ)^100*ε₁) := by
      rw [← ENNReal.ofReal_mul hcpos.le]
      congr 1
      rw [hc_def]
      have : (N:ℝ)^(-100:ℤ) * 2^N * ((N:ℝ)^100*ε₁) = 2^N*ε₁ * ((N:ℝ)^(-100:ℤ) * (N:ℝ)^100) := by ring
      rw [this, hzk, mul_one]
    have hle : ENNReal.ofReal c * μ {Z | ENNReal.ofReal c ≤ F S Z} ≤
        ENNReal.ofReal c * ENNReal.ofReal ((N:ℝ)^100*ε₁) := by
      rw [← hsplit]
      exact hmk.trans hint
    have h0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hcpos).ne'
    have hle' : μ {Z | ENNReal.ofReal c ≤ F S Z} * ENNReal.ofReal c ≤
        ENNReal.ofReal ((N:ℝ)^100*ε₁) * ENNReal.ofReal c := by
      calc μ {Z | ENNReal.ofReal c ≤ F S Z} * ENNReal.ofReal c
          = ENNReal.ofReal c * μ {Z | ENNReal.ofReal c ≤ F S Z} := mul_comm _ _
        _ ≤ ENNReal.ofReal c * ENNReal.ofReal ((N:ℝ)^100*ε₁) := hle
        _ = ENNReal.ofReal ((N:ℝ)^100*ε₁) * ENNReal.ofReal c := mul_comm _ _
    exact (ENNReal.mul_le_mul_iff_left h0 ENNReal.ofReal_ne_top).mp hle'
  refine ⟨(⋃ S ∈ lists, {Z | ENNReal.ofReal c ≤ F S Z})ᶜ, ?_, ?_, ?_⟩
  · exact (Finset.measurableSet_biUnion lists (fun S _ => hHmeas S)).compl
  · rw [compl_compl]
    refine (measure_biUnion_finset_le lists _).trans ?_
    calc ∑ S ∈ lists, μ {Z | ENNReal.ofReal c ≤ F S Z}
        ≤ ∑ S ∈ lists, ENNReal.ofReal ((N:ℝ)^100*ε₁) := Finset.sum_le_sum hMarkov
      _ = ENNReal.ofReal ((lists.card:ℝ)*(N:ℝ)^100*ε₁) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
  · intro Z hZ S hS
    have hnot : ¬ ENNReal.ofReal c ≤ F S Z := by
      intro h
      exact hZ (Set.mem_biUnion hS h)
    have hcount : F S Z = ((Finset.univ.filter (fun κ : Fin N → Bool => Z ∈ B κ S)).card : ℝ≥0∞) := by
      simp only [F, Set.indicator_apply, Pi.one_apply]
      rw [Finset.sum_boole]
    rw [hcount, ← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hnot
    exact not_le.mp hnot

end RepulsiveChaos
