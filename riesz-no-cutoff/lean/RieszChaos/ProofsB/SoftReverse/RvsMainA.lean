module

public import RieszChaos.ProofsB.SoftReverse.RvsTruncScale
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.Order.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace RieszChaos.ProofsB

/-- Pointwise estimate: on the good event, `|g_A x − ρ| ≤ ε ρ`. -/
lemma rvs_ratio_pointwise {ε A ρ x : ℝ} (hε : 0 < ε) (hA : Real.exp 2 ≤ A) (hρ : 0 < ρ)
    (h1 : |Real.log ρ - x| ≤ min (ε / 2) 1) (h2 : Real.log ρ ≤ (1 / 2) * Real.log A) :
    |rvsTruncGA A x - ρ| ≤ ε * ρ := by
  have hA0 : 0 < A := lt_of_lt_of_le (Real.exp_pos 2) hA
  have hL : 2 ≤ Real.log A := by
    have := Real.log_le_log (Real.exp_pos 2) hA
    rwa [Real.log_exp] at this
  have hδ1 : min (ε / 2) 1 ≤ 1 := min_le_right _ _
  have hδ2 : min (ε / 2) 1 ≤ ε / 2 := min_le_left _ _
  set t := x - Real.log ρ with ht
  have htabs : |t| ≤ min (ε / 2) 1 := by
    rw [ht, abs_sub_comm]; exact h1
  have hxle : x ≤ Real.log A := by
    have := (abs_le.1 htabs).2
    linarith
  have hexp : Real.exp x ≤ A := by
    calc Real.exp x ≤ Real.exp (Real.log A) := Real.exp_le_exp.2 hxle
      _ = A := Real.exp_log hA0
  have hg : rvsTruncGA A x = Real.exp x :=
    (rvsTruncScale_spec (by linarith [Real.one_le_exp (by norm_num : (0:ℝ) ≤ 2)] : (1 : ℝ) ≤ A)).2.2.1 x hexp
  have hx : Real.exp x = ρ * Real.exp t := by
    rw [ht, show x = Real.log ρ + (x - Real.log ρ) by ring, Real.exp_add, Real.exp_log hρ]
    congr 1
    ring_nf
  rw [hg, hx, show ρ * Real.exp t - ρ = ρ * (Real.exp t - 1) by ring, abs_mul,
    abs_of_pos hρ]
  have h3 : |Real.exp t - 1| ≤ 2 * |t| :=
    Real.abs_exp_sub_one_le (le_trans htabs hδ1)
  have h4 : 2 * |t| ≤ ε := by
    have := htabs
    linarith [min_le_left (ε / 2) 1]
  calc ρ * |Real.exp t - 1| ≤ ρ * ε := mul_le_mul_of_nonneg_left (h3.trans h4) hρ.le
    _ = ε * ρ := by ring

/-- The weighted measure `ρ G`, i.e. `G.withDensity (ofReal ∘ ρ)`. -/
noncomputable def rvsWD {Ω : Type*} [MeasurableSpace Ω] (G : Measure Ω) (ρ : Ω → ℝ) : Measure Ω :=
  G.withDensity fun ω => ENNReal.ofReal (ρ ω)

/-- The weighted measure `F = G.withDensity ρ` is finite when `∫ ρ dG = 1`. -/
lemma rvs_F_finite {Ω : Type*} [MeasurableSpace Ω] (G : Measure Ω) [IsProbabilityMeasure G]
    (ρ : Ω → ℝ) (hρ1 : ∫ ω, ρ ω ∂G = 1) :
    IsFiniteMeasure (rvsWD G ρ) := by
  have hint : Integrable ρ G := by
    by_contra h
    rw [integral_undef h] at hρ1
    norm_num at hρ1
  exact isFiniteMeasure_withDensity_ofReal hint.2

/-- `F` gives no mass to `{ρ = 0}`. -/
lemma rvs_F_null {Ω : Type*} [MeasurableSpace Ω] (G : Measure Ω) (ρ : Ω → ℝ)
    (hρ : Measurable ρ) :
    rvsWD G ρ {ω | ρ ω = 0} = 0 := by
  have hs : MeasurableSet {ω | ρ ω = 0} := hρ (measurableSet_singleton 0)
  unfold rvsWD
  rw [withDensity_apply _ hs]
  have hae : (fun ω => ENNReal.ofReal (ρ ω)) =ᵐ[G.restrict {ω | ρ ω = 0}] fun _ => 0 :=
    (ae_restrict_mem hs).mono fun ω hω => by simp [show ρ ω = 0 from hω]
  rw [lintegral_congr_ae hae, lintegral_zero]

/-- **Ratio lemma (G7c-A).** If `log ρ_j` is close to `X_j` in `F_j`-probability and
`log ρ_j` is not large, then the truncated ratio `g_{A_j}(X_j)` approximates `ρ_j` in
`F_j`-probability, with relative error `ε`. -/
theorem rvs_main_ratio {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
    (G : (j : ℕ) → Measure (Ω j)) [∀ j, IsProbabilityMeasure (G j)]
    (ρ : (j : ℕ) → Ω j → ℝ) (hρ : ∀ j, Measurable (ρ j))
    (hρ0 : ∀ j ω, 0 ≤ ρ j ω) (hρ1 : ∀ j, ∫ ω, ρ j ω ∂(G j) = 1)
    (X : (j : ℕ) → Ω j → ℝ) (A : ℕ → ℝ) (hA : Tendsto A atTop atTop)
    (hlog : ∀ ε > 0, Tendsto (fun j =>
      (rvsWD (G j) (ρ j) {ω | 0 < ρ j ω ∧ ε < |Real.log (ρ j ω) - X j ω|}).toReal) atTop (𝓝 0))
    (hbig : Tendsto (fun j =>
      (rvsWD (G j) (ρ j) {ω | (1 / 2) * Real.log (A j) < Real.log (ρ j ω)}).toReal)
        atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun j =>
      (rvsWD (G j) (ρ j) {ω | ε * ρ j ω < |rvsTruncGA (A j) (X j ω) - ρ j ω|}).toReal)
        atTop (𝓝 0) := by
  intro ε hε
  have hδpos : 0 < min (ε / 2) 1 := lt_min (half_pos hε) one_pos
  have ha := hlog (min (ε / 2) 1) hδpos
  have hevA : ∀ᶠ j in atTop, Real.exp 2 ≤ A j := hA.eventually_ge_atTop _
  have hbound : ∀ᶠ j in atTop,
      (rvsWD (G j) (ρ j) {ω | ε * ρ j ω < |rvsTruncGA (A j) (X j ω) - ρ j ω|}).toReal
        ≤ (rvsWD (G j) (ρ j) {ω | 0 < ρ j ω ∧ min (ε / 2) 1 < |Real.log (ρ j ω) - X j ω|}).toReal
          + (rvsWD (G j) (ρ j) {ω | (1 / 2) * Real.log (A j) < Real.log (ρ j ω)}).toReal := by
    filter_upwards [hevA] with j hj
    haveI := rvs_F_finite (G j) (ρ j) (hρ1 j)
    set F := rvsWD (G j) (ρ j) with hF
    set T1 := {ω | 0 < ρ j ω ∧ min (ε / 2) 1 < |Real.log (ρ j ω) - X j ω|} with hT1
    set T2 := {ω | (1 / 2) * Real.log (A j) < Real.log (ρ j ω)} with hT2
    set T3 := {ω | ρ j ω = 0} with hT3
    have hsub : {ω | ε * ρ j ω < |rvsTruncGA (A j) (X j ω) - ρ j ω|} ⊆ (T1 ∪ T2) ∪ T3 := by
      intro ω hω
      simp only [Set.mem_setOf_eq] at hω
      by_cases hz : ρ j ω = 0
      · exact Or.inr hz
      have hpos : 0 < ρ j ω := lt_of_le_of_ne (hρ0 j ω) (Ne.symm hz)
      by_cases h1 : min (ε / 2) 1 < |Real.log (ρ j ω) - X j ω|
      · exact Or.inl (Or.inl ⟨hpos, h1⟩)
      by_cases h2 : (1 / 2) * Real.log (A j) < Real.log (ρ j ω)
      · exact Or.inl (Or.inr h2)
      exfalso
      have := rvs_ratio_pointwise hε hj hpos (not_lt.1 h1) (not_lt.1 h2)
      linarith
    have hnull : F T3 = 0 := rvs_F_null (G j) (ρ j) (hρ j)
    have hle : F {ω | ε * ρ j ω < |rvsTruncGA (A j) (X j ω) - ρ j ω|} ≤ F T1 + F T2 := by
      calc F {ω | ε * ρ j ω < |rvsTruncGA (A j) (X j ω) - ρ j ω|}
          ≤ F ((T1 ∪ T2) ∪ T3) := measure_mono hsub
        _ ≤ F (T1 ∪ T2) + F T3 := measure_union_le _ _
        _ = F (T1 ∪ T2) := by rw [hnull, add_zero]
        _ ≤ F T1 + F T2 := measure_union_le _ _
    have hfin : F T1 + F T2 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩
    calc (F {ω | ε * ρ j ω < |rvsTruncGA (A j) (X j ω) - ρ j ω|}).toReal
        ≤ (F T1 + F T2).toReal := ENNReal.toReal_mono hfin hle
      _ = (F T1).toReal + (F T2).toReal := ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)
  have hlim : Tendsto (fun j =>
      (rvsWD (G j) (ρ j) {ω | 0 < ρ j ω ∧ min (ε / 2) 1 < |Real.log (ρ j ω) - X j ω|}).toReal
        + (rvsWD (G j) (ρ j) {ω | (1 / 2) * Real.log (A j) < Real.log (ρ j ω)}).toReal)
      atTop (𝓝 0) := by
    simpa using ha.add hbig
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ hbound
  filter_upwards with j
  exact ENNReal.toReal_nonneg

end RieszChaos.ProofsB
