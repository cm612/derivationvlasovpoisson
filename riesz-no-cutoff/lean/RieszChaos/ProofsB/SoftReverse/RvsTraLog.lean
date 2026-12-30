module

public import RieszChaos.ProofsB.SoftReverse.RvsMainA
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace RieszChaos.ProofsB

/-- Chebyshev bound for a square-integrable difference `D`. -/
lemma rvsTra_cheb {Ω : Type*} [MeasurableSpace Ω] (G : Measure Ω) [IsProbabilityMeasure G]
    (D : Ω → ℝ) (hD2 : Integrable (fun ω => D ω ^ 2) G)
    {δ : ℝ} (hδ : 0 < δ) :
    G {ω | δ < |D ω|} ≤ ENNReal.ofReal (4 / δ ^ 2 * ∫ ω, D ω ^ 2 ∂G) := by
  have hsub : {ω | δ < |D ω|} ⊆ {ω | δ ^ 2 / 4 ≤ D ω ^ 2} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    have h1 : δ * δ < |D ω| * |D ω| := mul_self_lt_mul_self hδ.le hω
    nlinarith [sq_abs (D ω)]
  have hcheb := mul_meas_ge_le_integral_of_nonneg (μ := G) (f := fun ω => D ω ^ 2)
    (ae_of_all _ fun ω => sq_nonneg _) hD2 (δ ^ 2 / 4)
  have hpos : 0 < δ ^ 2 / 4 := by positivity
  have h2 : G.real {ω | δ ^ 2 / 4 ≤ D ω ^ 2} ≤ 4 / δ ^ 2 * ∫ ω, D ω ^ 2 ∂G := by
    have e : 4 / δ ^ 2 * ∫ ω, D ω ^ 2 ∂G = (∫ ω, D ω ^ 2 ∂G) / (δ ^ 2 / 4) := by
      field_simp
    rw [e, le_div_iff₀ hpos]
    linarith [hcheb]
  calc G {ω | δ < |D ω|} ≤ G {ω | δ ^ 2 / 4 ≤ D ω ^ 2} := measure_mono hsub
    _ = ENNReal.ofReal (G.real {ω | δ ^ 2 / 4 ≤ D ω ^ 2}) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ ENNReal.ofReal (4 / δ ^ 2 * ∫ ω, D ω ^ 2 ∂G) := ENNReal.ofReal_le_ofReal h2

/-- **Log-scale transfer.** If `F j = G j.withDensity ρ j` gives vanishing mass to
`{(1/40) log N j < log ρ j}` and the weighted error `Y j` is close to `X j` in `L²(G j)` at
rate `(N j)⁻¹`, then the weighted tail of `log ρ j - X j` vanishes as well. -/
theorem rvs_tra_log {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
    (G : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (G j)]
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (ρ : ∀ j, Ω j → ℝ) (hρm : ∀ j, Measurable (ρ j)) (hρ0 : ∀ j ω, 0 ≤ ρ j ω)
    (hρ1 : ∀ j, ∫ ω, ρ j ω ∂(G j) = 1)
    (Y X : ∀ j, Ω j → ℝ) (hYm : ∀ j, Measurable (Y j)) (hXm : ∀ j, Measurable (X j))
    (hX2 : ∀ j, Integrable (fun ω => (Y j ω - X j ω) ^ 2) (G j))
    (hXY : ∀ j, ∫ ω, (Y j ω - X j ω) ^ 2 ∂(G j) ≤ ((N j : ℝ))⁻¹)
    (hC : Tendsto (fun j => rvsWD (G j) (ρ j)
      {ω | (1 / 40 : ℝ) * Real.log (N j) < Real.log (ρ j ω)}) atTop (𝓝 0))
    (hY : ∀ ε : ℝ, 0 < ε → Tendsto (fun j => rvsWD (G j) (ρ j)
      {ω | 0 < ρ j ω ∧ ε < |Real.log (ρ j ω) - Y j ω|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun j => rvsWD (G j) (ρ j)
      {ω | 0 < ρ j ω ∧ ε < |Real.log (ρ j ω) - X j ω|}) atTop (𝓝 0) := by
  intro ε hε
  have hδ : 0 < ε / 2 := by positivity
  -- the bound sequence `M_j · 4/(ε/2)² · N_j⁻¹` with `M_j = N_j^{1/40}`
  have hgT : Tendsto (fun j => Real.exp ((1 / 40 : ℝ) * Real.log (N j))
      * (4 / (ε / 2) ^ 2 * ((N j : ℝ))⁻¹)) atTop (𝓝 0) := by
    have hev : ∀ᶠ j in atTop, Real.exp ((1 / 40 : ℝ) * Real.log (N j))
        * (4 / (ε / 2) ^ 2 * ((N j : ℝ))⁻¹)
        = 4 / (ε / 2) ^ 2 * Real.exp (-((39 / 40 : ℝ) * Real.log (N j))) := by
      filter_upwards [hN.eventually_ge_atTop 1] with j hj
      have hpos : (0 : ℝ) < N j := by exact_mod_cast hj
      have hinv : ((N j : ℝ))⁻¹ = Real.exp (-Real.log (N j)) := by
        rw [Real.exp_neg, Real.exp_log hpos]
      have hsplit : Real.exp ((1 / 40 : ℝ) * Real.log (N j)) * ((N j : ℝ))⁻¹
          = Real.exp (-((39 / 40 : ℝ) * Real.log (N j))) := by
        rw [hinv, ← Real.exp_add]
        congr 1
        ring
      rw [mul_left_comm, hsplit]
    have hlog : Tendsto (fun j => (39 / 40 : ℝ) * Real.log (N j)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num)
        (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN))
    have hexp : Tendsto (fun j => Real.exp (-((39 / 40 : ℝ) * Real.log (N j)))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hlog
    have hfin := (tendsto_const_nhds (x := 4 / (ε / 2) ^ 2)).mul hexp
    rw [mul_zero] at hfin
    exact hfin.congr' (EventuallyEq.symm hev)
  -- pointwise inclusion and the measure bound
  have hbound : ∀ j, rvsWD (G j) (ρ j) {ω | 0 < ρ j ω ∧ ε < |Real.log (ρ j ω) - X j ω|}
      ≤ rvsWD (G j) (ρ j) {ω | 0 < ρ j ω ∧ ε / 2 < |Real.log (ρ j ω) - Y j ω|}
        + rvsWD (G j) (ρ j) {ω | (1 / 40 : ℝ) * Real.log (N j) < Real.log (ρ j ω)}
        + ENNReal.ofReal (Real.exp ((1 / 40 : ℝ) * Real.log (N j))
            * (4 / (ε / 2) ^ 2 * ((N j : ℝ))⁻¹)) := by
    intro j
    have hsub : {ω | 0 < ρ j ω ∧ ε < |Real.log (ρ j ω) - X j ω|}
        ⊆ ({ω | 0 < ρ j ω ∧ ε / 2 < |Real.log (ρ j ω) - Y j ω|}
          ∪ {ω | (1 / 40 : ℝ) * Real.log (N j) < Real.log (ρ j ω)})
          ∪ {ω | ε / 2 < |Y j ω - X j ω| ∧ ρ j ω ≤ Real.exp ((1 / 40 : ℝ) * Real.log (N j))} := by
      intro ω hω
      obtain ⟨h0, h1⟩ := hω
      by_cases hc : (1 / 40 : ℝ) * Real.log (N j) < Real.log (ρ j ω)
      · exact Or.inl (Or.inr hc)
      · push_neg at hc
        have hρle : ρ j ω ≤ Real.exp ((1 / 40 : ℝ) * Real.log (N j)) := by
          calc ρ j ω = Real.exp (Real.log (ρ j ω)) := (Real.exp_log h0).symm
            _ ≤ _ := Real.exp_le_exp.mpr hc
        by_cases hyx : ε / 2 < |Y j ω - X j ω|
        · exact Or.inr ⟨hyx, hρle⟩
        · push_neg at hyx
          refine Or.inl (Or.inl ⟨h0, ?_⟩)
          have e : Real.log (ρ j ω) - X j ω
              = (Real.log (ρ j ω) - Y j ω) + (Y j ω - X j ω) := by ring
          have htri := abs_add_le (Real.log (ρ j ω) - Y j ω) (Y j ω - X j ω)
          rw [← e] at htri
          linarith
    have hBm : MeasurableSet {ω | ε / 2 < |Y j ω - X j ω|} :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp ((hYm j).sub (hXm j)))
    have hDm : MeasurableSet {ω | ε / 2 < |Y j ω - X j ω|
        ∧ ρ j ω ≤ Real.exp ((1 / 40 : ℝ) * Real.log (N j))} :=
      hBm.inter (measurableSet_le (hρm j) measurable_const)
    have hFD : rvsWD (G j) (ρ j) {ω | ε / 2 < |Y j ω - X j ω|
        ∧ ρ j ω ≤ Real.exp ((1 / 40 : ℝ) * Real.log (N j))}
        ≤ ENNReal.ofReal (Real.exp ((1 / 40 : ℝ) * Real.log (N j))
            * (4 / (ε / 2) ^ 2 * ((N j : ℝ))⁻¹)) := by
      unfold rvsWD
      rw [withDensity_apply _ hDm]
      have hM0 : (0 : ℝ) ≤ Real.exp ((1 / 40 : ℝ) * Real.log (N j)) := (Real.exp_pos _).le
      calc ∫⁻ ω in {ω | ε / 2 < |Y j ω - X j ω|
            ∧ ρ j ω ≤ Real.exp ((1 / 40 : ℝ) * Real.log (N j))}, ENNReal.ofReal (ρ j ω) ∂(G j)
          ≤ ∫⁻ ω in {ω | ε / 2 < |Y j ω - X j ω|
            ∧ ρ j ω ≤ Real.exp ((1 / 40 : ℝ) * Real.log (N j))},
              ENNReal.ofReal (Real.exp ((1 / 40 : ℝ) * Real.log (N j))) ∂(G j) :=
            setLIntegral_mono' hDm fun ω (hω : ω ∈ {ω | ε / 2 < |Y j ω - X j ω|
            ∧ ρ j ω ≤ Real.exp ((1 / 40 : ℝ) * Real.log (N j))}) => ENNReal.ofReal_le_ofReal hω.2
        _ = ENNReal.ofReal (Real.exp ((1 / 40 : ℝ) * Real.log (N j)))
              * G j {ω | ε / 2 < |Y j ω - X j ω|
            ∧ ρ j ω ≤ Real.exp ((1 / 40 : ℝ) * Real.log (N j))} := setLIntegral_const _ _
        _ ≤ ENNReal.ofReal (Real.exp ((1 / 40 : ℝ) * Real.log (N j)))
              * G j {ω | ε / 2 < |Y j ω - X j ω|} := by
            gcongr
            exact And.left
        _ ≤ ENNReal.ofReal (Real.exp ((1 / 40 : ℝ) * Real.log (N j)))
              * ENNReal.ofReal (4 / (ε / 2) ^ 2 * ((N j : ℝ))⁻¹) := by
            gcongr
            refine le_trans (rvsTra_cheb (G j) (fun ω => Y j ω - X j ω) (hX2 j) hδ)
              (ENNReal.ofReal_le_ofReal ?_)
            exact mul_le_mul_of_nonneg_left (hXY j) (by positivity)
        _ = ENNReal.ofReal (Real.exp ((1 / 40 : ℝ) * Real.log (N j))
            * (4 / (ε / 2) ^ 2 * ((N j : ℝ))⁻¹)) := (ENNReal.ofReal_mul hM0).symm
    have hu1 := measure_union_le (μ := rvsWD (G j) (ρ j))
      ({ω | 0 < ρ j ω ∧ ε / 2 < |Real.log (ρ j ω) - Y j ω|}
        ∪ {ω | (1 / 40 : ℝ) * Real.log (N j) < Real.log (ρ j ω)})
      {ω | ε / 2 < |Y j ω - X j ω| ∧ ρ j ω ≤ Real.exp ((1 / 40 : ℝ) * Real.log (N j))}
    have hu2 := measure_union_le (μ := rvsWD (G j) (ρ j))
      {ω | 0 < ρ j ω ∧ ε / 2 < |Real.log (ρ j ω) - Y j ω|}
      {ω | (1 / 40 : ℝ) * Real.log (N j) < Real.log (ρ j ω)}
    calc rvsWD (G j) (ρ j) {ω | 0 < ρ j ω ∧ ε < |Real.log (ρ j ω) - X j ω|}
        ≤ rvsWD (G j) (ρ j) (({ω | 0 < ρ j ω ∧ ε / 2 < |Real.log (ρ j ω) - Y j ω|}
          ∪ {ω | (1 / 40 : ℝ) * Real.log (N j) < Real.log (ρ j ω)})
          ∪ {ω | ε / 2 < |Y j ω - X j ω| ∧ ρ j ω ≤ Real.exp ((1 / 40 : ℝ) * Real.log (N j))}) :=
          measure_mono hsub
      _ ≤ rvsWD (G j) (ρ j) ({ω | 0 < ρ j ω ∧ ε / 2 < |Real.log (ρ j ω) - Y j ω|}
          ∪ {ω | (1 / 40 : ℝ) * Real.log (N j) < Real.log (ρ j ω)})
          + rvsWD (G j) (ρ j) {ω | ε / 2 < |Y j ω - X j ω|
            ∧ ρ j ω ≤ Real.exp ((1 / 40 : ℝ) * Real.log (N j))} := hu1
      _ ≤ (rvsWD (G j) (ρ j) {ω | 0 < ρ j ω ∧ ε / 2 < |Real.log (ρ j ω) - Y j ω|}
          + rvsWD (G j) (ρ j) {ω | (1 / 40 : ℝ) * Real.log (N j) < Real.log (ρ j ω)})
          + rvsWD (G j) (ρ j) {ω | ε / 2 < |Y j ω - X j ω|
            ∧ ρ j ω ≤ Real.exp ((1 / 40 : ℝ) * Real.log (N j))} := add_le_add hu2 le_rfl
      _ ≤ _ := add_le_add le_rfl hFD
  have hsum : Tendsto (fun j => rvsWD (G j) (ρ j)
      {ω | 0 < ρ j ω ∧ ε / 2 < |Real.log (ρ j ω) - Y j ω|}
      + rvsWD (G j) (ρ j) {ω | (1 / 40 : ℝ) * Real.log (N j) < Real.log (ρ j ω)}
      + ENNReal.ofReal (Real.exp ((1 / 40 : ℝ) * Real.log (N j))
          * (4 / (ε / 2) ^ 2 * ((N j : ℝ))⁻¹))) atTop (𝓝 0) := by
    have := ((hY (ε / 2) hδ).add hC).add (ENNReal.tendsto_ofReal hgT)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall hbound)

end RieszChaos.ProofsB
