module

public import VPFPChaos.Infra.Entropy.DonskerVaradhan
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Lower semicontinuity of relative entropy

* `klDiv_le_of_weak_limit`: if probability measures `μ n` converge weakly to `μ`,
  `KL(μ n | ν) ≤ c n` and `c n → c`, then `KL(μ | ν) ≤ ofReal c`.
* `klDiv_law_le_of_tendstoInMeasure`: the same for the laws `P.map (X n)`, `P.map Y`, when
  `X n → Y` in `P`-probability (`TendstoInMeasure`) on a metric Borel space.

Both follow from the Donsker-Varadhan bound `klDiv_le_of_bcf` and the Gibbs inequality.
-/

@[expose] public section

namespace VPFPChaos

open MeasureTheory InformationTheory Filter Topology
open scoped ENNReal

/-- **Lower semicontinuity of relative entropy under weak convergence.** -/
theorem klDiv_le_of_weak_limit {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [BorelSpace E] {μs : ℕ → Measure E} [∀ n, IsProbabilityMeasure (μs n)]
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hw : ∀ f : BoundedContinuousFunction E ℝ,
      Tendsto (fun n => ∫ x, f x ∂(μs n)) atTop (𝓝 (∫ x, f x ∂μ)))
    {c : ℕ → ℝ} {c0 : ℝ} (hc : Tendsto c atTop (𝓝 c0))
    (hK : ∀ n, klDiv (μs n) ν ≤ ENNReal.ofReal (c n)) :
    klDiv μ ν ≤ ENNReal.ofReal c0 := by
  have hbd : ∀ f : BoundedContinuousFunction E ℝ,
      ∫ x, f x ∂μ ≤ max c0 0 + Real.log (∫ x, Real.exp (f x) ∂ν) := by
    intro f
    have hb : ∀ n, ∫ x, f x ∂(μs n) ≤ max (c n) 0 + Real.log (∫ x, Real.exp (f x) ∂ν) := by
      intro n
      have hfin : klDiv (μs n) ν ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hK n)
      have hV : ∀ x, |f x| ≤ ‖f‖ := fun x => by
        rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm x
      have hg := gibbs_le (μ := μs n) (ν := ν) f.continuous.measurable hV hfin
      have htoReal : (klDiv (μs n) ν).toReal ≤ max (c n) 0 :=
        ENNReal.toReal_le_of_le_ofReal (le_max_right _ _)
          ((hK n).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
      linarith
    have hlim : Tendsto (fun n => max (c n) 0 + Real.log (∫ x, Real.exp (f x) ∂ν)) atTop
        (𝓝 (max c0 0 + Real.log (∫ x, Real.exp (f x) ∂ν))) :=
      (hc.max tendsto_const_nhds).add tendsto_const_nhds
    exact le_of_tendsto_of_tendsto' (hw f) hlim hb
  have h := klDiv_le_of_bcf (C := max c0 0) (le_max_right _ _) hbd
  rcases le_total 0 c0 with h0 | h0
  · rw [max_eq_left h0] at h
    exact h
  · rw [max_eq_right h0, ENNReal.ofReal_zero] at h
    rw [ENNReal.ofReal_of_nonpos h0]
    exact h

/-- **Lower semicontinuity of the law-level relative entropy under convergence in probability.**
If `X n → Y` in probability, `KL(law X n | ν) ≤ c n` and `c n → c`, then `KL(law Y | ν) ≤ ofReal c`. -/
theorem klDiv_law_le_of_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [BorelSpace E] {X : ℕ → Ω → E} {Y : Ω → E} (hX : ∀ n, Measurable (X n)) (hY : Measurable Y)
    (hconv : TendstoInMeasure P X atTop Y) {ν : Measure E} [IsProbabilityMeasure ν]
    {c : ℕ → ℝ} {c0 : ℝ} (hc : Tendsto c atTop (𝓝 c0))
    (hK : ∀ n, klDiv (P.map (X n)) ν ≤ ENNReal.ofReal (c n)) :
    klDiv (P.map Y) ν ≤ ENNReal.ofReal c0 := by
  -- weak convergence of the laws: integrals of bounded continuous functions converge
  have hw : ∀ f : BoundedContinuousFunction E ℝ,
      Tendsto (fun n => ∫ x, f x ∂(P.map (X n))) atTop (𝓝 (∫ x, f x ∂(P.map Y))) := by
    intro f
    have hmap : ∀ n, ∫ x, f x ∂(P.map (X n)) = ∫ ω, f (X n ω) ∂P := fun n =>
      integral_map (hX n).aemeasurable f.continuous.measurable.aestronglyMeasurable
    have hmapY : ∫ x, f x ∂(P.map Y) = ∫ ω, f (Y ω) ∂P :=
      integral_map hY.aemeasurable f.continuous.measurable.aestronglyMeasurable
    rw [hmapY, show (fun n => ∫ x, f x ∂(P.map (X n))) = fun n => ∫ ω, f (X n ω) ∂P from
      funext hmap]
    apply tendsto_of_subseq_tendsto
    intro ns hns
    have hsub : TendstoInMeasure P (fun k => X (ns k)) atTop Y := by
      intro ε hε
      exact (hconv ε hε).comp hns
    obtain ⟨ms, _, hae⟩ := hsub.exists_seq_tendsto_ae
    refine ⟨ms, ?_⟩
    exact tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun k => (f.continuous.measurable.comp (hX _)).aestronglyMeasurable)
      (integrable_const _) (fun k => ae_of_all _ fun ω => f.norm_coe_le_norm _)
      (hae.mono fun ω hω => (f.continuous.tendsto _).comp hω)
  exact klDiv_le_of_weak_limit (μs := fun n => P.map (X n)) hw hc hK

/-- Auxiliary to `klDiv_law_le_of_tendstoInMeasure_pair`: integrals of a bounded continuous
function against the laws `P.map (X n)` converge to the integral against `P.map Y` when
`X n → Y` in probability. -/
theorem tendsto_integral_map_of_tendstoInMeasure_aux {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {X : ℕ → Ω → E} {Y : Ω → E}
    (hX : ∀ n, Measurable (X n)) (hY : Measurable Y) (hconv : TendstoInMeasure P X atTop Y)
    (f : BoundedContinuousFunction E ℝ) :
    Tendsto (fun n => ∫ x, f x ∂(P.map (X n))) atTop (𝓝 (∫ x, f x ∂(P.map Y))) := by
  have hmap : ∀ n, ∫ x, f x ∂(P.map (X n)) = ∫ ω, f (X n ω) ∂P := fun n =>
    integral_map (hX n).aemeasurable f.continuous.measurable.aestronglyMeasurable
  have hmapY : ∫ x, f x ∂(P.map Y) = ∫ ω, f (Y ω) ∂P :=
    integral_map hY.aemeasurable f.continuous.measurable.aestronglyMeasurable
  rw [hmapY, show (fun n => ∫ x, f x ∂(P.map (X n))) = fun n => ∫ ω, f (X n ω) ∂P from
    funext hmap]
  apply tendsto_of_subseq_tendsto
  intro ns hns
  have hsub : TendstoInMeasure P (fun k => X (ns k)) atTop Y := by
    intro ε hε
    exact (hconv ε hε).comp hns
  obtain ⟨ms, _, hae⟩ := hsub.exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  exact tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    (fun k => (f.continuous.measurable.comp (hX _)).aestronglyMeasurable)
    (integrable_const _) (fun k => ae_of_all _ fun ω => f.norm_coe_le_norm _)
    (hae.mono fun ω hω => (f.continuous.tendsto _).comp hω)

/-- The bounded continuous function `x ↦ exp (f x)` (auxiliary to
`klDiv_law_le_of_tendstoInMeasure_pair`). -/
noncomputable def expBcfAux {E : Type*} [TopologicalSpace E]
    (f : BoundedContinuousFunction E ℝ) : BoundedContinuousFunction E ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => Real.exp (f x))
    (Real.continuous_exp.comp f.continuous) (Real.exp ‖f‖) fun x => by
      have h1 : ‖f x‖ ≤ ‖f‖ := f.norm_coe_le_norm x
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [Real.norm_eq_abs] at h1
      exact Real.exp_le_exp.2 ((le_abs_self _).trans h1)

/-- **Pair lower semicontinuity of the relative entropy under convergence in probability.**
If `X n → Y` in `P₁`-probability and `X' n → Y'` in `P₂`-probability, and
`KL(law X n | law X' n) ≤ c n` with `c n → c0`, then `KL(law Y | law Y') ≤ ofReal c0`. -/
theorem klDiv_law_le_of_tendstoInMeasure_pair {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [BorelSpace E] {X : ℕ → Ω₁ → E} {Y : Ω₁ → E} {X' : ℕ → Ω₂ → E} {Y' : Ω₂ → E}
    (hX : ∀ n, Measurable (X n)) (hY : Measurable Y) (hX' : ∀ n, Measurable (X' n))
    (hY' : Measurable Y') (hconv : TendstoInMeasure P₁ X atTop Y)
    (hconv' : TendstoInMeasure P₂ X' atTop Y') {c : ℕ → ℝ} {c0 : ℝ}
    (hc : Tendsto c atTop (𝓝 c0))
    (hK : ∀ n, klDiv (P₁.map (X n)) (P₂.map (X' n)) ≤ ENNReal.ofReal (c n)) :
    klDiv (P₁.map Y) (P₂.map Y') ≤ ENNReal.ofReal c0 := by
  have hw1 : ∀ f : BoundedContinuousFunction E ℝ,
      Tendsto (fun n => ∫ x, f x ∂(P₁.map (X n))) atTop (𝓝 (∫ x, f x ∂(P₁.map Y))) :=
    fun f => tendsto_integral_map_of_tendstoInMeasure_aux hX hY hconv f
  have hw2 : ∀ f : BoundedContinuousFunction E ℝ,
      Tendsto (fun n => ∫ x, f x ∂(P₂.map (X' n))) atTop (𝓝 (∫ x, f x ∂(P₂.map Y'))) :=
    fun f => tendsto_integral_map_of_tendstoInMeasure_aux hX' hY' hconv' f
  have hbd : ∀ f : BoundedContinuousFunction E ℝ,
      ∫ x, f x ∂(P₁.map Y) ≤ max c0 0 + Real.log (∫ x, Real.exp (f x) ∂(P₂.map Y')) := by
    intro f
    have hV : ∀ x, |f x| ≤ ‖f‖ := fun x => by
      rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm x
    have hb : ∀ n, ∫ x, f x ∂(P₁.map (X n))
        ≤ max (c n) 0 + Real.log (∫ x, Real.exp (f x) ∂(P₂.map (X' n))) := by
      intro n
      have hfin : klDiv (P₁.map (X n)) (P₂.map (X' n)) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hK n)
      have hg := gibbs_le (μ := P₁.map (X n)) (ν := P₂.map (X' n))
        f.continuous.measurable hV hfin
      have htoReal : (klDiv (P₁.map (X n)) (P₂.map (X' n))).toReal ≤ max (c n) 0 :=
        ENNReal.toReal_le_of_le_ofReal (le_max_right _ _)
          ((hK n).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
      linarith
    have hexp : Tendsto (fun n => ∫ x, Real.exp (f x) ∂(P₂.map (X' n))) atTop
        (𝓝 (∫ x, Real.exp (f x) ∂(P₂.map Y'))) := by
      exact hw2 (expBcfAux f)
    have hpos : 0 < ∫ x, Real.exp (f x) ∂(P₂.map Y') :=
      integral_exp_pos (integrable_exp_of_measurable_bound f.continuous.measurable hV)
    have hlim : Tendsto (fun n => max (c n) 0
        + Real.log (∫ x, Real.exp (f x) ∂(P₂.map (X' n)))) atTop
        (𝓝 (max c0 0 + Real.log (∫ x, Real.exp (f x) ∂(P₂.map Y')))) :=
      (hc.max tendsto_const_nhds).add ((Real.continuousAt_log hpos.ne').tendsto.comp hexp)
    exact le_of_tendsto_of_tendsto' (hw1 f) hlim hb
  have h := klDiv_le_of_bcf (μ := P₁.map Y) (ν := P₂.map Y') (C := max c0 0)
    (le_max_right _ _) hbd
  rcases le_total 0 c0 with h0 | h0
  · rw [max_eq_left h0] at h
    exact h
  · rw [max_eq_right h0, ENNReal.ofReal_zero] at h
    rw [ENNReal.ofReal_of_nonpos h0]
    exact h

end VPFPChaos
