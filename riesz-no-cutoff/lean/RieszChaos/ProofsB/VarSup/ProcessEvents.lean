module

public import RieszChaos.ProofsB.VarSup.ProcessData

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace RieszChaos.ProofsB

variable {E : Type} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {Ω : Type} [MeasurableSpace Ω]
  {μ : (n : ℕ) → Measure (Config n)} [∀ n, IsProbabilityMeasure (μ n)]
  {ν : Measure Ω} [IsProbabilityMeasure ν]
  {F : (n : ℕ) → Config n → E} {G : Ω → E}

/-- Distributional convergence gives eventual lower bounds, up to a
positive error, for the probabilities of open events. -/
theorem varSup_process_open (h : TendstoInDistribution F atTop G μ ν)
    {V : Set E} (hV : IsOpen V) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ν (G ⁻¹' V) ≤ μ n (F n ⁻¹' V) + δ := by
  have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.tendsto hV
  simp_rw [Measure.coe_toProbabilityMeasure,
    Measure.map_apply_of_aemeasurable h.aemeasurable_limit hV.measurableSet,
    Measure.map_apply_of_aemeasurable (h.forall_aemeasurable _) hV.measurableSet] at hlim
  by_cases hzero : ν (G ⁻¹' V) = 0
  · exact Eventually.of_forall fun n => by rw [hzero]; exact bot_le
  have hstrict := ENNReal.sub_lt_self (measure_ne_top ν _) hzero hδ.ne'
  filter_upwards [eventually_lt_of_lt_liminf (hstrict.trans_le hlim)] with n hn
  exact tsub_le_iff_right.mp hn.le

omit [SecondCountableTopology E] in
/-- Eventual open-event lower bounds with arbitrarily small additive
error suffice for convergence in distribution. -/
theorem varSup_process_portmanteau (hf : ∀ n, AEMeasurable (F n) (μ n))
    (hg : AEMeasurable G ν)
    (h : ∀ V : Set E, IsOpen V → ∀ δ : ℝ≥0∞, 0 < δ →
      ∀ᶠ n in atTop, ν (G ⁻¹' V) ≤ μ n (F n ⁻¹' V) + δ) :
    TendstoInDistribution F atTop G μ ν := by
  refine ⟨hf, hg, tendsto_of_forall_isOpen_le_liminf' ?_⟩
  intro V hV
  simp_rw [Measure.coe_toProbabilityMeasure,
    Measure.map_apply_of_aemeasurable hg hV.measurableSet,
    Measure.map_apply_of_aemeasurable (hf _) hV.measurableSet]
  by_contra! hlt
  obtain ⟨b, hb, hb'⟩ := exists_between hlt
  let δ := ν (G ⁻¹' V) - b
  have hδ : 0 < δ := tsub_pos_of_lt hb'
  have hδfin : δ ≠ ∞ := ne_top_of_le_ne_top (measure_ne_top ν _) tsub_le_self
  have heq : b + δ = ν (G ⁻¹' V) := add_tsub_cancel_of_le hb'.le
  have hem : ∀ᶠ n in atTop, b ≤ μ n (F n ⁻¹' V) := (h V hV δ hδ).mono fun n hn => by
    rw [← heq] at hn
    exact ENNReal.le_of_add_le_add_right hδfin hn
  exact hb.not_ge (le_liminf_of_le (h := hem))

end RieszChaos.ProofsB
