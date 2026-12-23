module

public import VPFPChaos.Infra.Dynkin.Space
public import Mathlib.Topology.Metrizable.Basic

/-!
# Hitting times of closed sets are stopping times

Blueprint `harness/blueprint/DYNKIN.md`, section D6 (`isStopTime_hitting`). The hitting time
of a closed set by a continuous adapted process is a stopping time for the filtration `filt`
of `Space.lean`.

Correction (smallest possible): the statement carries the extra hypotheses
`[TopologicalSpace.MetrizableSpace E] [SecondCountableTopology E]`, because Mathlib's Carathéodory lemma
(`measurable_uncurry_of_continuous_of_measurable`) needs the continuous variable to be
second countable and metrizable. All uses have `E = Fin k → Phase`.
-/

@[expose] public section

namespace VPFPChaos.Dynkin

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

variable {U : Type*} [MeasurableSpace U] {N : ℕ}

/-- The first hitting time of a closed set by a continuous adapted process is a stopping time. -/
theorem isStopTime_hitting {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace.MetrizableSpace E] [SecondCountableTopology E]
    (Zc : ℝ≥0 → Samp U N → E) (hZ : ∀ t, Measurable[filt t] (Zc t))
    (hcont : ∀ p, Continuous fun t => Zc t p) (S : U → Set E) (hS : ∀ u, IsClosed (S u))
    (hmeas : ∀ z : E, Measurable fun u => Metric.infEDist z (S u)) :
    IsStopTime (fun p : Samp U N => ⨅ (t : ℝ≥0) (_ : Zc t p ∈ S p.1), (t : ℝ≥0∞)) := by
  -- joint measurability (Carathéodory: continuous in the point, measurable in the mark)
  have hF : Measurable (Function.uncurry fun (x : E) (u : U) => Metric.infEDist x (S u)) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun u => Metric.continuous_infEDist (s := S u)) (fun x => hmeas x)
  -- the infimum is attained: `ζ ≤ t` iff `Zc u ∈ S` for some `u ≤ t`
  have hA : ∀ (p : Samp U N) (t : ℝ≥0),
      (⨅ (s : ℝ≥0) (_ : Zc s p ∈ S p.1), (s : ℝ≥0∞)) ≤ t ↔ ∃ u ≤ t, Zc u p ∈ S p.1 := by
    intro p t
    constructor
    · intro h
      have hne : {s : ℝ≥0 | Zc s p ∈ S p.1}.Nonempty := by
        by_contra hne
        rw [Set.not_nonempty_iff_eq_empty] at hne
        have htop : (⨅ (s : ℝ≥0) (_ : Zc s p ∈ S p.1), (s : ℝ≥0∞)) = ⊤ := by
          simp only [iInf_eq_top]
          intro s hs
          have hmem : s ∈ {s : ℝ≥0 | Zc s p ∈ S p.1} := hs
          rw [hne] at hmem
          exact absurd hmem (Set.notMem_empty s)
        rw [htop] at h
        exact absurd h (by simp)
      have hcl : IsClosed {s : ℝ≥0 | Zc s p ∈ S p.1} := (hS p.1).preimage (hcont p)
      have hmem := hcl.csInf_mem hne ⟨0, fun x _ => by positivity⟩
      refine ⟨sInf {s : ℝ≥0 | Zc s p ∈ S p.1}, ?_, hmem⟩
      have heq := ENNReal.coe_sInf hne
      have : ((sInf {s : ℝ≥0 | Zc s p ∈ S p.1} : ℝ≥0) : ℝ≥0∞) ≤ t := by
        rw [heq]
        exact h
      exact ENNReal.coe_le_coe.1 this
    · rintro ⟨u, hu, hmem⟩
      exact (iInf₂_le u hmem).trans (ENNReal.coe_le_coe.2 hu)
  -- a countable dense set of `[0, t]`
  obtain ⟨D0, hD0c, hD0d⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  let Dt : ℝ≥0 → Set ℝ≥0 := fun t => (D0 ∩ {q | q ≤ t}) ∪ {t}
  let ε : ℕ → ℝ≥0∞ := fun n => (((n + 1 : ℕ) : ℝ≥0∞))⁻¹
  have hε : Tendsto ε atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have hεpos : ∀ n, (0 : ℝ≥0∞) < ε n := fun n =>
    ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _)
  have hB : ∀ (p : Samp U N) (t : ℝ≥0), (∃ u ≤ t, Zc u p ∈ S p.1) ↔
      ∀ n : ℕ, ∃ q ∈ Dt t, Metric.infEDist (Zc q p) (S p.1) < ε n := by
    intro p t
    have hg : Continuous fun x : ℝ≥0 => Metric.infEDist (Zc x p) (S p.1) :=
      Metric.continuous_infEDist.comp (hcont p)
    constructor
    · rintro ⟨u, hut, hmem⟩ n
      have h0 : Metric.infEDist (Zc u p) (S p.1) = 0 := Metric.infEDist_zero_of_mem hmem
      have hlt : Metric.infEDist (Zc u p) (S p.1) < ε n := by rw [h0]; exact hεpos n
      have hev : ∀ᶠ x in 𝓝 u, Metric.infEDist (Zc x p) (S p.1) < ε n :=
        (hg.tendsto u).eventually (Iio_mem_nhds hlt)
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
      have hq : ∃ q ∈ Dt t, dist q u < δ := by
        by_cases hut' : u = t
        · exact ⟨t, Or.inr rfl, by rw [hut', dist_self]; exact hδ⟩
        · have hlt : u < t := lt_of_le_of_ne hut hut'
          have hδ' : (0 : ℝ≥0) < Real.toNNReal δ := Real.toNNReal_pos.2 hδ
          obtain ⟨x, hux, hxm⟩ := exists_between (lt_min hlt (lt_add_of_pos_right u hδ'))
          obtain ⟨q, hqD, hqU⟩ := hD0d.exists_mem_open
            (isOpen_Ioo (a := u) (b := min t (u + Real.toNNReal δ))) ⟨x, hux, hxm⟩
          have hqt : q ≤ t := (hqU.2.trans_le (min_le_left _ _)).le
          refine ⟨q, Or.inl ⟨hqD, hqt⟩, ?_⟩
          have hq2 : (q : ℝ) < u + δ := by
            have h1 : q < u + Real.toNNReal δ := hqU.2.trans_le (min_le_right _ _)
            have h2 := NNReal.coe_lt_coe.2 h1
            rw [NNReal.coe_add, Real.coe_toNNReal _ hδ.le] at h2
            exact h2
          have hq1 : (u : ℝ) < q := NNReal.coe_lt_coe.2 hqU.1
          rw [NNReal.dist_eq]
          exact abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
        -- end of case split
      obtain ⟨q, hqt, hqd⟩ := hq
      exact ⟨q, hqt, hball hqd⟩
    · intro h
      obtain ⟨u, huK, hmin⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_isMinOn
        ⟨0, Set.left_mem_Icc.2 zero_le⟩ hg.continuousOn
      have hle : ∀ n, Metric.infEDist (Zc u p) (S p.1) ≤ ε n := fun n => by
        obtain ⟨q, hqD, hq⟩ := h n
        have hqK : q ∈ Set.Icc (0 : ℝ≥0) t := by
          refine ⟨zero_le, ?_⟩
          rcases hqD with ⟨_, hqt⟩ | rfl
          · exact hqt
          · exact le_rfl
        exact (isMinOn_iff.1 hmin q hqK).trans hq.le
      have h0 : Metric.infEDist (Zc u p) (S p.1) = 0 :=
        le_antisymm (ge_of_tendsto' hε hle) bot_le
      exact ⟨u, huK.2, (Metric.mem_iff_infEDist_zero_of_closed (hS p.1)).2 h0⟩
  -- the stopping time property
  unfold IsStopTime
  intro t
  have hset : {p : Samp U N | (⨅ (s : ℝ≥0) (_ : Zc s p ∈ S p.1), (s : ℝ≥0∞)) ≤ (t : ℝ≥0∞)} =
      ⋂ n : ℕ, ⋃ q ∈ Dt t, {p : Samp U N | Metric.infEDist (Zc q p) (S p.1) < ε n} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, exists_prop]
    rw [hA p t, hB p t]
  show MeasurableSet[filt t] {p : Samp U N | (⨅ (s : ℝ≥0) (_ : Zc s p ∈ S p.1), (s : ℝ≥0∞)) ≤ (t : ℝ≥0∞)}
  rw [hset]
  refine MeasurableSet.iInter fun n => ?_
  have hcount : (Dt t).Countable := (hD0c.mono Set.inter_subset_left).union (Set.countable_singleton t)
  refine MeasurableSet.biUnion hcount fun q hq => ?_
  have hqt : q ≤ t := by
    rcases hq with ⟨_, hqt⟩ | rfl
    · exact hqt
    · exact le_rfl
  have hgq : Measurable[filt q] (fun p : Samp U N => Metric.infEDist (Zc q p) (S p.1)) :=
    hF.comp ((hZ q).prodMk (measurable_filt_fst q))
  exact filt_mono hqt _ (measurableSet_lt hgq measurable_const)

end VPFPChaos.Dynkin
