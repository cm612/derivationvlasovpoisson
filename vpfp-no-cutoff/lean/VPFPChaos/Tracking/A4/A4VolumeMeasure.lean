module

public import VPFPChaos.Tracking.Statements
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Continuity

/-!
# A4 support: measure equality from compactly supported test functions

Elementary measure-theoretic transport used by `A4VolumePreserve.lean`: a
locally finite Borel measure on phase space that agrees with Lebesgue measure on
all integrals of compactly supported continuous functions equals Lebesgue
measure.  Compact sets are compared through Urysohn bump functions and outer
regularity; general measurable sets through inner regularity and continuity from
below.  Only Mathlib modules already compiled in the project build are used.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

/-- A bounded continuous function with compact support is integrable for any
locally finite measure on phase space. -/
lemma trkA4_integrable_of_hasCompactSupport_of_bound
    {ρ : Measure Phase} [IsLocallyFiniteMeasure ρ]
    {f : C(Phase, ℝ)} (hf : HasCompactSupport (f : Phase → ℝ)) (C : ℝ)
    (hC : ∀ x : Phase, ‖f x‖ ≤ C) : Integrable (f : Phase → ℝ) ρ := by
  have : Measure.Regular ρ := inferInstance
  have hcomp : IsCompact (tsupport (f : Phase → ℝ)) := hf.isCompact
  have hfin : ρ (tsupport (f : Phase → ℝ)) < ⊤ := hcomp.measure_lt_top
  rw [← integrableOn_iff_integrable_of_support_subset (subset_tsupport (f : Phase → ℝ))]
  refine IntegrableOn.of_bound hfin ?_ C ?_
  · exact f.continuous.aestronglyMeasurable
  · filter_upwards with x
    exact hC x

/-- If two locally finite Borel measures on phase space have the same integral
against every continuous compactly supported test function up to `≤`, then every
compact set has smaller measure for the first measure. -/
lemma trkA4_measure_le_of_integral_le
    (μ ν : Measure Phase) [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    (h : ∀ f : C(Phase, ℝ), HasCompactSupport (f : Phase → ℝ) →
      ∫ x, f x ∂μ ≤ ∫ x, f x ∂ν)
    {K : Set Phase} (hK : IsCompact K) : μ K ≤ ν K := by
  have : Measure.Regular μ := inferInstance
  have : Measure.Regular ν := inferInstance
  have hopen : ∀ U : Set Phase, K ⊆ U → IsOpen U → μ K ≤ ν U := by
    intro U hKU hUo
    have ht : IsClosed Uᶜ := hUo.isClosed_compl
    have hd : Disjoint K Uᶜ := by
      rw [Set.disjoint_iff]
      intro x hx
      exact hx.2 (hKU hx.1)
    obtain ⟨g, hg1, hg0, hgcomp, hgIcc⟩ :=
      exists_continuous_one_zero_of_isCompact hK ht hd
    have hgbdd : ∀ x : Phase, ‖g x‖ ≤ 1 := by
      intro x
      have hx := hgIcc x
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hx.1, hx.2]
    have hgintμ : Integrable (g : Phase → ℝ) μ :=
      trkA4_integrable_of_hasCompactSupport_of_bound (ρ := μ) hgcomp 1 hgbdd
    have hgintν : Integrable (g : Phase → ℝ) ν :=
      trkA4_integrable_of_hasCompactSupport_of_bound (ρ := ν) hgcomp 1 hgbdd
    have hgnnμ : 0 ≤ᵐ[μ] (g : Phase → ℝ) :=
      Filter.Eventually.of_forall fun x => (hgIcc x).1
    have hgnnν : 0 ≤ᵐ[ν] (g : Phase → ℝ) :=
      Filter.Eventually.of_forall fun x => (hgIcc x).1
    have h1 : μ K ≤ ∫⁻ x : Phase, ENNReal.ofReal (g x) ∂μ := by
      rw [← lintegral_indicator_one hK.isClosed.measurableSet]
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ K
      · rw [Set.indicator_of_mem hx]
        have hgx : g x = 1 := hg1 hx
        simp [hgx]
      · rw [Set.indicator_of_notMem hx]
        simp
    have h2 : (∫⁻ x : Phase, ENNReal.ofReal (g x) ∂μ) =
        ENNReal.ofReal (∫ x, g x ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal hgintμ hgnnμ).symm
    have h3 : ENNReal.ofReal (∫ x, g x ∂μ) ≤ ENNReal.ofReal (∫ x, g x ∂ν) :=
      ENNReal.ofReal_le_ofReal (h g hgcomp)
    have h4 : ENNReal.ofReal (∫ x, g x ∂ν) =
        ∫⁻ x : Phase, ENNReal.ofReal (g x) ∂ν :=
      ofReal_integral_eq_lintegral_ofReal hgintν hgnnν
    have h5 : (∫⁻ x : Phase, ENNReal.ofReal (g x) ∂ν) ≤ ν U := by
      calc (∫⁻ x : Phase, ENNReal.ofReal (g x) ∂ν)
          ≤ ∫⁻ x : Phase, U.indicator (fun _ => (1 : ℝ≥0∞)) x ∂ν := by
            refine lintegral_mono fun x => ?_
            by_cases hx : x ∈ U
            · rw [Set.indicator_of_mem hx]
              have hxle : g x ≤ 1 := (hgIcc x).2
              simpa using ENNReal.ofReal_le_ofReal hxle
            · rw [Set.indicator_of_notMem hx]
              have hxcompl : x ∈ Uᶜ := by simpa using hx
              have hgxz : g x = 0 := hg0 hxcompl
              rw [hgxz, ENNReal.ofReal_zero]
        _ = ν U := lintegral_indicator_one hUo.measurableSet
    calc μ K ≤ ∫⁻ x : Phase, ENNReal.ofReal (g x) ∂μ := h1
      _ = ENNReal.ofReal (∫ x, g x ∂μ) := h2
      _ ≤ ENNReal.ofReal (∫ x, g x ∂ν) := h3
      _ = ∫⁻ x : Phase, ENNReal.ofReal (g x) ∂ν := h4
      _ ≤ ν U := h5
  have hle : μ K ≤ ⨅ (U : Set Phase) (_ : K ⊆ U) (_ : IsOpen U), ν U := by
    refine le_iInf fun U => le_iInf fun hKU => le_iInf fun hUo => hopen U hKU hUo
  rwa [← hK.measure_eq_iInf_isOpen (μ := ν)] at hle

/-- If two locally finite Borel measures on phase space agree on all compact sets,
then the first is pointwise bounded by the second on every measurable set. -/
lemma trkA4_measure_apply_le_of_isCompact_eq
    (ρ σ : Measure Phase) [IsLocallyFiniteMeasure ρ] [IsLocallyFiniteMeasure σ]
    (h : ∀ K : Set Phase, IsCompact K → ρ K = σ K)
    {A : Set Phase} (hA : MeasurableSet A) : ρ A ≤ σ A := by
  have : Measure.Regular ρ := inferInstance
  have : Measure.Regular σ := inferInstance
  by_cases hfin : ρ A = ⊤
  · rcases eq_or_ne (σ A) ⊤ with hσ | hσ
    · rw [hfin, hσ]
    · exfalso
      have hkey : ∀ r : ℝ≥0∞, r < ⊤ → r ≤ σ A := by
        intro r hr
        let s : ℕ → Set Phase := fun n => A ∩ Metric.closedBall (0 : Phase) (n : ℝ)
        have hs_mono : Monotone s := by
          intro m n hmn x hx
          exact ⟨hx.1, Metric.closedBall_subset_closedBall (by exact_mod_cast hmn) hx.2⟩
        have hAunion : (⋃ n, s n) = A := by
          refine Set.Subset.antisymm ?_ ?_
          · intro x hx
            rw [Set.mem_iUnion] at hx
            obtain ⟨n, hx⟩ := hx
            exact hx.1
          · intro x hx
            obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
            rw [Set.mem_iUnion]
            refine ⟨n, hx, ?_⟩
            rw [Metric.mem_closedBall, dist_zero_right]
            exact hn
        have hsup : ρ A = ⨆ n : ℕ, ρ (s n) := by
          rw [← hAunion]
          exact hs_mono.measure_iUnion
        have hlt : r < ⨆ n : ℕ, ρ (s n) := by
          rw [← hsup]
          simpa [hfin] using hr
        obtain ⟨n, hn⟩ := lt_iSup_iff.mp hlt
        have hballfin : ρ (Metric.closedBall (0 : Phase) (n : ℝ)) < ⊤ :=
          (isCompact_closedBall (0 : Phase) (n : ℝ)).measure_lt_top
        have hsnfin : ρ (s n) ≠ ⊤ :=
          ne_top_of_le_ne_top hballfin.ne (measure_mono Set.inter_subset_right)
        have hsnmeas : MeasurableSet (s n) :=
          hA.inter Metric.isClosed_closedBall.measurableSet
        obtain ⟨K, hKs, hKc, hrK⟩ := hsnmeas.exists_lt_isCompact_of_ne_top hsnfin hn
        have hKA : K ⊆ A := hKs.trans Set.inter_subset_left
        calc r ≤ ρ K := le_of_lt hrK
          _ = σ K := h K hKc
          _ ≤ σ A := measure_mono hKA
      have hlt1 : σ A + 1 < ⊤ := by
        rw [ENNReal.add_lt_top]
        exact ⟨lt_top_iff_ne_top.mpr hσ, by simp⟩
      have hle1 : σ A + 1 ≤ σ A := hkey (σ A + 1) hlt1
      have hlt2 : σ A < σ A + 1 := ENNReal.lt_add_right hσ one_ne_zero
      exact (not_lt_of_ge hle1) hlt2
  · rw [hA.measure_eq_iSup_isCompact_of_ne_top hfin]
    refine iSup_le fun K => iSup_le fun hKA => iSup_le fun hK => ?_
    rw [h K hK]
    exact measure_mono hKA

/-- Equality of integrals of compactly supported continuous test functions implies
equality of a locally finite measure on phase space with Lebesgue measure. -/
lemma trkA4_measure_eq_of_integral_eq
    (μ : Measure Phase) [IsLocallyFiniteMeasure μ]
    (h : ∀ f : C(Phase, ℝ), HasCompactSupport (f : Phase → ℝ) →
      ∫ x, f x ∂μ = ∫ x, f x ∂volume) :
    μ = volume := by
  have hcompact : ∀ K : Set Phase, IsCompact K → μ K = volume K := by
    intro K hK
    exact le_antisymm
      (trkA4_measure_le_of_integral_le μ volume (fun f hf => le_of_eq (h f hf)) hK)
      (trkA4_measure_le_of_integral_le volume μ (fun f hf => le_of_eq (h f hf).symm) hK)
  apply Measure.ext
  intro A hA
  exact le_antisymm
    (trkA4_measure_apply_le_of_isCompact_eq μ volume hcompact hA)
    (trkA4_measure_apply_le_of_isCompact_eq volume μ
      (fun K hK => (hcompact K hK).symm) hA)


end VPFPChaos.Tracking.A4
