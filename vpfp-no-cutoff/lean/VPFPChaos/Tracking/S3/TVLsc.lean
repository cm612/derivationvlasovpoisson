module

public import VPFPChaos.Tracking.Interface.S3
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Topology.UrysohnsLemma

/-!
# Block S3: lower semicontinuity of total variation under weak convergence

First increment towards `VPFPChaos.Tracking.Interface.trkS3All`: we prove the fourth
conjunct `trkS3TVLsc`, pure measure theory on a Polish space, together with the
supporting set and integral comparison lemmas.

Main declarations: `trkS3_abs_measureReal_sub_le_half_tvDist`,
`trkS3_integral_sub_le_half_tvDist`, `trkS3TVLsc_proved`.
-/

set_option linter.style.haveILetI false

@[expose] public section

namespace VPFPChaos.Tracking.S3

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

/-- For two probability measures and a measurable set `A`, the difference of the real
masses is at most half the total variation distance. -/
lemma trkS3_abs_measureReal_sub_le_half_tvDist {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Set α} (hA : MeasurableSet A) :
    |μ.real A - ν.real A| ≤ tvDist μ ν / 2 := by
  classical
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
  have hμcompl : μ.real s + μ.real sᶜ = 1 :=
    probReal_add_probReal_compl hs.measurableSet
  have hνcompl : ν.real s + ν.real sᶜ = 1 :=
    probReal_add_probReal_compl hs.measurableSet
  have htv : tvDist μ ν = 2 * (ν.real s - μ.real s) := by
    rw [hs.tvDist_eq]
    linarith
  have hs_le : μ.real s ≤ ν.real s := by
    have h := hs.le_on Set.univ
    simpa [Measure.real] using
      (ENNReal.toReal_mono (by simp) h)
  have hcompl_le : ν.real sᶜ ≤ μ.real sᶜ := by
    have h := hs.ge_on_compl Set.univ
    simpa [Measure.real] using
      (ENNReal.toReal_mono (by simp) h)
  have hA_inter : A = (A ∩ s) ∪ (A ∩ sᶜ) := by
    ext x
    simp only [mem_union, mem_inter_iff, mem_compl_iff]
    tauto
  have hdisj : Disjoint (A ∩ s) (A ∩ sᶜ) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    exact hx'.2 hx.2
  have hAs_meas : MeasurableSet (A ∩ s) := hA.inter hs.measurableSet
  have hAsc_meas : MeasurableSet (A ∩ sᶜ) := hA.inter hs.measurableSet.compl
  have hμA : μ.real A = μ.real (A ∩ s) + μ.real (A ∩ sᶜ) := by
    conv_lhs => rw [hA_inter]
    exact measureReal_union hdisj hAsc_meas
  have hνA : ν.real A = ν.real (A ∩ s) + ν.real (A ∩ sᶜ) := by
    conv_lhs => rw [hA_inter]
    exact measureReal_union hdisj hAsc_meas
  -- Bound the difference on `s` from above using the positive difference measure.
  have hpos_s : ∀ {B : Set α}, MeasurableSet B → B ⊆ s →
      ν.real B - μ.real B ≤ ν.real s - μ.real s := by
    intro B hB hBs
    let δ : Measure α := ν.restrict s - μ.restrict s
    have hdecomp : δ + μ.restrict s = ν.restrict s := by
      exact Measure.sub_add_cancel_of_le hs.le_on
    have hB_eq1 : (ν.restrict s).real B = ν.real B := by
      rw [measureReal_restrict_apply₀ (MeasurableSet.nullMeasurableSet hB)]
      simp [Set.inter_eq_left.mpr hBs]
    have hB_eq2 : (μ.restrict s).real B = μ.real B := by
      rw [measureReal_restrict_apply₀ (MeasurableSet.nullMeasurableSet hB)]
      simp [Set.inter_eq_left.mpr hBs]
    have hsuniv1 : (ν.restrict s).real univ = ν.real s :=
      measureReal_restrict_apply_univ s
    have hsuniv2 : (μ.restrict s).real univ = μ.real s :=
      measureReal_restrict_apply_univ s
    have h1 : (ν.restrict s).real B = δ.real B + (μ.restrict s).real B := by
      rw [← measureReal_add_apply (μ₁ := δ) (μ₂ := μ.restrict s) (s := B), hdecomp]
    have h2 : (ν.restrict s).real univ = δ.real univ + (μ.restrict s).real univ := by
      rw [← measureReal_add_apply (μ₁ := δ) (μ₂ := μ.restrict s) (s := univ), hdecomp]
    have hδle : δ.real B ≤ δ.real univ := by
      exact measureReal_mono (subset_univ B)
    linarith
  -- Bound the difference on `sᶜ` from above by zero.
  have hneg_sc : ∀ {B : Set α}, MeasurableSet B → B ⊆ sᶜ →
      ν.real B - μ.real B ≤ 0 := by
    intro B hB hBs
    let δ : Measure α := μ.restrict sᶜ - ν.restrict sᶜ
    have hdecomp : δ + ν.restrict sᶜ = μ.restrict sᶜ := by
      exact Measure.sub_add_cancel_of_le hs.ge_on_compl
    have hB_eq1 : (μ.restrict sᶜ).real B = μ.real B := by
      rw [measureReal_restrict_apply₀ (MeasurableSet.nullMeasurableSet hB)]
      simp [Set.inter_eq_left.mpr hBs]
    have hB_eq2 : (ν.restrict sᶜ).real B = ν.real B := by
      rw [measureReal_restrict_apply₀ (MeasurableSet.nullMeasurableSet hB)]
      simp [Set.inter_eq_left.mpr hBs]
    have h1 : (μ.restrict sᶜ).real B = δ.real B + (ν.restrict sᶜ).real B := by
      rw [← measureReal_add_apply (μ₁ := δ) (μ₂ := ν.restrict sᶜ) (s := B), hdecomp]
    have hδnonneg : 0 ≤ δ.real B := measureReal_nonneg
    linarith
  have hsub_s : A ∩ s ⊆ s := inter_subset_right
  have hsub_sc : A ∩ sᶜ ⊆ sᶜ := inter_subset_right
  have hbound1 : ν.real A - μ.real A ≤ ν.real s - μ.real s := by
    have h1 := hpos_s hAs_meas hsub_s
    have h2 := hneg_sc hAsc_meas hsub_sc
    linarith
  have hbound2 : μ.real A - ν.real A ≤ ν.real s - μ.real s := by
    have hneg_sA : μ.real (A ∩ s) - ν.real (A ∩ s) ≤ 0 := by
      have hle := hs.le_on (A ∩ s)
      have h1 : (μ.restrict s).real (A ∩ s) = μ.real (A ∩ s) := by
        rw [measureReal_restrict_apply₀ (MeasurableSet.nullMeasurableSet hAs_meas)]
        simp
      have h2 : (ν.restrict s).real (A ∩ s) = ν.real (A ∩ s) := by
        rw [measureReal_restrict_apply₀ (MeasurableSet.nullMeasurableSet hAs_meas)]
        simp
      have hreal : (μ.restrict s).real (A ∩ s) ≤ (ν.restrict s).real (A ∩ s) := by
        simp only [Measure.real]
        exact ENNReal.toReal_mono (by simp) hle
      linarith
    let δ : Measure α := μ.restrict sᶜ - ν.restrict sᶜ
    have hdecomp : δ + ν.restrict sᶜ = μ.restrict sᶜ := by
      exact Measure.sub_add_cancel_of_le hs.ge_on_compl
    have hA1 : (μ.restrict sᶜ).real (A ∩ sᶜ) = μ.real (A ∩ sᶜ) := by
      rw [measureReal_restrict_apply₀ (MeasurableSet.nullMeasurableSet hAsc_meas)]
      simp
    have hA2 : (ν.restrict sᶜ).real (A ∩ sᶜ) = ν.real (A ∩ sᶜ) := by
      rw [measureReal_restrict_apply₀ (MeasurableSet.nullMeasurableSet hAsc_meas)]
      simp
    have huniv1 : (μ.restrict sᶜ).real univ = μ.real sᶜ :=
      measureReal_restrict_apply_univ sᶜ
    have huniv2 : (ν.restrict sᶜ).real univ = ν.real sᶜ :=
      measureReal_restrict_apply_univ sᶜ
    have h1 : (μ.restrict sᶜ).real (A ∩ sᶜ) =
        δ.real (A ∩ sᶜ) + (ν.restrict sᶜ).real (A ∩ sᶜ) := by
      rw [← measureReal_add_apply (μ₁ := δ) (μ₂ := ν.restrict sᶜ) (s := A ∩ sᶜ), hdecomp]
    have h2 : (μ.restrict sᶜ).real univ = δ.real univ + (ν.restrict sᶜ).real univ := by
      rw [← measureReal_add_apply (μ₁ := δ) (μ₂ := ν.restrict sᶜ) (s := univ), hdecomp]
    have hδle : δ.real (A ∩ sᶜ) ≤ δ.real univ := measureReal_mono (subset_univ _)
    have hδB : δ.real (A ∩ sᶜ) = μ.real (A ∩ sᶜ) - ν.real (A ∩ sᶜ) := by
      linarith [h1, hA1, hA2]
    have hδuniv : δ.real univ = μ.real sᶜ - ν.real sᶜ := by
      linarith [h2, huniv1, huniv2]
    have hμs_le : μ.real s ≤ ν.real s := hs_le
    linarith
  have habs : |μ.real A - ν.real A| ≤ ν.real s - μ.real s := by
    rw [abs_le]
    constructor <;> linarith
  rw [htv]
  linarith [habs]

/-- For finite measures `σ ≤ ρ` and a measurable `f` with values in `[0,1]`, the
difference of the integrals is at most the difference of the total masses. -/
lemma trkS3_integral_le_of_measure_le {α : Type*} [MeasurableSpace α]
    {ρ σ : Measure α} [IsFiniteMeasure ρ] [IsFiniteMeasure σ] (hσρ : σ ≤ ρ)
    {f : α → ℝ} (hfm : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    (∫ x, f x ∂σ ≤ ∫ x, f x ∂ρ) ∧
      (∫ x, f x ∂ρ - ∫ x, f x ∂σ ≤ ρ.real univ - σ.real univ) := by
  classical
  have hnorm : ∀ x, ‖f x‖ ≤ 1 := fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 x)]
    exact hf1 x
  have hfiρ : Integrable f ρ :=
    Integrable.of_bound hfm.aestronglyMeasurable 1 (ae_of_all _ hnorm)
  have hfiσ : Integrable f σ :=
    Integrable.of_bound hfm.aestronglyMeasurable 1 (ae_of_all _ hnorm)
  have hle : ∫ x, f x ∂σ ≤ ∫ x, f x ∂ρ :=
    integral_mono_measure hσρ (ae_of_all _ hf0) hfiρ
  let δ : Measure α := ρ - σ
  have hdecomp : δ + σ = ρ := Measure.sub_add_cancel_of_le hσρ
  have hδfin : IsFiniteMeasure δ :=
    isFiniteMeasure_of_le ρ Measure.sub_le
  have hfiδ : Integrable f δ :=
    Integrable.of_bound hfm.aestronglyMeasurable 1 (ae_of_all _ hnorm)
  have hint : ∫ x, f x ∂ρ = ∫ x, f x ∂δ + ∫ x, f x ∂σ := by
    rw [← integral_add_measure hfiδ hfiσ, hdecomp]
  have hδbound : ∫ x, f x ∂δ ≤ δ.real univ := by
    have h1 : ∫ x, f x ∂δ ≤ ∫ _ : α, (1 : ℝ) ∂δ :=
      integral_mono hfiδ (integrable_const 1) (fun x => hf1 x)
    simpa [integral_const] using h1
  have hδuniv : δ.real univ = ρ.real univ - σ.real univ := by
    have h2 : (δ + σ).real univ = δ.real univ + σ.real univ :=
      measureReal_add_apply
    rw [hdecomp] at h2
    linarith
  refine ⟨hle, ?_⟩
  linarith

/-- For two probability measures and a measurable function with values in `[0,1]`, the
difference of the integrals is at most half the total variation distance. -/
lemma trkS3_integral_sub_le_half_tvDist {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : α → ℝ} (hfm : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ tvDist μ ν / 2 := by
  classical
  have hnorm : ∀ x, ‖f x‖ ≤ 1 := fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 x)]
    exact hf1 x
  have hfiμ : Integrable f μ :=
    Integrable.of_bound hfm.aestronglyMeasurable 1 (ae_of_all _ hnorm)
  have hfiν : Integrable f ν :=
    Integrable.of_bound hfm.aestronglyMeasurable 1 (ae_of_all _ hnorm)
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
  have hμcompl : μ.real s + μ.real sᶜ = 1 :=
    probReal_add_probReal_compl hs.measurableSet
  have hνcompl : ν.real s + ν.real sᶜ = 1 :=
    probReal_add_probReal_compl hs.measurableSet
  have htv : tvDist μ ν = 2 * (ν.real s - μ.real s) := by
    rw [hs.tvDist_eq]
    linarith
  have hμsplit : ∫ x in s, f x ∂μ + ∫ x in sᶜ, f x ∂μ = ∫ x, f x ∂μ :=
    integral_add_compl hs.measurableSet hfiμ
  have hνsplit : ∫ x in s, f x ∂ν + ∫ x in sᶜ, f x ∂ν = ∫ x, f x ∂ν :=
    integral_add_compl hs.measurableSet hfiν
  -- On `s`: `μ.restrict s ≤ ν.restrict s`.
  have hs_eq1 : ∫ x in s, f x ∂μ = ∫ x, f x ∂(μ.restrict s) := rfl
  have hs_eq2 : ∫ x in s, f x ∂ν = ∫ x, f x ∂(ν.restrict s) := rfl
  have hpair_s := trkS3_integral_le_of_measure_le (ρ := ν.restrict s) (σ := μ.restrict s)
    hs.le_on hfm hf0 hf1
  have hle_s : ∫ x in s, f x ∂μ ≤ ∫ x in s, f x ∂ν := by
    rw [hs_eq1, hs_eq2]; exact hpair_s.1
  have hdiff_s : ∫ x in s, f x ∂ν - ∫ x in s, f x ∂μ ≤ ν.real s - μ.real s := by
    have h := hpair_s.2
    have hu1 : (ν.restrict s).real univ = ν.real s := measureReal_restrict_apply_univ s
    have hu2 : (μ.restrict s).real univ = μ.real s := measureReal_restrict_apply_univ s
    rw [hs_eq1, hs_eq2, hu1, hu2] at h
    exact h
  -- On `sᶜ`: `ν.restrict sᶜ ≤ μ.restrict sᶜ`.
  have hsc_eq1 : ∫ x in sᶜ, f x ∂μ = ∫ x, f x ∂(μ.restrict sᶜ) := rfl
  have hsc_eq2 : ∫ x in sᶜ, f x ∂ν = ∫ x, f x ∂(ν.restrict sᶜ) := rfl
  have hpair_sc := trkS3_integral_le_of_measure_le (ρ := μ.restrict sᶜ) (σ := ν.restrict sᶜ)
    hs.ge_on_compl hfm hf0 hf1
  have hle_sc : ∫ x in sᶜ, f x ∂ν ≤ ∫ x in sᶜ, f x ∂μ := by
    rw [hsc_eq1, hsc_eq2]; exact hpair_sc.1
  have hdiff_sc : ∫ x in sᶜ, f x ∂μ - ∫ x in sᶜ, f x ∂ν ≤ ν.real s - μ.real s := by
    have h := hpair_sc.2
    have hu1 : (μ.restrict sᶜ).real univ = μ.real sᶜ := measureReal_restrict_apply_univ sᶜ
    have hu2 : (ν.restrict sᶜ).real univ = ν.real sᶜ := measureReal_restrict_apply_univ sᶜ
    rw [hsc_eq1, hsc_eq2, hu1, hu2] at h
    linarith
  have hs_le : μ.real s ≤ ν.real s := by
    have h := hs.le_on Set.univ
    simpa [Measure.real] using (ENNReal.toReal_mono (by simp) h)
  have hbound : ∫ x, f x ∂μ - ∫ x, f x ∂ν ≤ ν.real s - μ.real s := by
    linarith
  have hbound_neg : ∫ x, f x ∂ν - ∫ x, f x ∂μ ≤ ν.real s - μ.real s := by
    linarith
  have habs : |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ ν.real s - μ.real s := by
    rw [abs_le]
    constructor <;> linarith
  rw [htv]
  linarith


/-- One-direction weak-convergence estimate: if `μn → μ` and `νn → ν` weakly,
`tvDist (μn n) (νn n) ≤ C` for every `n`, then `μ.real A - ν.real A ≤ C / 2`
for every measurable set `A`. -/
lemma trkS3_real_sub_le_of_weak {α : Type} [MeasurableSpace α] [TopologicalSpace α]
    [PolishSpace α] [BorelSpace α]
    {μn νn : ℕ → Measure α} {μ ν : Measure α}
    (hμn : ∀ n, IsProbabilityMeasure (μn n)) (hνn : ∀ n, IsProbabilityMeasure (νn n))
    (hμ : IsProbabilityMeasure μ) (hν : IsProbabilityMeasure ν)
    (hwμ : VPFPChaos.Tracking.Interface.trkS3WeakConv μn μ)
    (hwν : VPFPChaos.Tracking.Interface.trkS3WeakConv νn ν)
    {C : ℝ} (hC : ∀ n, tvDist (μn n) (νn n) ≤ C)
    {A : Set α} (hA : MeasurableSet A) :
    μ.real A - ν.real A ≤ C / 2 := by
  classical
  letI : IsProbabilityMeasure μ := hμ
  letI : IsProbabilityMeasure ν := hν
  have hC0 : 0 ≤ C := le_trans tvDist_nonneg (hC 0)
  refine le_of_forall_pos_le_add ?_
  intro δ hδ
  have hε : 0 < δ / 2 := half_pos hδ
  -- inner compact approximation for `μ`
  obtain ⟨K, hKA, hKcomp, hKmeasure⟩ :=
    MeasurableSet.exists_isCompact_sdiff_lt (μ := μ) hA (measure_ne_top μ A)
      (ε := ENNReal.ofReal (δ / 2)) (by positivity)
  have hμdiff_real : μ.real (A \ K) < δ / 2 := by
    have h1 : μ (A \ K) ≠ ∞ := measure_ne_top μ _
    have h2 : (ENNReal.ofReal (δ / 2)) ≠ ∞ := ENNReal.ofReal_ne_top
    have hlt := (ENNReal.toReal_lt_toReal h1 h2).2 hKmeasure
    simpa [Measure.real, ENNReal.toReal_ofReal hε.le] using hlt
  -- outer open approximation for `ν`
  letI : ν.OuterRegular := inferInstance
  obtain ⟨U, hAU, hUopen, hUfin, hUmeasure⟩ :=
    MeasurableSet.exists_isOpen_sdiff_lt (μ := ν) hA (measure_ne_top ν A)
      (ε := ENNReal.ofReal (δ / 2)) (by positivity)
  have hνdiff_real : ν.real (U \ A) < δ / 2 := by
    have h1 : ν (U \ A) ≠ ∞ := measure_ne_top ν _
    have h2 : (ENNReal.ofReal (δ / 2)) ≠ ∞ := ENNReal.ofReal_ne_top
    have hlt := (ENNReal.toReal_lt_toReal h1 h2).2 hUmeasure
    simpa [Measure.real, ENNReal.toReal_ofReal hε.le] using hlt
  -- Urysohn function separating `K` and `Uᶜ`
  have hKU : K ⊆ U := hKA.trans hAU
  have hdisj : Disjoint (Uᶜ) K := by
    rw [Set.disjoint_left]
    intro x hxUc hxK
    exact hxUc (hKU hxK)
  obtain ⟨f, hfUc, hfK, hfrange⟩ :=
    exists_continuous_zero_one_of_isClosed hUopen.isClosed_compl hKcomp.isClosed hdisj
  have hf0 : ∀ x, 0 ≤ f x := fun x => (hfrange x).1
  have hf1 : ∀ x, f x ≤ 1 := fun x => (hfrange x).2
  have hfbdd : ∃ M : ℝ, ∀ x, |f x| ≤ M := by
    refine ⟨1, fun x => ?_⟩
    rw [abs_of_nonneg (hf0 x)]
    exact hf1 x
  -- weak convergence of the `f`-integrals
  have hwμf : Tendsto (fun n => ∫ x, f x ∂(μn n)) atTop (𝓝 (∫ x, f x ∂μ)) :=
    hwμ f f.continuous hfbdd
  have hwνf : Tendsto (fun n => ∫ x, f x ∂(νn n)) atTop (𝓝 (∫ x, f x ∂ν)) :=
    hwν f f.continuous hfbdd
  have hdiff_n : ∀ n, ∫ x, f x ∂(μn n) - ∫ x, f x ∂(νn n) ≤ C / 2 := by
    intro n
    letI : IsProbabilityMeasure (μn n) := hμn n
    letI : IsProbabilityMeasure (νn n) := hνn n
    have h := trkS3_integral_sub_le_half_tvDist (μ := μn n) (ν := νn n)
      f.continuous.measurable hf0 hf1
    have htv : tvDist (μn n) (νn n) / 2 ≤ C / 2 := by
      gcongr
      exact hC n
    exact (le_abs_self _).trans (h.trans htv)
  have hlim : Tendsto (fun n => ∫ x, f x ∂(μn n) - ∫ x, f x ∂(νn n)) atTop
      (𝓝 (∫ x, f x ∂μ - ∫ x, f x ∂ν)) := hwμf.sub hwνf
  have hlim_le : ∫ x, f x ∂μ - ∫ x, f x ∂ν ≤ C / 2 :=
    le_of_tendsto_of_tendsto' hlim tendsto_const_nhds hdiff_n
  -- integral comparisons with `K` and `U`
  have hnormf : ∀ x, ‖f x‖ ≤ 1 := by
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 x)]
    exact hf1 x
  have hfiμ : Integrable f μ :=
    Integrable.of_bound f.continuous.measurable.aestronglyMeasurable 1 (ae_of_all _ hnormf)
  have hfiν : Integrable f ν :=
    Integrable.of_bound f.continuous.measurable.aestronglyMeasurable 1 (ae_of_all _ hnormf)
  have hK_meas : MeasurableSet K := hKcomp.measurableSet
  have hμK_eq : μ.real K = ∫ x in K, (1 : ℝ) ∂μ := by
    rw [setIntegral_const]
    simp [Measure.real]
  have hμK_int_eq : ∫ x in K, (1 : ℝ) ∂μ = ∫ x in K, f x ∂μ := by
    apply setIntegral_congr_fun hK_meas
    intro x hx
    exact (hfK hx).symm
  have hμK_le : μ.real K ≤ ∫ x, f x ∂μ := by
    rw [hμK_eq, hμK_int_eq]
    exact setIntegral_le_integral hfiμ (ae_of_all _ hf0)
  have hνUc_zero : ∫ x in Uᶜ, f x ∂ν = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero (fun x hx => hfUc hx)
  have hU_meas : MeasurableSet U := hUopen.measurableSet
  have hνsplit : ∫ x in U, f x ∂ν + ∫ x in Uᶜ, f x ∂ν = ∫ x, f x ∂ν :=
    integral_add_compl hU_meas hfiν
  have hνU_eq : ∫ x, f x ∂ν = ∫ x in U, f x ∂ν := by
    linarith
  have hνU_le : ∫ x in U, f x ∂ν ≤ ν.real U := by
    have h1 : ∫ x in U, f x ∂ν ≤ ∫ x in U, (1 : ℝ) ∂ν :=
      setIntegral_mono_on hfiν.integrableOn (integrableOn_const hUfin.ne)
        hU_meas (fun x _ => hf1 x)
    rw [setIntegral_const] at h1
    simpa [Measure.real] using h1
  -- measure approximations
  have hμA_split : μ.real (A \ K) = μ.real A - μ.real K :=
    measureReal_sdiff hKA hK_meas
  have hνU_split : ν.real (U \ A) = ν.real U - ν.real A :=
    measureReal_sdiff hAU hA
  linarith

/-- The fourth conjunct of the frozen block S3 interface: lower semicontinuity of total
variation under weak convergence of probability measures on a Polish space. -/
theorem trkS3TVLsc_proved : VPFPChaos.Tracking.Interface.trkS3TVLsc := by
  intro α _ _ _ _ μn νn μ ν hμn hνn hμ hν hwμ hwν C hC
  classical
  letI : IsProbabilityMeasure μ := hμ
  letI : IsProbabilityMeasure ν := hν
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
  have hμcompl : μ.real s + μ.real sᶜ = 1 :=
    probReal_add_probReal_compl hs.measurableSet
  have hνcompl : ν.real s + ν.real sᶜ = 1 :=
    probReal_add_probReal_compl hs.measurableSet
  have htv : tvDist μ ν = 2 * (ν.real s - μ.real s) := by
    rw [hs.tvDist_eq]
    linarith
  have hbound : ν.real s - μ.real s ≤ C / 2 := by
    have hC' : ∀ n, tvDist (νn n) (μn n) ≤ C := fun n => by
      rw [tvDist_comm]
      exact hC n
    exact trkS3_real_sub_le_of_weak hνn hμn hν hμ hwν hwμ hC' hs.measurableSet
  rw [htv]
  linarith

end VPFPChaos.Tracking.S3
