module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Total variation distance in the paper's convention

The paper uses `‖P - Q‖_TV := sup_A |P(A) - Q(A)|` for probability
measures (`Coulomb-subcritical-rev1.tex`, line 132; the surrounding
convention occupies lines 130–138).  Mathlib's `MeasureTheory.tvDist` is the
total variation norm of the signed measure `μ - ν`, which takes values in
`[0, 2]` on probability measures.  This module defines
`tvDistPaper μ ν = MeasureTheory.tvDist μ ν / 2` and proves that, for
probability measures, it agrees exactly with the paper's supremum over
measurable sets.
-/

@[expose] public section

open MeasureTheory

namespace RieszChaos

variable {α : Type*} {mα : MeasurableSpace α}

/-- The paper's total variation distance `‖μ - ν‖_TV := sup_A |μ(A) - ν(A)|`
(`Coulomb-subcritical-rev1.tex`, line 132).  Since Mathlib's
`MeasureTheory.tvDist` is the total variation norm of the signed measure
`μ - ν` (twice the paper's distance on probability measures), we set
`tvDistPaper μ ν = MeasureTheory.tvDist μ ν / 2`.  For non-finite measures
this inherits Mathlib's junk value `0`; the characterisation results below
assume probability (in particular finite) measures. -/
noncomputable def tvDistPaper (μ ν : Measure α) : ℝ := MeasureTheory.tvDist μ ν / 2

/-- Self-distance vanishes, matching `sup_A |P(A) - P(A)| = 0`
(`Coulomb-subcritical-rev1.tex`, line 132). -/
@[simp] lemma tvDistPaper_self (μ : Measure α) : tvDistPaper μ μ = 0 := by
  simp [tvDistPaper]

/-- Symmetry of the paper's total variation distance
(`Coulomb-subcritical-rev1.tex`, line 132). -/
lemma tvDistPaper_comm (μ ν : Measure α) : tvDistPaper μ ν = tvDistPaper ν μ := by
  simp [tvDistPaper, MeasureTheory.tvDist_comm]

/-- Nonnegativity of the paper's total variation distance
(`Coulomb-subcritical-rev1.tex`, line 132). -/
lemma tvDistPaper_nonneg (μ ν : Measure α) : 0 ≤ tvDistPaper μ ν := by
  unfold tvDistPaper
  exact div_nonneg MeasureTheory.tvDist_nonneg (by norm_num)

/-- Between probability measures the paper's total variation distance is at
most `1`, as follows from the convention `‖P - Q‖_TV = sup_A |P(A) - Q(A)|`
(`Coulomb-subcritical-rev1.tex`, lines 130–138, in particular line 132). -/
lemma tvDistPaper_le_one (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : tvDistPaper μ ν ≤ 1 := by
  have h := MeasureTheory.tvDist_le_add (μ := μ) (ν := ν)
  rw [probReal_univ, probReal_univ] at h
  unfold tvDistPaper
  linarith

/-- Triangle inequality for the paper's total variation distance
(`Coulomb-subcritical-rev1.tex`, line 132). -/
lemma tvDistPaper_triangle (μ ν ξ : Measure α) [IsProbabilityMeasure ν] :
    tvDistPaper μ ξ ≤ tvDistPaper μ ν + tvDistPaper ν ξ := by
  have h := MeasureTheory.tvDist_triangle μ ν ξ
  unfold tvDistPaper
  linarith

/-- For probability measures, the paper's total variation distance vanishes
iff the measures are equal (`Coulomb-subcritical-rev1.tex`, line 132). -/
lemma tvDistPaper_eq_zero_iff (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : tvDistPaper μ ν = 0 ↔ μ = ν := by
  unfold tvDistPaper
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact MeasureTheory.tvDist_eq_zero_iff.mp h
    · norm_num at h
  · intro h
    exact Or.inl (MeasureTheory.tvDist_eq_zero_iff.mpr h)

/-- For finite measures, `|μ(univ) - ν(univ)| ≤ tvDist μ ν`; this is a Hahn

decomposition consequence of Mathlib's `tvDist` used to compare with the
paper's definition at `Coulomb-subcritical-rev1.tex`, line 132. -/
lemma abs_measureReal_univ_sub_le_tvDist (μ ν : Measure α) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] :
    |μ.real Set.univ - ν.real Set.univ| ≤ MeasureTheory.tvDist μ ν := by
  obtain ⟨s, hs⟩ := MeasureTheory.exists_isHahnDecomposition μ ν
  have hs_meas : MeasurableSet s := hs.measurableSet
  have hμs_le : μ.real s ≤ ν.real s := by
    have h := hs.le_on Set.univ
    simp only [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at h
    exact ENNReal.toReal_mono (measure_ne_top ν s) h
  have hνc_le : ν.real sᶜ ≤ μ.real sᶜ := by
    have h := hs.ge_on_compl Set.univ
    simp only [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at h
    exact ENNReal.toReal_mono (measure_ne_top μ sᶜ) h
  have hμcompl := measureReal_add_measureReal_compl (μ := μ) hs_meas
  have hνcompl := measureReal_add_measureReal_compl (μ := ν) hs_meas
  have huniv : μ.real Set.univ - ν.real Set.univ
      = (μ.real s - ν.real s) + (μ.real sᶜ - ν.real sᶜ) := by
    linarith
  rw [huniv, hs.tvDist_eq, abs_le]
  constructor <;> linarith

/-- For probability measures and every measurable set `s`,
`2 * |μ.real s - ν.real s| ≤ tvDist μ ν`; equivalently
`|μ.real s - ν.real s| ≤ tvDistPaper μ ν`, matching
`Coulomb-subcritical-rev1.tex`, line 132. -/
lemma two_mul_abs_measureReal_sub_le_tvDist (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (s : Set α)
    (hs : MeasurableSet s) :
    2 * |μ.real s - ν.real s| ≤ MeasureTheory.tvDist μ ν := by
  have hsplit := MeasureTheory.tvDist_restrict_add_compl (μ := μ) (ν := ν) hs
  have h₁ := abs_measureReal_univ_sub_le_tvDist (μ.restrict s) (ν.restrict s)
  have h₂ := abs_measureReal_univ_sub_le_tvDist (μ.restrict sᶜ) (ν.restrict sᶜ)
  rw [measureReal_restrict_apply_univ, measureReal_restrict_apply_univ] at h₁
  rw [measureReal_restrict_apply_univ, measureReal_restrict_apply_univ,
    probReal_compl_eq_one_sub hs, probReal_compl_eq_one_sub hs] at h₂
  have h₂' : |μ.real s - ν.real s|
      ≤ MeasureTheory.tvDist (μ.restrict sᶜ) (ν.restrict sᶜ) := by
    calc |μ.real s - ν.real s| = |(1 - μ.real s) - (1 - ν.real s)| := by
          rw [show (1 - μ.real s) - (1 - ν.real s) = -(μ.real s - ν.real s) by ring,
            abs_neg]
      _ ≤ MeasureTheory.tvDist (μ.restrict sᶜ) (ν.restrict sᶜ) := h₂
  linarith

/-- For probability measures, every measurable set satisfies
`|μ.real s - ν.real s| ≤ tvDistPaper μ ν` (one half of the supremum
characterisation of `Coulomb-subcritical-rev1.tex`, line 132). -/
lemma abs_measureReal_sub_le_tvDistPaper (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (s : Set α)
    (hs : MeasurableSet s) :
    |μ.real s - ν.real s| ≤ tvDistPaper μ ν := by
  have h := two_mul_abs_measureReal_sub_le_tvDist μ ν s hs
  unfold tvDistPaper
  linarith

/-- For probability measures the supremum defining the paper's total
variation distance at `Coulomb-subcritical-rev1.tex`, line 132, is attained,
at a set of a Hahn decomposition of `μ - ν`. -/
lemma exists_measurableSet_abs_measureReal_sub_eq_tvDistPaper (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ s : Set α, MeasurableSet s ∧ |μ.real s - ν.real s| = tvDistPaper μ ν := by
  obtain ⟨s, hs⟩ := MeasureTheory.exists_isHahnDecomposition μ ν
  refine ⟨s, hs.measurableSet, ?_⟩
  have hμs_le : μ.real s ≤ ν.real s := by
    have h := hs.le_on Set.univ
    simp only [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at h
    exact ENNReal.toReal_mono (measure_ne_top ν s) h
  have htv := hs.tvDist_eq
  rw [probReal_compl_eq_one_sub hs.measurableSet,
    probReal_compl_eq_one_sub hs.measurableSet] at htv
  have htv' : MeasureTheory.tvDist μ ν = 2 * (ν.real s - μ.real s) := by
    linarith
  unfold tvDistPaper
  rw [htv', abs_of_nonpos (by linarith)]
  ring

/-- Total variation characterisation against `Coulomb-subcritical-rev1.tex`,
line 132: for probability measures, the paper's distance
`tvDistPaper μ ν` is exactly `sup_A |μ.real A - ν.real A|` over measurable
sets `A`. -/
theorem tvDistPaper_eq_iSup_measurableSet (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvDistPaper μ ν =
      ⨆ (s : {s : Set α // MeasurableSet s}), |μ.real s.1 - ν.real s.1| := by
  have hnonempty : Nonempty {s : Set α // MeasurableSet s} :=
    ⟨⟨∅, MeasurableSet.empty⟩⟩
  have hbdd : BddAbove (Set.range (fun s : {s : Set α // MeasurableSet s} =>
      |μ.real s.1 - ν.real s.1|)) := by
    refine ⟨tvDistPaper μ ν, ?_⟩
    rintro x ⟨s, rfl⟩
    exact abs_measureReal_sub_le_tvDistPaper μ ν s.1 s.2
  apply le_antisymm
  · obtain ⟨s, hs, hseq⟩ := exists_measurableSet_abs_measureReal_sub_eq_tvDistPaper μ ν
    rw [← hseq]
    exact le_ciSup hbdd ⟨s, hs⟩
  · have := hnonempty
    exact ciSup_le fun t => abs_measureReal_sub_le_tvDistPaper μ ν t.1 t.2

end RieszChaos
